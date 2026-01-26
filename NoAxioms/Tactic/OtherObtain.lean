import Lean

namespace NoAxioms.Tactic.TakeUse

open Lean Meta Elab Tactic

open Parser.Tactic

elab "focus_end" seq:tacticSeq : tactic => do
  let goal :: goals ← getUnsolvedGoals | throwNoGoalsToBeSolved
  setGoals [goal]
  evalTacticSeq seq
  let newGoals ← getGoals
  setGoals (goals ++ newGoals)

mutual
def getOutId (pat : TSyntax `rcasesPat) : MacroM Ident := do
  match pat with
  | `(rcasesPat| $a:ident) => return a
  | `(rcasesPat| ($a)) => getOutIdLo a
  | _ => withFreshMacroScope `(x)

def getOutIdLo (pat : TSyntax ``rcasesPatLo) : MacroM Ident := do
  match pat with
  | `(rcasesPatLo| $a:ident $[: $_]?) => return a
  | _ => withFreshMacroScope `(x)
end

structure GoalCasesSubgoal where
  subst : FVarSubst
  goal : MVarId
  vars : Array FVarId
deriving Inhabited

partial def unfoldUntilEliminator (e : Expr) : MetaM (Except Expr (Expr × Name)) := do
  let e ← whnfCore e
  let f := e.getAppFn
  let .const nm _us := f | return .error e
  if ← isInductive nm then
    return .ok (e, mkCasesOnName nm)
  let isInductive : Bool := false
  if let some elim := (← getCustomEliminators).map.find? (isInductive, #[nm]) then
    return .ok (e, elim)
  match (← unfoldDefinition? e) with
  | some e => unfoldUntilEliminator e
  | none   => return .error e

structure EliminatorInfo where
  motive : Expr
  minors : Array Expr

inductive Indexed : Bool → Type where
  | one : Indexed true
  | two : Indexed false

def trySolveInstances (vars : Array Expr) (bis : Array BinderInfo) : MetaM Unit := do
  for var in vars, bi in bis do
    unless bi matches .instImplicit do
      continue
    if ← var.mvarId!.isAssignedOrDelayedAssigned then
      continue
    let type ← var.mvarId!.getType
    unless var.hasExprMVar do
      var.mvarId!.assign (← synthInstance type)

def forallToLambda (goalType : Expr) (n : Nat) : Expr :=
  match n with
  | 0 => goalType
  | k + 1 =>
    match goalType with
    | .forallE nm t b bi => .lam nm t (forallToLambda b k) bi
    | _ => unreachable!

def _root_.Lean.MVarId.clearBetween (goal : MVarId) (var : FVarId) (to : Nat) : MetaM MVarId := goal.withContext do
  let lctx ← getLCtx
  let tag ← goal.getTag
  let type ← goal.getType
  let decl ← var.getDecl
  let fvars := (decl.index...to).iter.map (lctx.decls[·]!) |>.filterMap (·.map (·.fvarId)) |>.toArray
  for i in to...lctx.numIndices do
    let some decl := lctx.decls[i]! | continue
    if (← findLocalDeclDependsOn decl fvars.contains) then
        throwTacticEx `clear goal m!"variable '{decl.toExpr}' depends on one of {.andList (fvars.map Expr.fvar |>.map toMessageData |>.toList)}"
  if ← findExprDependsOn type fvars.contains then
    throwTacticEx `clear goal m!"target depends on one of {.andList (fvars.map Expr.fvar |>.map toMessageData |>.toList)}"
  let mut lctx := lctx
  for i in decl.index...to do
    let some decl := lctx.decls[i]! | continue
    lctx := lctx.erase decl.fvarId
  let localInsts ← getLocalInstances
  let localInsts := localInsts.filter (!fvars.contains ·.fvar.fvarId!)
  let newMVar ← mkFreshExprMVarAt lctx localInsts type MetavarKind.syntheticOpaque tag
  goal.assign newMVar
  pure newMVar.mvarId!

def goalCases (goal : MVarId) (discr : FVarId) : MetaM (Array GoalCasesSubgoal) := goal.withContext do
  let tag ← goal.getTag
  let discrType ← discr.getType
  let res ← unfoldUntilEliminator discrType
  if let .error stuckAt := res then
    throwTacticEx `take goal m!"major premise does not have an eliminator{indentExpr stuckAt}"
  let .ok (_discrType, elim) := res | unreachable!
  let val ← getConstVal elim
  let univMVars ← mkFreshLevelMVars val.levelParams.length
  let type := val.instantiateTypeLevelParams univMVars
  let (vars, _bis, body) ← forallMetaTelescope type
  body.withApp fun motive motiveArgs => do
  unless motive.isMVar do
    throwTacticEx `take goal m!"invalid eliminator {.ofConstName elim}, result type is {body} but expected application of motive"
  if motiveArgs.isEmpty then
    throwTacticEx `take goal m!"invalid eliminator {.ofConstName elim}, result type has no major premises"
  let discrArg := motiveArgs.back!
  unless ← isDefEq discrArg (.fvar discr) do
    throwTacticEx `take goal m!"failed to unify {discrArg} with {Expr.fvar discr}"
  if motiveArgs.size > 1 then
    throwTacticEx `take goal m!"not supported"
  let (varsAfter, goal) ← goal.revertAfter discr
  let goalType ← instantiateMVars (← goal.getType)
  let motiveVal : Expr ← mkLambdaFVars #[.fvar discr] goalType
  unless ← isDefEq motive motiveVal do
    throwTacticEx `take goal m!"failed to unify {motive} with {motiveVal}"
  let mut subgoals : Array GoalCasesSubgoal := #[]
  for var in vars do
    let varVal ← instantiateMVars var
    unless varVal.hasExprMVar do
      continue
    unless varVal == var do
      throwTacticEx `take goal m!"side goal assigned with meta-variables: {varVal}"
    let varGoal := varVal.mvarId!
    if (← var.mvarId!.getKind) matches .synthetic then
      varGoal.assign (← synthInstance (← varGoal.getType))
      continue
    let endPoint ← varGoal.withContext do pure (← getLCtx).numIndices
    let varType ← varGoal.getType
    subgoals ← forallTelescope varType fun hyps body => do
      unless body.getAppFn == motive do
        throwTacticEx `take varGoal m!"side goal is not minor premise"
      let body ← instantiateMVars body
      forallBoundedTelescope body (some varsAfter.size) fun varsAfter' newGoalType => do
        unless varsAfter'.size == varsAfter.size do
          throwTacticEx `take varGoal m!"internal error in minor premise"
        let mut varSubst : FVarSubst := {}
        for x in varsAfter, x' in varsAfter' do
          Elab.pushInfoLeaf (.ofFVarAliasInfo { id := x'.fvarId!, baseId := x, userName := ← x.getUserName })
          varSubst := varSubst.insert x x'
        let newGoal ← mkFreshExprSyntheticOpaqueMVar newGoalType (tag ++ (← varGoal.getTag))
        let proof ← mkLambdaFVars (hyps ++ varsAfter') newGoal
        let mut newGoal ← newGoal.mvarId!.clearBetween discr endPoint
        for hyp in hyps do
          newGoal ← newGoal.rename hyp.fvarId! (← mkFreshUserName (← hyp.fvarId!.getUserName))
        let subgoal : GoalCasesSubgoal := {
          goal := newGoal
          vars := hyps.map (·.fvarId!)
          subst := varSubst
        }
        varGoal.assign proof
        return subgoals.push subgoal
  goal.assign (mkAppN (.const elim (← univMVars.mapM instantiateLevelMVars)) (← vars.mapM instantiateMVars))
  return subgoals

example (a : Nat) : min a 2 ≤ 2 := by
  omega

def _root_.Lean.AssocList.tryErase [BEq α] (l : AssocList α β) (val : α) : AssocList α β × Option β :=
  match l with
  | .nil => (.nil, none)
  | .cons k v t =>
    if k == val then
      (t, some v)
    else
      let (t, b) := t.tryErase val
      (.cons k v t, b)

def _root_.Lean.AssocList.chain (l l' : AssocList FVarId Expr) : AssocList FVarId Expr :=
  match l with
  | .nil => l'
  | .cons k v t =>
    let (l', res) := l'.tryErase v.fvarId!
    .cons k (res.getD v) (t.chain l')

def _root_.Lean.Meta.FVarSubst.andThen (first second : FVarSubst) : FVarSubst :=
  { map := first.map.chain second.map }

mutual
partial def constructRecPatMed (pat : TSyntax ``rcasesPatMed) (discrs : Array FVarId) (goal : MVarId)
    (varSubst : FVarSubst) (destructed : Bool) : TermElabM (Array (MVarId × FVarSubst)) := withRef pat do
  let `(rcasesPatMed| $as|*) := pat | throwUnsupportedSyntax
  let elems := as.getElems
  if elems.isEmpty then
    throwUnsupportedSyntax
  if h : elems.size = 1 then
    return ← constructRecPat elems[0] discrs goal varSubst destructed
  if discrs.isEmpty then
    throwTacticEx `take goal "nothing to match on"
  let mut goal := goal
  let mut varSubst := varSubst
  let mut discr := discrs[0]!
  let mut i := 0
  let mut goals := #[]
  let mut tailGoals := #[]
  while h : i < elems.size do
    let subgoals ← goalCases goal (varSubst.get discr).fvarId!
    if subgoals.isEmpty then
      withRef (mkNullNode (elems.drop i)) do
        throwTacticEx `take goal "no goals left"
    let n := min subgoals.size (elems.size - i)
    for hj : j in 0...n - 1 do
      let subgoal := subgoals[j]
      let newGoals ← constructRecPat elems[i + j] subgoal.vars subgoal.goal
        (varSubst.andThen subgoal.subst) (destructed := true)
      goals := goals ++ newGoals
    i := i + n - 1
    let last := subgoals[n - 1]!
    tailGoals := (subgoals.drop n).map (fun s => (s.goal, s.subst)) ++ tailGoals
    if h : i + 1 = elems.size then
      let newGoals ← constructRecPat elems[i] last.vars last.goal
        (varSubst.andThen last.subst) (destructed := true)
      return goals ++ newGoals ++ tailGoals
    if last.vars.isEmpty then
      withRef (mkNullNode (elems.drop i)) do
        throwTacticEx `take goal "nothing to match on"
    discr := last.vars[0]!
    goal := last.goal
    varSubst := varSubst.andThen last.subst
  return goals.push (goal, varSubst) ++ tailGoals

partial def constructRecPatLo (pat : TSyntax ``rcasesPatLo) (discrs : Array FVarId) (goal : MVarId)
    (varSubst : FVarSubst) (destructed : Bool) : TermElabM (Array (MVarId × FVarSubst)) := withRef pat do
  match pat with
  | `(rcasesPatLo| $x:rcasesPatMed) => constructRecPatMed x discrs goal varSubst destructed
  | `(rcasesPatLo| $x:rcasesPatMed : $ty) =>
    if discrs.isEmpty then
      throwTacticEx `take goal "nothing to bind"
    let goal ← goal.changeLocalDecl discrs[0]! (← goal.withContext <| Term.elabType ty) (checkDefEq := true)
    constructRecPatMed x discrs goal varSubst destructed
  | _ => throwUnsupportedSyntax

partial def constructRecPat (pat : TSyntax `rcasesPat) (discrs : Array FVarId) (goal : MVarId)
    (varSubst : FVarSubst) (destructed : Bool) : TermElabM (Array (MVarId × FVarSubst)) := withRef pat do
  match pat with
  | `(rcasesPat| $a:ident) =>
    if discrs.isEmpty then
      throwTacticEx `take goal "nothing to bind"
    let discr := (varSubst.get discrs[0]!).fvarId!
    let goal ← goal.rename discr a.getId
    goal.withContext do
      Term.addTermInfo' a (.fvar discr) (isBinder := true)
      return #[(goal, varSubst)]
  | `(rcasesPat| _) => return #[(goal, varSubst)]
  | `(rcasesPat| -) =>
    let goal ← discrs.foldrM (fun d g => g.clear (varSubst.get d).fvarId!) goal
    return #[(goal, varSubst)]
  | `(rcasesPat| ($a)) => constructRecPatLo a discrs goal varSubst destructed
  | `(rcasesPat| ⟨$pats,*⟩) =>
    let elems := pats.getElems
    let mut goal := goal
    let mut discrs := discrs
    let mut tailGoals := #[]
    let mut varSubst := varSubst
    unless destructed do
      let subgoals ← goalCases goal (varSubst.get discrs[0]!).fvarId!
      if subgoals.isEmpty then
        if elems.isEmpty then
          return #[]
        throwTacticEx `take goal "no subgoals after cases"
      let subgoal := subgoals[0]!
      goal := subgoal.goal
      discrs := subgoal.vars
      varSubst := varSubst.andThen subgoal.subst
      tailGoals := (subgoals.drop 1).map (fun s => (s.goal, varSubst.andThen s.subst))

    let rec recMatchDiscrs (i j : Nat) (discrs : Array FVarId) (goal : MVarId) (varSubst : FVarSubst)
        (h : j < discrs.size := by get_elem_tactic) (h' : i < elems.size := by get_elem_tactic) :
        TermElabM (Array (MVarId × FVarSubst)) := do
      let discr := discrs[j]
      if h : i + 1 = elems.size then
        constructRecPatLo elems[i] #[discr] goal varSubst (destructed := false)
      else if h : j + 1 < discrs.size then
        let goals ← constructRecPatLo elems[i] #[discr] goal varSubst (destructed := false)
        goals.flatMapM (fun (goal, subst') => recMatchDiscrs (i + 1) (j + 1) discrs goal subst')
      else
        let subgoals ← goalCases goal (varSubst.get discr).fvarId!
        if subgoals.isEmpty then
          withRef (mkNullNode (elems.drop i)) do
            throwTacticEx `take goal "no subgoals after cases"
        let goal := subgoals[0]!
        if h : goal.vars.size > 0 then
          return (← recMatchDiscrs i 0 goal.vars goal.goal (varSubst.andThen goal.subst)) ++
            (subgoals.drop 1).map (fun s => (s.goal, varSubst.andThen s.subst))
        else
          withRef (mkNullNode (elems.drop i)) do
            throwTacticEx `take goal.goal "no variables available to bind"
    if h : elems.size = 0 then
      return #[(goal, varSubst)] ++ tailGoals
    else if h : discrs.size > 0 then
      return (← recMatchDiscrs 0 0 discrs goal varSubst) ++ tailGoals
    else
      throwTacticEx `take goal "no variables available to bind"
  | _ => throwUnsupportedSyntax
end

elab "take " pat:rcasesPatLo " := " t:term : tactic => do
  let goal ← getMainGoal
  goal.withContext do
  let e ← elabTerm t none
  if e.isFVar then
    let goals ← constructRecPatLo pat #[e.fvarId!] goal {} (destructed := false)
    replaceMainGoal (goals.map (·.1)).toList
  else
    let goal ← goal.assert `x (← inferType e) e
    let (discr, goal) ← goal.intro1
    let goals ← constructRecPatLo pat #[discr] goal {} (destructed := false)
    replaceMainGoal (goals.map (·.1)).toList

syntax "tintro " (ppSpace colGt rcasesPat)+ : tactic

elab_rules : tactic
| `(tactic| tintro $pats*) => do
  let goal ← getMainGoal
  goal.withContext do
  let (vars, goal) ← goal.introN pats.size
  let rec recIntroVars (i : Nat) (goal : MVarId) (subst : FVarSubst) : TermElabM (Array MVarId) := do
    if h : i < vars.size then
      let goals ← constructRecPat pats[i]! #[vars[i]] goal subst (destructed := false)
      goals.flatMapM (fun (goal, subst') => recIntroVars (i + 1) goal (subst.andThen subst'))
    else
      return #[goal]
  let goals ← recIntroVars 0 goal {}
  replaceMainGoal goals.toList

def mkUseTerm (ts : Array Term) (i : Nat) : MacroM Term := do
  if h : i < ts.size then
    let inner ← mkUseTerm ts (i + 1)
    `(.intro $(ts[i]) $inner)
  else
    `(?_)

macro "use " ts:term,+ : tactic => do `(tactic| refine $(← mkUseTerm ts 0))
macro "inl" : tactic => do `(tactic| refine .$(mkIdent `inl) ?_)
macro "inr" : tactic => do `(tactic| refine .$(mkIdent `inr) ?_)
