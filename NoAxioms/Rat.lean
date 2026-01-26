import NoAxioms.IntNatInstances

@[elab_as_elim]
def Int.negRec {motive : ℤ → Sort u}
    (ofNat : (n : ℕ) → motive n) (neg : (n : ℤ) → motive n → motive (-n))
    (t : ℤ) : motive t :=
  match t with
  | .ofNat x => ofNat x
  | .negSucc x => neg (x + 1) (ofNat (x + 1))

@[elab_as_elim]
theorem Int.zero_succ_neg_ind {motive : ℤ → Prop}
    (zero : motive 0) (succ : (n : ℤ) → motive n → motive (n + 1))
    (neg : (n : ℤ) → motive n → motive (-n))
    (t : ℤ) : motive t := by
  refine Int.negRec ?_ neg t
  intro n
  induction n with
  | zero => exact zero
  | succ k ih => exact succ k ih

theorem Int.negOfNat_eq' (x : ℕ) : negOfNat x = -x := rfl

theorem Int.negSucc_eq'' (x : ℕ) : negSucc x = -(x + 1 : ℕ) := rfl

theorem Int.ofNat_mul_negOfNat' (x y : ℕ) : (x * (-y) : ℤ) = -(x * y : ℕ) := by
  rw [← Int.negOfNat_eq', Int.ofNat_mul_negOfNat]
  rfl

theorem Int.negSucc_mul_negOfNat' (x y : ℕ) : ((.negSucc x) * -y : ℤ) = (x.succ * y : ℕ) := by
  rw [← Int.negOfNat_eq', Int.negSucc_mul_negOfNat]
  rfl

theorem Int.negOfNat_mul_ofNat' (x y : ℕ) : (-x * y : ℤ) = -(x * y : ℕ) := by
  rw [Int.mul_comm', Int.ofNat_mul_negOfNat', Nat.mul_comm]

theorem Int.negOfNat_mul_negSucc' (x y : ℕ) : (-x * (.negSucc y) : ℤ) = (x * y.succ : ℕ) := by
  rw [Int.mul_comm', Int.negSucc_mul_negOfNat', Nat.mul_comm]

theorem Int.mul_right_comm' (a b c : ℤ) : a * b * c = a * c * b := by
  rw [Int.mul_assoc', Int.mul_comm' b, Int.mul_assoc']

theorem Nat.mul_ne_zero' {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  rcases x with (_ | x)
  · contradiction
  rcases y with (_ | y)
  · contradiction
  rw [Nat.succ_mul_succ]
  exact Nat.noConfusion

theorem Int.zero_tdiv' (x : ℤ) : (0 : ℤ).tdiv x = 0 := by
  unfold tdiv
  cases x
  · dsimp only [ofNat_eq_natCast]
    rw [Nat.zero_div', Int.ofNat_zero]
  · dsimp only [ofNat_eq_natCast]
    rw [Nat.zero_div', Int.ofNat_zero, Int.neg_zero]

theorem Int.mul_ne_zero' {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  intro h
  rw [← Int.mul_tdiv_cancel'' x hy] at hx
  rw [h] at hx
  rw [Int.zero_tdiv'] at hx
  contradiction

theorem Int.mul_eq_zero' {a b : ℤ} : a * b = 0 ↔ a = 0 ∨' b = 0 := by
  constructor
  · intro h h'
    exact absurd h (Int.mul_ne_zero' h'.1 h'.2)
  · tintro (h | h)
    · rw [h, Int.zero_mul']
    · rw [h, Int.mul_zero]

theorem Int.ofNat_add_negOfNat (x y : ℕ) : (x : ℤ) + -y = subNatNat x y := by
  change Int.add _ _ = _
  unfold Int.add
  cases y
  · dsimp only [cast_ofNat_Int, Int.neg_zero, ofNat_eq_natCast, Nat.succ_eq_add_one,
      subNatNat, Nat.sub_zero, Nat.add_zero]
    rw [Nat.zero_sub]
  · rfl

theorem Int.negOfNat_add_ofNat (x y : ℕ) : -(x : ℤ) + y = subNatNat y x := by
  change Int.add _ _ = _
  unfold Int.add
  cases x
  · dsimp only [cast_ofNat_Int, Int.neg_zero, ofNat_eq_natCast, Nat.succ_eq_add_one, subNatNat,
      Nat.sub_zero]
    rw [Nat.zero_sub, Nat.zero_add]
  · rfl

theorem Nat.succ_sub' {a b : ℕ} (hle : b ≤ a) : a.succ - b = (a - b).succ := by
  induction b generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [Nat.succ_sub_succ]
    match a, hle with
    | .succ a', hle' =>
      rw [Nat.succ_sub_succ, ih]
      apply Nat.le_of_succ_le_succ hle'

theorem Nat.eq_add_of_sub_eq' {a b c : ℕ} (hle : b ≤ a) (h : a - b = c) : a = c + b := by
  induction hle generalizing c with
  | refl =>
    rw [Nat.sub_self] at h
    rw [← h, Nat.zero_add]
  | @step m h' ih =>
    rw [Nat.succ_sub' h'] at h
    rw [← h, Nat.succ_add, Nat.sub_add_cancel' h']

theorem Nat.sub_eq_of_eq_add'' {a b c : ℕ} (h : a = c + b) : a - b = c := by
  induction b generalizing a c with
  | zero => exact h
  | succ k ih =>
    rw [Nat.add_succ, ← Nat.succ_add] at h
    rw [Nat.sub_succ, ih h, Nat.pred_succ]

theorem Nat.sub_eq_iff_eq_add''' {a b c : ℕ} (hle : b ≤ a) : a - b = c ↔ a = c + b := by
  constructor
  · exact Nat.eq_add_of_sub_eq' hle
  · exact Nat.sub_eq_of_eq_add''

theorem Nat.sub_add_comm' {x y z : ℕ} (h : z ≤ x) : x + y - z = x - z + y := by
  cnsimp [Nat.sub_eq_iff_eq_add''' (Nat.le_add_right_of_le h)]
  induction h with
  | refl => rw [Nat.sub_self, Nat.add_comm, Nat.zero_add]
  | @step m h ih =>
    rw [Nat.succ_add, ih, Nat.succ_sub' h, Nat.succ_add, Nat.succ_add]

theorem Nat.mul_pred' (x y : ℕ) : x * y.pred = x * y - x := by
  induction y with
  | zero => rw [Nat.pred_zero, Nat.mul_zero, Nat.zero_sub]
  | succ k ih =>
    rw [Nat.pred_succ, Nat.mul_succ, Nat.add_sub_cancel_right']

theorem Nat.sub_sub' (x y z : ℕ) : x - y - z = x - (y + z) := by
  induction z with
  | zero => rfl
  | succ k ih =>
    rw [Nat.sub_succ, Nat.add_succ, Nat.sub_succ, ih]

theorem Nat.mul_sub' (x y z : ℕ) : x * (y - z) = x * y - x * z := by
  induction z with
  | zero => rfl
  | succ k ih =>
    rw [Nat.sub_succ, Nat.mul_pred', ih, Nat.mul_succ, Nat.sub_sub']

theorem Nat.sub_add (x y z : ℕ) : x - y - z = x - (y + z) := by
  induction z with
  | zero => rfl
  | succ k ih =>
    rw [Nat.sub_succ, Nat.add_succ, Nat.sub_succ, ih]

theorem Nat.le_max' {x y z : ℕ} : x ≤ max y z ↔ x ≤ y ∨' x ≤ z := by
  dsimp only [Nat.max_def]
  split
  · constructor
    · exact Or'.inr
    · rename_i h
      tintro (h' | h')
      · exact trans h' h
      · assumption
  · constructor
    · exact Or'.inl
    · rename_i h
      tintro (h' | h')
      · assumption
      · exact trans h' (Nat.le_of_not_le h)

theorem Nat.max_le' {x y z : ℕ} : max x y ≤ z ↔ x ≤ z ∧ y ≤ z := by
  dsimp only [Nat.max_def]
  split
  · constructor
    · rename_i h
      intro h'
      constructor
      · exact trans h h'
      · exact h'
    · exact And.right
  · constructor
    · rename_i h
      intro h'
      constructor
      · exact h'
      · exact trans (Nat.le_of_not_le h) h'
    · exact And.left

structure MyRat where
  num : ℤ
  den : ℕ
  den_nz : den ≠ 0

notation "ℚ" => MyRat

theorem MyRat.ofNat_den_ne_zero (x : ℚ) : (x.den : ℤ) ≠ 0 :=
  (not_congr Int.ofNat_eq_zero).mpr x.den_nz

theorem MyRat.den_pos (x : ℚ) : 0 < x.den := Nat.zero_lt_of_ne_zero x.den_nz

theorem MyRat.ofNat_den_pos (x : ℚ) : 0 < (x.den : ℤ) := by
  match x.den, x.den_pos with
  | y + 1, _ =>
    cnsimp [Int.lt_iff_add_one_le, Int.le_def]
    exact ⟨y⟩

theorem MyRat.ofNat_den_nonneg (x : ℚ) : 0 ≤ (x.den : ℤ) :=
  Int.natCast_nonneg x.den

instance : Eqv ℚ where
  eqv x y := x.num * y.den = y.num * x.den
  refl x := rfl
  symm h := h.symm
  trans {x y z} h h' := by
    dsimp at h h' ⊢
    refine Int.mul_right_cancel' y.ofNat_den_ne_zero ?_
    rw [Int.mul_right_comm', h, Int.mul_right_comm', h', Int.mul_right_comm']

instance (x y : ℚ) : Decidable (x ~= y) := inferInstanceAs (Decidable (_ = _))

theorem MyRat.eqv_def (x y : ℚ) : x ~= y ↔ x.num * y.den = y.num * x.den := Iff.rfl
theorem MyRat.eqv_def' (x y : ℚ) : x ~= y ↔ x.num * y.den ~= y.num * x.den := Iff.rfl

theorem MyRat.eqv_of_den_num_eq {x y : ℚ} (h : x.num = y.num ∧ x.den = y.den) : x ~= y := by
  cnsimp [MyRat.eqv_def]
  rw [h.1, h.2]

def MyRat.ofNat (n : ℕ) : ℚ := ⟨n, 1, Nat.noConfusion⟩

instance : OfNat ℚ n := ⟨MyRat.ofNat n⟩
instance : NatCast ℚ := ⟨MyRat.ofNat⟩

theorem MyRat.num_ofNat (x : ℕ) : (no_index (OfNat.ofNat x : ℚ)).num = x := rfl
theorem MyRat.den_ofNat (x : ℕ) : (no_index (OfNat.ofNat x : ℚ)).den = 1 := rfl

protected def MyRat.mul : ℚ → ℚ → MyRat
  | ⟨a, b, h1⟩, ⟨c, d, h2⟩ => ⟨a * c, b * d, Nat.mul_ne_zero' h1 h2⟩

instance : Mul ℚ := ⟨MyRat.mul⟩

theorem MyRat.mul_congr {x₁ x₂ y₁ y₂ : ℚ} (hx : x₁ ~= x₂) (hy : y₁ ~= y₂) :
    x₁ * y₁ ~= x₂ * y₂ := by
  change x₁.mul y₁ ~= x₂.mul y₂
  cnsimp [MyRat.eqv_def] at *
  unfold MyRat.mul
  dsimp only [ne_eq, Int.natCast_mul]
  rw [← Int.mul_assoc', ← Int.mul_assoc']
  rw [Int.mul_right_comm' _ y₁.num, hx, Int.mul_assoc', hy, ← Int.mul_assoc']
  rw [Int.mul_right_comm' _ x₁.den]

instance : MulCongr ℚ where
  mul_congr := MyRat.mul_congr

def MyRat.divInt : ℤ → ℤ → MyRat
  | a, (b + 1 : ℕ) => ⟨a, b + 1, Nat.noConfusion⟩
  | _, 0 => 0
  | a, .negSucc b => ⟨-a, b + 1, Nat.noConfusion⟩

@[ccongr]
theorem MyRat.divInt_congr {x₁ x₂ y₁ y₂ : ℤ} (hx : x₁ ~= x₂) (hy : y₁ ~= y₂) :
    divInt x₁ y₁ ~= divInt x₂ y₂ :=
  hx ▸ hy ▸ .rfl

protected def MyRat.neg : ℚ → MyRat
  | ⟨a, b, h⟩ => ⟨-a, b, h⟩

instance : Neg ℚ := ⟨MyRat.neg⟩

protected theorem MyRat.neg_congr {x₁ x₂ : ℚ} (hx : x₁ ~= x₂) : -x₁ ~= -x₂ := by
  dsimp [Neg.neg]
  cnsimp only [eqv_def'] at hx ⊢
  dsimp [MyRat.neg]
  cnsimp [hx]

instance : NegCongr ℚ where
  neg_congr := MyRat.neg_congr

theorem MyRat.divInt_zero_eq (x : ℤ) : divInt x 0 = 0 := rfl

@[cnsimp]
theorem MyRat.divInt_zero (x : ℤ) : divInt x 0 ~= 0 := by rfl

theorem MyRat.neg_divInt_eq (x y : ℤ) : divInt (-x) y = - divInt x y := by
  rcases y with ((_ | y) | y) <;> rfl

theorem MyRat.neg_divInt (x y : ℤ) : divInt (-x) y ~= - divInt x y := by
  rw [MyRat.neg_divInt_eq]

theorem MyRat.divInt_neg_eq (x y : ℤ) : divInt x (-y) = - divInt x y := by
  unfold divInt
  rcases y with ((_ | y) | y)
  · rfl
  · rfl
  · rw [Int.neg_negSucc]
    dsimp only [Nat.succ_eq_add_one]
    change _ = MyRat.neg _
    dsimp [MyRat.neg]
    rw [Int.neg_neg]

theorem MyRat.divInt_neg (x y : ℤ) : divInt x (-y) ~= - divInt x y := by
  rw [MyRat.divInt_neg_eq]

theorem MyRat.neg_divInt_neg_eq (x y : ℤ) : divInt (-x) (-y) = divInt x y := by
  unfold divInt
  rcases y with ((_ | y) | y)
  · rfl
  · dsimp only [Int.ofNat_eq_natCast, ← Int.negSucc_eq'']
    rw [Int.neg_neg]
  · rw [Int.neg_negSucc]

theorem MyRat.neg_divInt_neg (x y : ℤ) : divInt (-x) (-y) ~= divInt x y := by
  rw [MyRat.neg_divInt_neg_eq]

theorem MyRat.num_divInt_den_eq (x : ℚ) : divInt x.num x.den = x := by
  unfold divInt
  rw [← Nat.sub_one_add_one x.den_nz]
  dsimp only
  conv => lhs; simp only [Nat.sub_one_add_one x.den_nz]

theorem MyRat.mul_divInt_mul_right {x y z : ℤ} (h : z ≠ 0) : divInt (x * z) (y * z) ~= divInt x y := by
  induction z using Int.negRec with
  | ofNat z =>
    induction x using Int.negRec with
    | ofNat x =>
      induction y using Int.negRec with
      | ofNat y =>
        unfold divInt
        rw [Int.ofNat_mul_ofNat, Int.ofNat_mul_ofNat]
        by_cases h' : y = 0
        · cases h'
          rw [Nat.zero_mul]
        · dsimp at h
          cnsimp [Int.ofNat_eq_zero] at h
          rw [← Nat.sub_one_add_one (Nat.mul_ne_zero' h' h)]
          dsimp only
          rw [← Nat.sub_one_add_one h']
          dsimp only
          cnsimp [eqv_def]
          dsimp only
          rw [Nat.sub_one_add_one h', Nat.sub_one_add_one (Nat.mul_ne_zero' h' h)]
          rw [Int.natCast_mul, Int.natCast_mul, Int.mul_right_comm', Int.mul_assoc']
      | neg y ih =>
        cnsimp [divInt_neg, ih]
    | neg x ih =>
      cnsimp [neg_divInt, ih]
  | neg z ih =>
    cnsimp [neg_divInt_neg, ih (Int.neg_eq_zero.not.mp h)]

theorem MyRat.mul_divInt_mul_left {x y z : ℤ} (h : x ≠ 0) : divInt (x * y) (x * z) ~= divInt y z := by
  rw [Int.mul_comm' x, Int.mul_comm' x]
  exact mul_divInt_mul_right h

protected def MyRat.inv : ℚ → MyRat
  | ⟨a, b, _⟩ => divInt b a

protected theorem MyRat.inv_congr {x₁ x₂ : ℚ} (hx : x₁ ~= x₂) : x₁.inv ~= x₂.inv := by
  dsimp [MyRat.inv]
  cnsimp [eqv_def] at hx
  refine Eq'.trans (y := divInt (x₁.den * x₂.den) (x₁.num * x₂.den)) ?_ ?_
  · cnsimp [MyRat.mul_divInt_mul_right x₂.ofNat_den_ne_zero]
  · rw [hx]
    rw [Int.mul_comm']
    cnsimp [MyRat.mul_divInt_mul_right x₁.ofNat_den_ne_zero]

instance : Inv ℚ := ⟨MyRat.inv⟩
instance : InvCongr ℚ := ⟨MyRat.inv_congr⟩

protected def MyRat.div (x y : ℚ) := x * y⁻¹

instance : Div ℚ := ⟨MyRat.div⟩

protected theorem MyRat.div_congr {x₁ x₂ y₁ y₂ : ℚ} (hx : x₁ ~= x₂) (hy : y₁ ~= y₂) :
    x₁ / y₁ ~= x₂ / y₂ := by
  dsimp [· / ·, Div.div, MyRat.div]
  ccongr <;> assumption

instance : DivCongr ℚ where
  div_congr := MyRat.div_congr

@[deprecated "a" (since := "")]
protected theorem MyRat.mul_comm (x y : ℚ) : x * y ~= y * x := by
  change MyRat.mul _ _ ~= MyRat.mul _ _
  unfold MyRat.mul
  apply eqv_of_den_num_eq
  dsimp
  rw [Int.mul_comm', Nat.mul_comm]
  exact ⟨rfl, rfl⟩

@[deprecated "a" (since := "")]
protected theorem MyRat.mul_assoc (x y z : ℚ) : x * y * z ~= x * (y * z) := by
  change (x.mul y).mul z ~= x.mul (y.mul z)
  unfold MyRat.mul
  apply eqv_of_den_num_eq
  dsimp
  rw [Int.mul_assoc', Nat.mul_assoc']
  exact ⟨rfl, rfl⟩

@[deprecated "a" (since := "")]
protected theorem MyRat.mul_one (x : ℚ) : x * 1 ~= x := by
  change x.mul 1 ~= x
  unfold MyRat.mul
  apply eqv_of_den_num_eq
  dsimp [MyRat.ofNat]
  rw [Int.mul_one', Nat.mul_one]
  exact ⟨rfl, rfl⟩

set_option linter.deprecated false in
@[deprecated "a" (since := "")]
protected theorem MyRat.one_mul (x : ℚ) : 1 * x ~= x := by
  cnsimp [MyRat.mul_comm 1, MyRat.mul_one]

@[deprecated "a" (since := "")]
protected theorem MyRat.mul_zero (x : ℚ) : x * 0 ~= 0 := by
  change x.mul 0 ~= 0
  unfold MyRat.mul
  cnsimp only [eqv_def]
  dsimp [MyRat.num_ofNat, MyRat.den_ofNat, MyRat.ofNat]
  rw [Int.mul_zero, Int.zero_mul', Int.zero_mul']

set_option linter.deprecated false in
@[deprecated "a" (since := "")]
protected theorem MyRat.zero_mul (x : ℚ) : 0 * x ~= 0 := by
  cnsimp [MyRat.mul_comm 0, MyRat.mul_zero]

theorem MyRat.eq'_zero_iff_num_eq_zero (x : ℚ) : x ~= 0 ↔ x.num = 0 := by
  cnsimp only [eqv_def]
  dsimp [MyRat.num_ofNat, MyRat.den_ofNat]
  rw [Int.mul_one', Int.zero_mul']

theorem MyRat.eq'_zero_iff_num_eq'_zero (x : ℚ) : x ~= 0 ↔ x.num ~= 0 :=
  MyRat.eq'_zero_iff_num_eq_zero x

@[deprecated "a" (since := "")]
protected theorem MyRat.inv_mul_cancel {x : ℚ} (h : x ~!= 0) : x⁻¹ * x ~= 1 := by
  change x.inv.mul x ~= 1
  cnsimp only [eqv_def]
  dsimp only [den_ofNat, Int.cast_ofNat_Int, num_ofNat]
  rw [Int.mul_one', Int.one_mul]
  cnsimp only [MyRat.eq'_zero_iff_num_eq_zero, ne'_iff] at h
  dsimp only [MyRat.inv, divInt, MyRat.mul]
  split
  · rename_i y hy
    dsimp
    rw [hy, Int.mul_comm']
    rfl
  · contradiction
  · rename_i y hy
    dsimp only
    rw [hy, Int.negOfNat_mul_negSucc', Nat.mul_comm]

set_option linter.deprecated false in
instance : CommGroupWithZero ℚ where
  mul_zero := MyRat.mul_zero
  zero_mul := MyRat.zero_mul
  mul_one := MyRat.mul_one
  one_mul := MyRat.one_mul
  mul_assoc := MyRat.mul_assoc
  mul_comm := MyRat.mul_comm
  div_eq_mul_inv _ _ := rfl
  exists_pair_ne := by use 0, 1; decide
  inv_zero := rfl
  inv_mul_cancel _ := MyRat.inv_mul_cancel

protected def MyRat.add : ℚ → ℚ → MyRat
  | ⟨a, b, h⟩, ⟨c, d, h'⟩ => ⟨a * d + b * c, b * d, Nat.mul_ne_zero' h h'⟩

instance : Add ℚ := ⟨MyRat.add⟩

protected theorem MyRat.add_congr {x₁ x₂ y₁ y₂ : ℚ} (hx : x₁ ~= x₂) (hy : y₁ ~= y₂) :
    x₁ + y₁ ~= x₂ + y₂ := by
  dsimp [· + ·, Add.add]
  unfold MyRat.add
  dsimp only
  cnsimp only [eqv_def] at *
  dsimp only [Int.natCast_mul]
  rw [Int.add_mul', Int.add_mul']
  simp only [← Int.mul_assoc']
  rw [Int.mul_right_comm' x₁.num, hx]
  rw [Int.mul_right_comm' _ _ y₂.den, Int.mul_right_comm' x₂.num]
  rw [Int.mul_comm' x₁.den, Int.mul_right_comm' _ _ y₂.den]
  rw [Int.mul_right_comm' _ _ y₂.den, hy, Int.mul_right_comm' _ _ x₂.den]
  rw [Int.mul_right_comm' _ _ x₂.den, Int.mul_right_comm' _ y₁.den x₁.den]
  rw [Int.mul_comm' y₂.num]

instance : AddCongr ℚ where
  add_congr := MyRat.add_congr

protected def MyRat.sub (x y : ℚ) := x + -y

instance : Sub ℚ := ⟨MyRat.sub⟩

protected theorem MyRat.sub_congr {x₁ x₂ y₁ y₂ : ℚ} (hx : x₁ ~= x₂) (hy : y₁ ~= y₂) :
    x₁ - y₁ ~= x₂ - y₂ := by
  dsimp [· - ·, Sub.sub, MyRat.sub]
  ccongr <;> assumption

instance : SubCongr ℚ where
  sub_congr := MyRat.sub_congr

@[deprecated "a" (since := "")]
protected theorem MyRat.neg_add_cancel (x : ℚ) : -x + x ~= 0 := by
  change x.neg.add x ~= 0
  unfold MyRat.add MyRat.neg
  dsimp
  cnsimp [eq'_zero_iff_num_eq'_zero]
  cnsimp [mul_comm x.num]

@[deprecated "a" (since := "")]
protected theorem MyRat.add_comm (x y : ℚ) : x + y ~= y + x := by
  change x.add y ~= y.add x
  unfold MyRat.add
  apply eqv_of_den_num_eq
  dsimp
  rw [Int.add_comm', Int.mul_comm', Int.mul_comm' x.num, Nat.mul_comm x.den]
  exact ⟨rfl, rfl⟩

@[deprecated "a" (since := "")]
protected theorem MyRat.add_zero (x : ℚ) : x + 0 ~= x := by
  change x.add 0 ~= x
  unfold MyRat.add
  apply eqv_of_den_num_eq
  dsimp [ofNat]
  rw [Int.mul_one', Int.mul_zero, Int.add_zero, Nat.mul_one]
  exact ⟨rfl, rfl⟩

set_option linter.deprecated false in
@[deprecated "a" (since := "")]
protected theorem MyRat.zero_add (x : ℚ) : 0 + x ~= x := by
  cnsimp [MyRat.add_comm 0, MyRat.add_zero]

@[deprecated "a" (since := "")]
protected theorem MyRat.add_assoc (x y z : ℚ) : x + y + z ~= x + (y + z) := by
  change (x.add y).add z ~= x.add (y.add z)
  unfold MyRat.add
  apply eqv_of_den_num_eq
  dsimp only [Int.natCast_mul]
  rw [Int.mul_add', Int.add_mul', Int.mul_assoc', Int.mul_assoc',
    Int.mul_assoc', Int.add_assoc', Nat.mul_assoc']
  exact ⟨rfl, rfl⟩

set_option linter.deprecated false in
instance : AddCommGroup ℚ where
  add_zero := MyRat.add_zero
  zero_add := MyRat.zero_add
  add_assoc := MyRat.add_assoc
  add_comm := MyRat.add_comm
  sub_eq_add_neg _ _ := rfl
  neg_add_cancel := MyRat.neg_add_cancel

protected theorem MyRat.add_mul (x y z : ℚ) : (x + y) * z ~= x * z + y * z := by
  change (x.add y).mul z ~= (x.mul z).add (y.mul z)
  cnsimp [eqv_def]
  unfold MyRat.add MyRat.mul
  dsimp only [Int.natCast_mul]
  rw [Int.add_mul', Int.add_mul', Int.add_mul']
  simp only [← Int.mul_assoc']
  rw [Int.mul_right_comm' x.num]
  rw [Int.mul_right_comm' _ x.den]
  rw [Int.mul_right_comm' x.den z.den y.num]
  rw [Int.mul_right_comm' _ z.den z.num]
  conv => rhs; rhs; rw [Int.mul_right_comm' _ z.den x.den]

protected theorem MyRat.mul_add (x y z : ℚ) : x * (y + z) ~= x * y + x * z := by
  cnsimp [mul_comm x, MyRat.add_mul]

instance : Ring ℚ where
  natCast_zero := rfl
  natCast_succ n := by
    apply MyRat.eqv_of_den_num_eq
    dsimp only [NatCast.natCast, · + ·, Add.add]
    dsimp only [MyRat.ofNat, MyRat.add, ← Int.natCast_mul, ← Int.natCast_add]
    rw [Nat.mul_one]
    exact ⟨rfl, rfl⟩
  mul_add := MyRat.mul_add
  add_mul := MyRat.add_mul
  mul_zero := mul_zero
  zero_mul := zero_mul

instance : CommRing ℚ where
  mul_comm := mul_comm

instance : Field ℚ where

theorem MyRat.add_div (x y z : ℚ) : (x + y) / z ~= x / z + y / z := by
  cnsimp [div_eq_mul_inv, add_mul]

theorem MyRat.sub_div (x y z : ℚ) : (x - y) / z ~= x / z - y / z := by
  cnsimp [div_eq_mul_inv, sub_mul]

def MyRat.le : ℚ → ℚ → Prop
  | ⟨a, b, _⟩, ⟨c, d, _⟩ => a * d ≤ c * b

def MyRat.lt : ℚ → ℚ → Prop
  | ⟨a, b, _⟩, ⟨c, d, _⟩ => a * d < c * b

instance : LE ℚ where
  le := MyRat.le

instance : LT ℚ where
  lt := MyRat.lt

instance (x y : ℚ) : Decidable (x ≤ y) := inferInstanceAs (Decidable ((_ : ℤ) ≤ _))
instance (x y : ℚ) : DNE (x ≤ y) := inferInstanceAs (DNE ((_ : ℤ) ≤ _))

instance (x y : ℚ) : Decidable (x < y) := inferInstanceAs (Decidable ((_ : ℤ) < _))
instance (x y : ℚ) : DNE (x < y) := inferInstanceAs (DNE ((_ : ℤ) < _))

theorem MyRat.le_def {x y : ℚ} : x ≤ y ↔ x.num * y.den ≤ y.num * x.den := Iff.rfl

theorem MyRat.lt_def {x y : ℚ} : x < y ↔ x.num * y.den < y.num * x.den := Iff.rfl

theorem MyRat.le_refl (x : ℚ) : x ≤ x := by
  cnsimp [MyRat.le_def]

theorem MyRat.le_antisymm {x y : ℚ} (h : x ≤ y) (h' : y ≤ x) : x ~= y := by
  cnsimp [MyRat.le_def, eqv_def] at *
  exact Int.le_antisymm' h h'

theorem MyRat.le_trans {x y z : ℚ} (h : x ≤ y) (h' : y ≤ z) : x ≤ z := by
  cnsimp only [MyRat.le_def] at *
  apply Int.le_of_mul_le_mul_right' y.ofNat_den_pos
  rw [Int.mul_right_comm']
  refine Int.le_trans' (y := y.num * x.den * z.den) ?_ ?_
  · exact mul_le_mul_of_nonneg_right h (le_of_lt z.ofNat_den_pos)
  rw [Int.mul_right_comm']
  refine Int.le_trans' (y := z.num * y.den * x.den) ?_ ?_
  · exact mul_le_mul_of_nonneg_right h' (le_of_lt x.ofNat_den_pos)
  rw [Int.mul_right_comm']

theorem MyRat.le_of_eq' {x y : ℚ} (h : x ~= y) : x ≤ y := by
  cnsimp only [MyRat.le_def, MyRat.eqv_def] at *
  rw [h]

theorem MyRat.le_of_not_le {x y : ℚ} (h : ¬x ≤ y) : y ≤ x := by
  cnsimp only [MyRat.le_def] at *
  exact Int.le_of_not_le' h

instance : LinearOrder ℚ where
  le_of_eq _ _ := MyRat.le_of_eq'
  le_trans _ _ _ := MyRat.le_trans
  le_antisymm _ _ := MyRat.le_antisymm
  le_of_not_le _ _ := MyRat.le_of_not_le
  lt_iff_le_not_le _ _ := by
    cnsimp only [MyRat.le_def, MyRat.lt_def]
    exact Preorder.lt_iff_le_not_le ..

theorem MyRat.le_congr {x₁ x₂ y₁ y₂ : ℚ} (hx : x₁ ~= x₂) (hy : y₁ ~= y₂) :
    x₁ ≤ y₁ ↔ x₂ ≤ y₂ := by
  constructor
  · intro h
    exact le_of_le_of_eq' (le_of_eq'_of_le hx.symm h) hy
  · intro h
    exact le_of_le_of_eq' (le_of_eq'_of_le hx h) hy.symm

instance : LECongr ℚ where
  le_congr := MyRat.le_congr

theorem Int.add_le_add_right' {a b c : ℤ} (h : a ≤ b) : a + c ≤ b + c := by
  cnsimp only [Int.le_def, Int.nonneg_def] at h ⊢
  rcases h with ⟨x, (hx : _ ~= (_ : ℤ))⟩
  exists x
  change _ ~= (_ : ℤ)
  cnsimp [hx]

theorem Int.add_le_add_left' {a b c : ℤ} (h : b ≤ c) : a + b ≤ a + c := by
  rw [Int.add_comm' a, Int.add_comm' a]
  exact Int.add_le_add_right' h

protected theorem MyRat.add_le_add_right {x y z : ℚ} (h : x ≤ y) : x + z ≤ y + z := by
  cnsimp only [MyRat.le_def] at *
  dsimp only [· + ·, Add.add]
  dsimp only [MyRat.add, Int.natCast_mul]
  rw [Int.add_mul', Int.add_mul', ← Int.mul_assoc', ← Int.mul_assoc',
    ← Int.mul_assoc', ← Int.mul_assoc']
  rw [Int.mul_right_comm' y.num, Int.mul_right_comm' x.num]
  rw [← Int.add_mul', ← Int.add_mul']
  apply mul_le_mul_of_nonneg_right _ z.ofNat_den_nonneg
  rw [Int.mul_right_comm' x.den, Int.mul_comm' x.den, Int.mul_right_comm' y.den]
  apply Int.add_le_add_right'
  exact mul_le_mul_of_nonneg_right h z.ofNat_den_nonneg

protected theorem MyRat.add_le_add_iff_right {x y z : ℚ} : x + z ≤ y + z ↔ x ≤ y := by
  constructor
  · intro h
    calc
      x ~= x + z + -z := by cnsimp [add_assoc]
      _ ≤ y + z + -z := MyRat.add_le_add_right h
      _ ~= y := by cnsimp [add_assoc]
  · exact MyRat.add_le_add_right

protected theorem MyRat.le_of_add_le_add_right {x y z : ℚ} (h : x + z ≤ y + z) : x ≤ y := by
  exact MyRat.add_le_add_iff_right.mp h

protected theorem MyRat.num_mul (x y : ℚ) : (x * y).num = x.num * y.num := rfl
protected theorem MyRat.den_mul (x y : ℚ) : (x * y).den = x.den * y.den := rfl

protected theorem MyRat.le_of_mul_le_mul_right {x y z : ℚ} (h : 0 < z) (h' : x * z ≤ y * z) : x ≤ y := by
  cnsimp only [MyRat.le_def] at *
  dsimp only [MyRat.num_mul, MyRat.den_mul, Int.natCast_mul] at h'
  cnrw [← mul_assoc, mul_right_comm x.num, mul_right_comm y.num, mul_assoc _ z.num] at h'
  apply le_of_mul_le_mul_right h'
  cnsimp only [MyRat.lt_def] at h
  dsimp [num_ofNat, den_ofNat] at h
  cnsimp only [zero_mul, mul_one] at h
  exact mul_pos h z.ofNat_den_pos

instance : IsStrictOrderedRing ℚ where
  le_of_add_le_add_right _ _ _ := MyRat.le_of_add_le_add_right
  le_of_mul_le_mul_right _ _ _ := MyRat.le_of_mul_le_mul_right
  le_of_mul_le_mul_left a b c h h' := by
    cnrw [mul_comm] at h'
    exact MyRat.le_of_mul_le_mul_right h h'
  zero_le_one := by decide

def MyRat.abs : ℚ → MyRat
  | ⟨x, y, h⟩ => ⟨x.natAbs, y, h⟩

theorem MyRat.abs_nonneg (x : ℚ) : 0 ≤ x.abs := by
  cnsimp only [MyRat.le_def]
  dsimp [MyRat.abs, MyRat.num_ofNat, MyRat.den_ofNat]
  rw [Int.zero_mul', Int.mul_one']
  exact Int.natCast_nonneg _

theorem MyRat.abs_of_nonneg {x : ℚ} (h : 0 ≤ x) : x.abs ~= x := by
  cnsimp only [MyRat.le_def] at h
  dsimp [MyRat.abs, MyRat.num_ofNat, MyRat.den_ofNat] at h
  rw [Int.zero_mul', Int.mul_one'] at h
  apply MyRat.eqv_of_den_num_eq
  dsimp [MyRat.abs]
  cnsimp only [eq_self_iff_true, and_true_iff]
  cnsimp only [Int.le_def, sub_zero] at h
  match x.num, h with
  | .ofNat x, _ => rfl

@[cnsimp]
theorem MyRat.abs_neg (x : ℚ) : (-x).abs ~= x.abs := by
  apply MyRat.eqv_of_den_num_eq
  dsimp [MyRat.abs, MyRat.neg]
  cnsimp only [eq_self_iff_true, and_true_iff]
  rcases x.num with ((_ | x) | x) <;> rfl

theorem MyRat.abs_of_nonpos {x : ℚ} (h : x ≤ 0) : x.abs ~= -x := by
  calc
    x.abs ~= (-x).abs := by cnsimp
    _ ~= -x := MyRat.abs_of_nonneg (neg_nonneg.mpr h)

@[ccongr]
theorem MyRat.abs_congr {x₁ x₂ : ℚ} (hx : x₁ ~= x₂) : x₁.abs ~= x₂.abs := by
  by_cases' h : 0 ≤ x₁
  · cnsimp [MyRat.abs_of_nonneg h, MyRat.abs_of_nonneg (le_of_le_of_eq' h hx), hx]
  · replace h := MyRat.le_of_not_le h
    cnsimp [MyRat.abs_of_nonpos h, MyRat.abs_of_nonpos (le_of_eq'_of_le hx.symm h), hx]

theorem MyRat.abs_le {x y : ℚ} : x.abs ≤ y ↔ x ≤ y ∧ -x ≤ y := by
  by_cases' h : 0 ≤ x
  · cnsimp only [MyRat.abs_of_nonneg h]
    have h' : -x ≤ 0 := neg_nonpos.mpr h
    constructor
    · intro h''
      constructor
      · assumption
      · exact h'.trans (h.trans h'')
    · intro h''
      exact h''.1
  · replace h := le_of_not_le h
    cnsimp only [MyRat.abs_of_nonpos h]
    have h' : 0 ≤ -x := neg_nonneg.mpr h
    constructor
    · intro h''
      constructor
      · exact h.trans (h'.trans h'')
      · assumption
    · intro h''
      exact h''.2

theorem MyRat.le_abs {x y : ℚ} : x ≤ y.abs ↔ x ≤ y ∨' x ≤ -y := by
  by_cases' h : 0 ≤ y
  · cnsimp only [MyRat.abs_of_nonneg h]
    constructor
    · exact Or'.inl
    · tintro (h' | h')
      · assumption
      · exact MyRat.le_trans h' (MyRat.le_trans (neg_nonpos.mpr h) h)
  · replace h := MyRat.le_of_not_le h
    cnsimp only [MyRat.abs_of_nonpos h]
    constructor
    · exact Or'.inr
    · tintro (h' | h')
      · exact MyRat.le_trans h' (MyRat.le_trans h (neg_nonneg.mpr h))
      · assumption

theorem MyRat.abs_lt {x y : ℚ} : x.abs < y ↔ x < y ∧ -x < y := by
  cnsimp only [← not_le, MyRat.le_abs, not_or', iff_self_iff_true]

theorem MyRat.lt_abs {x y : ℚ} : x < y.abs ↔ x < y ∨' x < -y := by
  cnsimp only [← not_le, MyRat.abs_le, not_and_iff_not_or_not, iff_self_iff_true]

theorem MyRat.half_add_half (x : ℚ) : x / 2 + x / 2 ~= x := by
  calc
    _ ~= x * (2⁻¹ + 2⁻¹) := by cnsimp only [div_eq_mul_inv, ← mul_add, eq'_self_iff]
    _ ~= x * 1 := by ccongr <;> rfl
    _ ~= x := by cnsimp

theorem MyRat.abs_sub_comm (x y : ℚ) : (x - y).abs ~= (y - x).abs := by
  calc
    (x - y).abs ~= (-(x - y)).abs := (MyRat.abs_neg _).symm
    _ ~= (y - x).abs := by cnsimp only [neg_sub, eq'_self_iff]

theorem MyRat.abs_sub_lt_trans {x y z a b : ℚ} (h : (y - x).abs < a) (h' : (z - y).abs < b) :
    (z - x).abs < a + b := by
  cnsimp only [MyRat.abs_lt, neg_sub] at *
  constructor
  · have := add_lt_add h.1 h'.1.le
    cnsimp [sub_eq_add_neg, ← add_assoc, (add_right_comm · · (-y)), add_comm (-x)] at this
    exact this
  · have := add_lt_add h.2 h'.2.le
    cnsimp [← add_sub_assoc] at this
    exact this

theorem MyRat.abs_add_lt {x y a b : ℚ} (h : x.abs < a) (h' : y.abs < b) : (x + y).abs < a + b := by
  cnsimp only [MyRat.abs_lt] at *
  constructor
  · exact add_lt_add h.1 h'.1.le
  · cnsimp only [neg_add_rev, add_comm (-y)]
    exact add_lt_add h.2 h'.2.le

@[cnsimp]
theorem MyRat.abs_ofNat (n : ℕ) : MyRat.abs (no_index (OfNat.ofNat n)) ~= no_index (OfNat.ofNat n) := by
  rfl

theorem MyRat.natCast_zero : ((0 : ℕ) : ℚ) ~= 0 := by rfl
@[cnsimp] theorem MyRat.natCast_ofNat : ((no_index (OfNat.ofNat n) : ℕ) : ℚ) ~= no_index (OfNat.ofNat n) := by rfl

theorem MyRat.abs_zero : MyRat.abs 0 ~= 0 := by
  rfl

/-
theorem MyRat.something_inv_cauSeq {a b c d e : ℚ}
    (he : 0 < e)
    (ha : (a - b).abs < sorry)
    (hb : (c - d).abs < sorry) :
    (a * c - b * d).abs < e := by
  sorry

theorem MyRat.abs_inv_sub_inv_lt {a b x y : ℚ}
    (ha : 0 < a) (hb : 0 < b) (hx : a < x) (hy : a < y)
    (hxy : (x - y).abs < b) : (x⁻¹ - y⁻¹).abs < a⁻¹ - (a + b)⁻¹ := by
  cnsimp only [MyRat.abs_lt, MyRat.neg_sub] at hxy ⊢
  have xpos := MyRat.lt_trans ha hx
  have ypos := MyRat.lt_trans ha hy
  have : 0 < x * y * a * (a + b) :=
    MyRat.mul_pos (MyRat.mul_pos (MyRat.mul_pos xpos ypos) ha) (MyRat.add_pos ha hb)
  constructor
  · refine MyRat.lt_of_mul_lt_mul_right ?_ (MyRat.le_of_lt this)
    cnsimp only [MyRat.sub_mul, ← MyRat.mul_assoc, MyRat.inv_mul_cancel (MyRat.ne_of_gt xpos),
      MyRat.one_mul, MyRat.mul_right_comm y⁻¹ x y, MyRat.inv_mul_cancel (MyRat.ne_of_gt ypos)]
    cnsimp only [(MyRat.mul_right_comm · · a), MyRat.inv_mul_cancel (MyRat.ne_of_gt ha), MyRat.one_mul]
    cnsimp only [(MyRat.mul_right_comm · · (a + b)),
      MyRat.inv_mul_cancel (MyRat.ne_of_gt (MyRat.add_pos ha hb)), MyRat.one_mul]
    cnsimp only [MyRat.mul_add, add_mul]
    cnsimp only [MyRat.lt_sub_iff_add_lt, ← MyRat.add_sub_comm]
    cnsimp only [MyRat.sub_lt_iff_lt_add, ← MyRat.add_assoc]
    cnsimp only [MyRat.sub_lt_iff_lt_add] at hxy
    cnsimp only [MyRat.mul_comm a x]
    cnsimp only [MyRat.add_comm (x * a * y), (MyRat.add_right_comm · (x * a * y))]
    cnsimp only [MyRat.add_lt_add_iff_right]

theorem MyRat.dafda {a b x y : ℚ}
    (ha : 0 < a) (hb : 0 < b) (hx : a < x) (hy : y < b) :
    x⁻¹ - (x + y)⁻¹ < a⁻¹ - (a + b)⁻¹ := by
  have this := MyRat.abs_inv_sub_inv_lt ha hb hx
  apply MyRat.lt_of_mul_lt_mul_right
-/

def MyRat.max (x y : ℚ) : ℚ :=
  if x ≤ y then y else x

def MyRat.min (x y : ℚ) : ℚ :=
  if x ≤ y then x else y

theorem MyRat.max_le {x y z : ℚ} : x.max y ≤ z ↔ x ≤ z ∧ y ≤ z := by
  dsimp [max]
  split
  · constructor
    · rename_i h
      intro h'
      exact ⟨MyRat.le_trans h h', h'⟩
    · exact And.right
  · constructor
    · rename_i h
      intro h'
      exact ⟨h', MyRat.le_trans (MyRat.le_of_not_le h) h'⟩
    · exact And.left

theorem MyRat.le_max_left (x y : ℚ) : x ≤ x.max y := by
  dsimp [max]
  split
  · assumption
  · exact MyRat.le_refl x

theorem MyRat.le_max_right (x y : ℚ) : y ≤ x.max y := by
  dsimp [max]
  split
  · exact MyRat.le_refl y
  · exact MyRat.le_of_not_le ‹_›

@[ccongr]
theorem ite_congr' {p₁ p₂ : Prop} [Decidable p₁] [Decidable p₂]
    {t₁ t₂ e₁ e₂ : α} [Eqv α] (hp : p₁ ↔ p₂) (ht : t₁ ~= t₂) (he : e₁ ~= e₂) :
    (if p₁ then t₁ else e₁) ~= (if p₂ then t₂ else e₂) := by
  split
  · rw [if_pos (hp.mp ‹_›)]
    exact ht
  · rw [if_neg ((not_congr hp).mp ‹_›)]
    exact he

@[ccongr]
theorem MyRat.max_congr {x₁ x₂ y₁ y₂ : ℚ} (hx : x₁ ~= x₂) (hy : y₁ ~= y₂) :
    x₁.max y₁ ~= x₂.max y₂ := by
  dsimp [max]
  ccongr <;> assumption

theorem MyRat.le_max_of_le_left {x y z : ℚ} (h : x ≤ y) : x ≤ y.max z := by
  dsimp [max]
  split
  · exact trans h ‹_›
  · assumption

theorem MyRat.le_max_right_le_right {x y z : ℚ} (h : x ≤ z) : x ≤ y.max z := by
  dsimp [max]
  split
  · assumption
  · exact trans h (MyRat.le_of_not_le ‹_›)

theorem MyRat.lt_max_of_lt_left {x y z : ℚ} (h : x < y) : x < y.max z := by
  dsimp [max]
  split
  · exact trans h ‹_›
  · assumption

theorem MyRat.lt_max_of_lt_right {x y z : ℚ} (h : x < z) : x < y.max z := by
  dsimp [max]
  split
  · assumption
  · exact trans h (MyRat.le_of_not_le ‹_›)

theorem MyRat.le_min {x y z : ℚ} : x ≤ y.min z ↔ x ≤ y ∧ x ≤ z := by
  dsimp [min]
  split
  · constructor
    · rename_i h
      intro h'
      exact ⟨h', MyRat.le_trans h' h⟩
    · exact And.left
  · constructor
    · rename_i h
      intro h'
      exact ⟨MyRat.le_trans h' (MyRat.le_of_not_le h), h'⟩
    · exact And.right

theorem MyRat.min_le_of_left_le {x y z : ℚ} (h : x ≤ z) : x.min y ≤ z := by
  dsimp [min]
  split
  · assumption
  · exact trans (MyRat.le_of_not_le ‹_›) h

theorem MyRat.min_le_of_right_le {x y z : ℚ} (h : y ≤ z) : x.min y ≤ z := by
  dsimp [min]
  split
  · exact trans ‹_› h
  · assumption

theorem MyRat.lt_min {x y z : ℚ} : x < y.min z ↔ x < y ∧ x < z := by
  dsimp [min]
  split
  · constructor
    · rename_i h
      intro h'
      exact ⟨h', trans h' h⟩
    · exact And.left
  · constructor
    · rename_i h
      intro h'
      exact ⟨trans h' (MyRat.le_of_not_le h), h'⟩
    · exact And.right

theorem MyRat.min_lt_of_left_lt {x y z : ℚ} (h : x < z) : x.min y < z := by
  dsimp [min]
  split
  · assumption
  · exact trans (MyRat.le_of_not_le ‹_›) h

theorem MyRat.min_lt_of_right_lt {x y z : ℚ} (h : y < z) : x.min y < z := by
  dsimp [min]
  split
  · exact trans ‹_› h
  · assumption

theorem MyRat.le_abs_self (x : ℚ) : x ≤ x.abs := by
  cnsimp [MyRat.le_abs]

theorem MyRat.neg_abs_le_self (x : ℚ) : -x.abs ≤ x := by
  cnsimp [neg_le_comm x.abs, MyRat.le_abs]

theorem MyRat.neg_le_abs_self (x : ℚ) : -x ≤ x.abs := by
  cnsimp only [MyRat.le_abs]
  exact Or'.inr (MyRat.le_refl _)

theorem MyRat.abs_sub_abs_le (x y : ℚ) : x.abs - y.abs ≤ (x - y).abs := by
  by_cases' h : 0 ≤ x
  · cnsimp only [MyRat.abs_of_nonneg h, MyRat.le_abs]
    apply Or'.inl
    apply sub_le_sub_left
    exact MyRat.le_abs_self _
  · replace h := MyRat.le_of_not_le h
    cnsimp only [MyRat.abs_of_nonpos h, MyRat.le_abs, neg_sub]
    apply Or'.inr
    cnsimp only [sub_eq_add_neg, add_comm (-x), MyRat.add_le_add_iff_right]
    exact MyRat.neg_abs_le_self y

theorem MyRat.abs_mul (x y : ℚ) : (x * y).abs ~= x.abs * y.abs := by
  by_cases' h : 0 ≤ x
  · cnsimp only [MyRat.abs_of_nonneg h]
    by_cases' h' : 0 ≤ y
    · cnsimp [MyRat.abs_of_nonneg h', MyRat.abs_of_nonneg (mul_nonneg h h')]
    · replace h' := MyRat.le_of_not_le h'
      cnsimp [MyRat.abs_of_nonpos h', MyRat.abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos h h')]
  · replace h := MyRat.le_of_not_le h
    cnsimp only [MyRat.abs_of_nonpos h]
    by_cases' h' : 0 ≤ y
    · cnsimp [MyRat.abs_of_nonneg h', MyRat.abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h h')]
    · replace h' := MyRat.le_of_not_le h'
      cnsimp [MyRat.abs_of_nonpos h', MyRat.abs_of_nonneg (mul_nonneg_of_nonpos_of_nonpos h h')]

theorem MyRat.abs_inv (x : ℚ) : x⁻¹.abs ~= x.abs⁻¹ := by
  by_cases' h : 0 ≤ x
  · cnsimp [MyRat.abs_of_nonneg h, MyRat.abs_of_nonneg (inv_nonneg_of_nonneg h)]
  · replace h := MyRat.le_of_not_le h
    cnsimp [MyRat.abs_of_nonpos h, MyRat.abs_of_nonpos (inv_nonpos_of_nonpos h), inv_neg]

theorem MyRat.abs_div (x y : ℚ) : (x / y).abs ~= x.abs / y.abs := by
  cnsimp [div_eq_mul_inv, MyRat.abs_mul, MyRat.abs_inv]

theorem MyRat.abs_add_le (x y : ℚ) : (x + y).abs ≤ x.abs + y.abs := by
  cnsimp only [MyRat.abs_le]
  constructor
  · apply add_le_add
    · exact MyRat.le_abs_self x
    · exact MyRat.le_abs_self y
  · cnsimp only [neg_add_rev, add_comm (-y)]
    apply add_le_add
    · exact MyRat.neg_le_abs_self x
    · exact MyRat.neg_le_abs_self y
