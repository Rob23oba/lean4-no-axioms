import NoAxioms.IntNatInstances

structure NNRat where
  num : ℕ
  den : ℕ
  den_nz : den ~!= 0 := by change _ ≠ _; decide

notation "ℚ≥0" => NNRat

theorem NNRat.den_pos (x : ℚ≥0) : 0 < x.den := Nat.pos_of_ne_zero x.den_nz

@[cnsimp]
theorem NNRat.den_eq_zero_iff (x : ℚ≥0) : x.den ~= 0 ↔ False := iff_false_intro x.den_nz

instance : Eqv ℚ≥0 where
  eqv a b := a.num * b.den = b.num * a.den
  refl _ := rfl
  symm h := h.symm
  trans {a b c} h h' := by
    dsimp only at h h' ⊢
    apply Nat.mul_left_cancel' b.den_pos
    rw [← Nat.mul_assoc', Nat.mul_comm b.den, h, Nat.mul_assoc', Nat.mul_comm a.den,
      ← Nat.mul_assoc', h', Nat.mul_comm c.num, Nat.mul_assoc']

theorem NNRat.eqv_iff {x y : ℚ≥0} : x ~= y ↔ x.num * y.den ~= y.num * x.den := Iff.rfl

instance (x y : ℚ≥0) : Decidable (x ~= y) := inferInstanceAs (Decidable (_ = _))

protected def NNRat.ofNat (n : ℕ) : ℚ≥0 := NNRat.mk n 1

instance : NatCast ℚ≥0 := ⟨NNRat.ofNat⟩
instance : OfNat ℚ≥0 n := ⟨NNRat.ofNat n⟩

@[cnsimp] theorem NNRat.num_ofNat (n : ℕ) : (no_index (OfNat.ofNat n) : ℚ≥0).num ~= OfNat.ofNat n := rfl
@[cnsimp] theorem NNRat.den_ofNat (n : ℕ) : (no_index (OfNat.ofNat n) : ℚ≥0).den ~= 1 := rfl

@[cnsimp] theorem NNRat.num_natCast (n : ℕ) : (n : ℚ≥0).num ~= n := rfl
@[cnsimp] theorem NNRat.den_natCast (n : ℕ) : (n : ℚ≥0).den ~= 1 := rfl

theorem NNRat.num_eq_zero_iff {x : ℚ≥0} : x.num ~= 0 ↔ x ~= 0 := by
  cnsimp [eqv_iff]

theorem NNRat.natCast_den_ne_zero (x : ℚ≥0) : (x.den : ℚ≥0) ~!= 0 := by
  cnsimp [eqv_iff]

protected def NNRat.add (x y : ℚ≥0) : ℚ≥0 :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den, mul_ne_zero x.den_nz y.den_nz⟩

protected theorem NNRat.add_congr {x₁ x₂ y₁ y₂ : ℚ≥0} (hx : x₁ ~= x₂) (hy : y₁ ~= y₂) :
    x₁.add y₁ ~= x₂.add y₂ := by
  cnsimp only [NNRat.eqv_iff] at hx hy ⊢
  dsimp only [NNRat.add]
  cnsimp only [add_mul, ← mul_assoc]
  cnrw [mul_right_comm x₁.num, hx, mul_right_comm _ y₂.den, add_right_inj]
  cnrw [mul_right_comm _ _ y₂.den, mul_right_comm _ _ y₁.den]
  cnrw [mul_right_comm y₁.num, hy, mul_right_comm _ x₂.den]

instance : Add ℚ≥0 := ⟨NNRat.add⟩
instance : AddCongr ℚ≥0 where add_congr := NNRat.add_congr

@[cnsimp] theorem NNRat.num_add (x y : ℚ≥0) : (x + y).num ~= x.num * y.den + y.num * x.den := rfl
@[cnsimp] theorem NNRat.den_add (x y : ℚ≥0) : (x + y).den ~= x.den * y.den := rfl

protected theorem NNRat.add_zero (x : ℚ≥0) : x + 0 ~= x := by
  cnsimp [eqv_iff]

protected theorem NNRat.zero_add (x : ℚ≥0) : 0 + x ~= x := by
  cnsimp [eqv_iff]

protected theorem NNRat.add_assoc (x y z : ℚ≥0) : x + y + z ~= x + (y + z) := by
  cnsimp only [eqv_iff, num_add, den_add]
  cnsimp only [add_mul, ← mul_assoc, add_assoc, add_right_inj]
  cnrw [mul_right_comm y.num x.den, mul_right_comm z.num x.den]

protected theorem NNRat.add_comm (x y : ℚ≥0) : x + y ~= y + x := by
  cnsimp only [eqv_iff, num_add, den_add]
  cnsimp only [add_mul, ← mul_assoc]
  rw [Nat.add_comm]
  cnrw [mul_right_comm (_ * _) y.den x.den]

protected theorem NNRat.add_right_cancel (x y z : ℚ≥0) (h : x + z ~= y + z) : x ~= y := by
  cnsimp only [eqv_iff, num_add, den_add] at h ⊢
  cnsimp only [← mul_assoc, add_mul, mul_right_comm z.num x.den, add_left_inj] at h
  cnsimp only [mul_right_comm _ z.den] at h
  cnsimpa only [mul_right_cancel_iff z.den_nz] using h

protected theorem NNRat.add_left_cancel (x y z : ℚ≥0) (h : x + y ~= x + z) : y ~= z := by
  cnrw [NNRat.add_comm] at h
  exact NNRat.add_right_cancel _ _ _ h

protected theorem NNRat.natCast_succ (x : ℕ) : (x.succ : ℚ≥0) ~= (x : ℚ≥0) + 1 := by
  cnsimp [eqv_iff]

protected def NNRat.sub (x y : ℚ≥0) : ℚ≥0 :=
  ⟨x.num * y.den - y.num * x.den, x.den * y.den, mul_ne_zero x.den_nz y.den_nz⟩

def NNRat.mul (x y : ℚ≥0) : ℚ≥0 :=
  ⟨x.num * y.num, x.den * y.den, mul_ne_zero x.den_nz y.den_nz⟩

theorem NNRat.mul_congr {x₁ x₂ y₁ y₂ : ℚ≥0} (hx : x₁ ~= x₂) (hy : y₁ ~= y₂) :
    x₁.mul y₁ ~= x₂.mul y₂ := by
  cnsimp only [NNRat.eqv_iff] at hx hy ⊢
  dsimp only [NNRat.mul]
  cnsimp only [← mul_assoc]
  cnrw [mul_right_comm x₁.num, hx, mul_assoc (x₂.num * _), hy, ← mul_assoc, mul_right_comm x₂.num y₂.num]

instance : Mul ℚ≥0 := ⟨NNRat.mul⟩
instance : MulCongr ℚ≥0 where mul_congr := NNRat.mul_congr

@[cnsimp] theorem NNRat.num_mul (x y : ℚ≥0) : (x * y).num ~= x.num * y.num := rfl
@[cnsimp] theorem NNRat.den_mul (x y : ℚ≥0) : (x * y).den ~= x.den * y.den := rfl

protected theorem NNRat.mul_one (x : ℚ≥0) : x * 1 ~= x := by
  cnsimp [eqv_iff]

protected theorem NNRat.one_mul (x : ℚ≥0) : 1 * x ~= x := by
  cnsimp [eqv_iff]

protected theorem NNRat.mul_zero (x : ℚ≥0) : x * 0 ~= 0 := by
  cnsimp [eqv_iff]

protected theorem NNRat.zero_mul (x : ℚ≥0) : 0 * x ~= 0 := by
  cnsimp [eqv_iff]

protected theorem NNRat.mul_assoc (x y z : ℚ≥0) : x * y * z ~= x * (y * z) := by
  cnsimp [NNRat.eqv_iff, mul_assoc]

protected theorem NNRat.mul_comm (x y : ℚ≥0) : x * y ~= y * x := by
  cnsimp [NNRat.eqv_iff]
  cnrw [mul_comm x.num, mul_comm y.den]

protected theorem NNRat.mul_right_cancel (x y z : ℚ≥0) (hz : z ~!= 0) (h : x * z ~= y * z) : x ~= y := by
  cnsimp only [eqv_iff, num_mul, den_mul] at h ⊢
  cnsimp only [← mul_assoc, mul_right_cancel_iff z.den_nz] at h
  cnsimp only [mul_right_comm _ z.num] at h
  cnsimpa only [mul_right_cancel_iff (num_eq_zero_iff.not.mpr hz)] using h

protected theorem NNRat.mul_left_cancel (x y z : ℚ≥0) (hx : x ~!= 0) (h : x * y ~= x * z) : y ~= z := by
  cnrw [NNRat.mul_comm] at h
  exact NNRat.mul_right_cancel _ _ _ hx h

protected theorem NNRat.mul_add (x y z : ℚ≥0) : x * (y + z) ~= x * y + x * z := by
  cnsimp only [eqv_iff, num_mul, num_add, den_add, den_mul]
  cnsimp only [← mul_assoc, mul_right_comm _ y.den x.den, mul_right_cancel_iff (_ : ℚ≥0).den_nz]
  cnsimp only [mul_add, ← mul_assoc, add_mul]
  cnrw [mul_right_comm _ z.den, mul_right_comm _ y.den]

protected theorem NNRat.add_mul (x y z : ℚ≥0) : (x + y) * z ~= x * z + y * z := by
  cnsimp [NNRat.mul_comm _ z, NNRat.mul_add]

def NNRat.inv (x : ℚ≥0) : ℚ≥0 :=
  if h : x.num = 0 then 0
  else ⟨x.den, x.num, h⟩

theorem NNRat.inv_congr {x₁ x₂ : ℚ≥0} (hx : x₁ ~= x₂) : x₁.inv ~= x₂.inv := by
  cnsimp only [NNRat.eqv_iff] at hx ⊢
  dsimp only [NNRat.inv]
  split
  · rename_i h'
    change x₁.num ~= 0 at h'
    cnsimp only [h', zero_mul, zero_eq_mul, den_eq_zero_iff, or'_false] at hx
    rw [hx]
    rfl
  · have h' : x₂.num ~!= 0 := by
      intro h
      apply ‹¬_›
      cnsimpa [h] using hx
    rw [dif_neg (show x₂.num ≠ 0 from h')]
    cnrw [mul_comm, hx]

protected theorem NNRat.inv_mul_cancel (x : ℚ≥0) (hx : x ~!= 0) : x.inv * x ~= 1 := by
  dsimp only [inv]
  rw [dif_neg (show x.num ≠ 0 from num_eq_zero_iff.not.mpr hx)]
  cnsimp only [eqv_iff, num_mul, den_ofNat, mul_one, num_ofNat, den_mul, one_mul]
  cnrw [mul_comm x.den]

instance : Inv ℚ≥0 := ⟨NNRat.inv⟩
instance : InvCongr ℚ≥0 := ⟨NNRat.inv_congr⟩

protected def NNRat.div (x y : ℚ≥0) : ℚ≥0 := x * y⁻¹

theorem NNRat.div_congr {x₁ x₂ y₁ y₂ : ℚ≥0} (hx : x₁ ~= x₂) (hy : y₁ ~= y₂) :
    x₁.div y₁ ~= x₂.div y₂ := by
  dsimp [NNRat.div]
  ccongr <;> assumption

instance : Div ℚ≥0 := ⟨NNRat.div⟩
instance : DivCongr ℚ≥0 where div_congr := NNRat.div_congr

@[cnsimp]
theorem NNRat.num_div_den (x : ℚ≥0) : x.num / x.den ~= x := by
  change (x.num : ℚ≥0) * (x.den : ℚ≥0).inv ~= x
  dsimp only [NNRat.inv]
  split
  · rename_i h
    change _ ~= (_ : ℕ) at h
    cnsimp at h
  · cnsimp [NNRat.eqv_iff]

instance : Semifield ℚ≥0 where
  mul_one := NNRat.mul_one
  one_mul := NNRat.one_mul
  mul_assoc := NNRat.mul_assoc
  mul_zero := NNRat.mul_zero
  zero_mul := NNRat.zero_mul
  add_zero := NNRat.add_zero
  zero_add := NNRat.zero_add
  add_assoc := NNRat.add_assoc
  add_comm := NNRat.add_comm
  natCast_zero := rfl
  natCast_succ := NNRat.natCast_succ
  mul_add := NNRat.mul_add
  add_mul := NNRat.add_mul
  mul_comm := NNRat.mul_comm
  div_eq_mul_inv _ _ := rfl
  exists_pair_ne := by use 0, 1; decide
  inv_zero := rfl
  inv_mul_cancel := NNRat.inv_mul_cancel

instance : IsCancelAdd ℚ≥0 where
  add_left_cancel := NNRat.add_left_cancel
  add_right_cancel := NNRat.add_right_cancel

instance : IsCancelMulWithZero ℚ≥0 where
  mul_left_cancel := NNRat.mul_left_cancel
  mul_right_cancel := NNRat.mul_right_cancel

instance : LE ℚ≥0 where
  le a b := a.num * b.den ≤ b.num * a.den

instance : LT ℚ≥0 where
  lt a b := a.num * b.den < b.num * a.den

instance : DecidableLE ℚ≥0 := fun _ _ => inferInstanceAs (Decidable ((_ : ℕ) ≤ _))
instance : DecidableLT ℚ≥0 := fun _ _ => inferInstanceAs (Decidable ((_ : ℕ) < _))

protected theorem NNRat.le_def (a b : ℚ≥0) : a ≤ b ↔ a.num * b.den ≤ b.num * a.den := by rfl
protected theorem NNRat.lt_def (a b : ℚ≥0) : a < b ↔ a.num * b.den < b.num * a.den := by rfl

protected theorem NNRat.zero_le (x : ℚ≥0) : 0 ≤ x := by
  cnsimp only [NNRat.le_def, num_ofNat, zero_mul, den_ofNat, mul_one]
  exact Nat.zero_le _

protected theorem NNRat.le_iff_exists {a b : ℚ≥0} : a ≤ b ↔ ∃' c, a + c ~= b := by
  constructor
  · intro h
    cnsimp only [NNRat.le_def] at h
    obtain ⟨n, hn⟩ := h.dest
    change (_ : ℕ) ~= _ at hn
    replace hn : ((a.num * b.den + n : ℕ) : ℚ≥0) / a.den / b.den ~= b.num * a.den / a.den / b.den := by
      cnsimp [hn]
    cnsimp only [Nat.cast_add, Nat.cast_mul, mul_div_cancel_right (natCast_den_ne_zero _),
      num_div_den, add_div, div_right_comm _ (a.den : ℚ≥0) (b.den : ℚ≥0)] at hn
    exact .intro _ hn
  · tintro ⟨c, hc⟩
    cnsimp only [NNRat.eqv_iff, NNRat.le_def, NNRat.num_add, NNRat.den_add, add_mul] at hc ⊢
    cnsimp only [← mul_assoc, mul_right_comm a.num c.den] at hc
    replace hc := (Nat.le_add_right _ _).trans (le_of_eq hc)
    exact Nat.le_of_mul_le_mul_right' hc (NNRat.den_pos _)

protected theorem NNRat.le_of_add_le_add_right {a b c : ℚ≥0} (h : a + c ≤ b + c) : a ≤ b := by
  cnsimp only [NNRat.le_iff_exists] at h ⊢
  take ⟨d, hd⟩ := h
  cnsimp only [add_right_comm a c d, add_left_inj] at hd
  exact .intro d hd

protected theorem NNRat.le_of_mul_le_mul_right {a b c : ℚ≥0} (h : a * c ≤ b * c)
    (hc : c ~!= 0) : a ≤ b := by
  cnsimp only [NNRat.le_iff_exists] at h ⊢
  take ⟨d, hd⟩ := h
  replace hd : (a * c + d) / c ~= b := by
    cnsimp [hd, mul_div_cancel_right hc]
  cnsimp only [add_div, mul_div_cancel_right hc] at hd
  exact .intro (d / c) hd

instance : LinearOrder ℚ≥0 where
  le_of_eq _ _ := le_of_eq (α := ℕ)
  le_trans a b c h h' := by
    cnsimp only [NNRat.le_iff_exists] at h h' ⊢
    take ⟨d, hd⟩ := h
    take ⟨e, he⟩ := h'
    use d + e
    cnsimp [← add_assoc, hd, he]
  lt_iff_le_not_le _ _ := Preorder.lt_iff_le_not_le (α := ℕ) _ _
  le_antisymm _ _ := le_antisymm (α := ℕ)
  le_of_not_le _ _ := le_of_not_le (α := ℕ)

instance : IsStrictOrderedRing ℚ≥0 where
  le_of_add_le_add_right _ _ _ := NNRat.le_of_add_le_add_right
  le_of_mul_le_mul_left a b c h h' := by
    cnsimp only [mul_comm a] at h'
    exact NNRat.le_of_mul_le_mul_right h' h.ne'
  le_of_mul_le_mul_right a b c h h' := NNRat.le_of_mul_le_mul_right h' h.ne'
  zero_le_one := by decide
