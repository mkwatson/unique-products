module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.Nilpotent
public import Order.HigherRank.SL3UP.Gamma4

/-!
# The torsion-free finite-index subgroup `H₀ ≤ SL₃(ℤ)`

Defines `H₀` as the preimage under `SL₃(ℤ) → SL₃(ℤ/4ℤ)` of an explicit Klein four-subgroup
`V4Mod4 ≤ Γ(2)/Γ(4) ≤ SL₃(ℤ/4ℤ)` whose three nontrivial classes `(g - I)/2 mod 2` are not
idempotent in `M₃(ℤ/2ℤ)`.

Proves:
- `SL3UP.h0_finiteIndex`: `H₀` has finite index in `SL₃(ℤ)` (since `Γ(4) ≤ H₀`).
- `SL3UP.h0_torsionFree`: `H₀` is torsion-free. Any finite-order `g ∈ H₀` has `g² ∈ Γ(4)` of
  finite order, hence `g² = 1`; writing `g = I + 2X` gives `X² + X = 0`, so `X mod 2` is
  idempotent, forcing `X ≡ 0 mod 2`, hence `g ∈ Γ(4)` and `g = 1`.
-/

@[expose] public section

namespace SL3UP

/-- The four matrices modulo `4` forming the Klein four-subgroup `V4Mod4 ≤ SL₃(ℤ/4ℤ)`. -/
def v0Mat : Matrix (Fin 3) (Fin 3) (ZMod 4) := !![1, 0, 0; 0, 1, 0; 0, 0, 1]
def v1Mat : Matrix (Fin 3) (Fin 3) (ZMod 4) := !![1, 0, 0; 2, 1, 0; 0, 0, 1]
def v2Mat : Matrix (Fin 3) (Fin 3) (ZMod 4) := !![3, 0, 0; 0, 1, 0; 2, 0, 3]
def v3Mat : Matrix (Fin 3) (Fin 3) (ZMod 4) := !![3, 0, 0; 2, 1, 0; 2, 0, 3]

/-- The three nonzero classes `(g - I)/2 mod 2` in `M₃(ℤ/2ℤ)` corresponding to `v1Mat`, `v2Mat`,
and `v3Mat`. -/
def x1Mat : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![0, 0, 0; 1, 0, 0; 0, 0, 0]
def x2Mat : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1, 0, 0; 0, 0, 0; 1, 0, 1]
def x3Mat : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1, 0, 0; 1, 0, 0; 1, 0, 1]

lemma v0Mat_eq_one : v0Mat = (1 : Matrix (Fin 3) (Fin 3) (ZMod 4)) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma v1_mul_v1 : v1Mat * v1Mat = v0Mat := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

lemma v2_mul_v2 : v2Mat * v2Mat = v0Mat := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

lemma v3_mul_v3 : v3Mat * v3Mat = v0Mat := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

lemma v1_mul_v2 : v1Mat * v2Mat = v3Mat := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

lemma v2_mul_v1 : v2Mat * v1Mat = v3Mat := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

lemma v1_mul_v3 : v1Mat * v3Mat = v2Mat := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

lemma v3_mul_v1 : v3Mat * v1Mat = v2Mat := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

lemma v2_mul_v3 : v2Mat * v3Mat = v1Mat := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

lemma v3_mul_v2 : v3Mat * v2Mat = v1Mat := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

lemma carrier_sq_eq_one {u : Matrix.SpecialLinearGroup (Fin 3) (ZMod 4)}
    (hu : u.1 = v0Mat ∨ u.1 = v1Mat ∨ u.1 = v2Mat ∨ u.1 = v3Mat) : u * u = 1 := by
  apply Subtype.ext
  change u.1 * u.1 = (1 : Matrix (Fin 3) (Fin 3) (ZMod 4))
  rw [← v0Mat_eq_one]
  rcases hu with h | h | h | h
  · rw [h, v0Mat_eq_one, mul_one]
  · rw [h, v1_mul_v1]
  · rw [h, v2_mul_v2]
  · rw [h, v3_mul_v3]

/-- The Klein four-subgroup `{v0Mat, v1Mat, v2Mat, v3Mat} ≤ SL₃(ℤ/4ℤ)`. -/
def V4Mod4 : Subgroup (Matrix.SpecialLinearGroup (Fin 3) (ZMod 4)) where
  carrier := { u | u.1 = v0Mat ∨ u.1 = v1Mat ∨ u.1 = v2Mat ∨ u.1 = v3Mat }
  one_mem' := Or.inl v0Mat_eq_one.symm
  mul_mem' := by
    intro a b ha hb
    change (a.1 * b.1 = v0Mat) ∨ (a.1 * b.1 = v1Mat) ∨ (a.1 * b.1 = v2Mat) ∨ (a.1 * b.1 = v3Mat)
    rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb
    · exact Or.inl (by rw [ha, hb, v0Mat_eq_one, one_mul])
    · exact Or.inr (Or.inl (by rw [ha, hb, v0Mat_eq_one, one_mul]))
    · exact Or.inr (Or.inr (Or.inl (by rw [ha, hb, v0Mat_eq_one, one_mul])))
    · exact Or.inr (Or.inr (Or.inr (by rw [ha, hb, v0Mat_eq_one, one_mul])))
    · exact Or.inr (Or.inl (by rw [ha, hb, v0Mat_eq_one, mul_one]))
    · exact Or.inl (by rw [ha, hb, v1_mul_v1])
    · exact Or.inr (Or.inr (Or.inr (by rw [ha, hb, v1_mul_v2])))
    · exact Or.inr (Or.inr (Or.inl (by rw [ha, hb, v1_mul_v3])))
    · exact Or.inr (Or.inr (Or.inl (by rw [ha, hb, v0Mat_eq_one, mul_one])))
    · exact Or.inr (Or.inr (Or.inr (by rw [ha, hb, v2_mul_v1])))
    · exact Or.inl (by rw [ha, hb, v2_mul_v2])
    · exact Or.inr (Or.inl (by rw [ha, hb, v2_mul_v3]))
    · exact Or.inr (Or.inr (Or.inr (by rw [ha, hb, v0Mat_eq_one, mul_one])))
    · exact Or.inr (Or.inr (Or.inl (by rw [ha, hb, v3_mul_v1])))
    · exact Or.inr (Or.inl (by rw [ha, hb, v3_mul_v2]))
    · exact Or.inl (by rw [ha, hb, v3_mul_v3])
  inv_mem' := by
    intro a ha
    have hinv : a⁻¹ = a := inv_eq_of_mul_eq_one_right (carrier_sq_eq_one ha)
    rwa [hinv]

/-- Every element of `V4Mod4` has order dividing `2`. -/
theorem v4Mod4_sq_eq_one {u : Matrix.SpecialLinearGroup (Fin 3) (ZMod 4)}
    (hu : u ∈ V4Mod4) : u ^ 2 = 1 := by
  rw [sq]
  exact carrier_sq_eq_one hu

/-- The subgroup `H₀ = mod4Hom⁻¹(V4Mod4) ≤ SL₃(ℤ)`. -/
def H0 : Subgroup SL3Z :=
  V4Mod4.comap mod4Hom

/-- `Γ(4) ≤ H₀`. -/
theorem gamma4_le_h0 : Gamma4 ≤ H0 := by
  intro g hg
  change mod4Hom g ∈ V4Mod4
  rw [show mod4Hom g = 1 from hg]
  exact V4Mod4.one_mem

/-- `H₀` has finite index in `SL₃(ℤ)`. -/
theorem h0_finiteIndex : H0.FiniteIndex :=
  haveI : Gamma4.FiniteIndex := gamma4_finiteIndex
  Subgroup.finiteIndex_of_le gamma4_le_h0

private lemma sq_mem_gamma4 (g : H0) : g.1 ^ 2 ∈ Gamma4 := by
  change mod4Hom (g.1 ^ 2) = 1
  rw [map_pow]
  exact v4Mod4_sq_eq_one g.2

private lemma h0_sq_eq_one_of_pow_eq_one (g : H0) {n : ℕ} (hn : 0 < n) (hgn : g ^ n = 1) :
    g ^ 2 = 1 := by
  let g2 : Gamma4 := ⟨g.1 ^ 2, sq_mem_gamma4 g⟩
  have hg2n : g2 ^ n = 1 := by
    apply Subtype.ext
    change (g.1 ^ 2) ^ n = 1
    rw [← pow_mul, mul_comm, pow_mul]
    have hgn' : g.1 ^ n = 1 := congrArg Subtype.val hgn
    rw [hgn', one_pow]
  have hg2 : g2 = 1 := gamma4_pow_eq_one g2 n hn hg2n
  exact Subtype.ext (congrArg (Subtype.val : Gamma4 → SL3Z) hg2)

private lemma int_dvd_two_of_zmod4_eq_two_mul {a : ℤ} {c : ZMod 2}
    (h : (a : ZMod 4) = 2 * (c.val : ZMod 4)) : (2 : ℤ) ∣ a := by
  have hcast : ((a - 2 * (c.val : ℤ) : ℤ) : ZMod 4) = 0 := by
    push_cast
    rw [h, sub_self]
  have h4 : (4 : ℤ) ∣ a - 2 * (c.val : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hcast
  obtain ⟨k, hk⟩ := h4
  exact ⟨2 * k + c.val, by linarith⟩

private lemma int_cast_zmod2_of_two_mul_zmod4 {x : ℤ} {c : ZMod 2}
    (h : ((2 * x : ℤ) : ZMod 4) = 2 * (c.val : ZMod 4)) : (x : ZMod 2) = c := by
  have hcast : ((2 * (x - (c.val : ℤ)) : ℤ) : ZMod 4) = 0 := by
    push_cast
    rw [mul_sub]
    push_cast at h
    rw [h, sub_self]
  have h4 : (4 : ℤ) ∣ 2 * (x - (c.val : ℤ)) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hcast
  have h2 : (2 : ℤ) ∣ x - (c.val : ℤ) := by
    obtain ⟨k, hk⟩ := h4
    exact ⟨k, by linarith⟩
  have hz2 : ((x - (c.val : ℤ) : ℤ) : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h2
  have hsub : (x : ZMod 2) - (c.val : ZMod 2) = 0 := by simpa using hz2
  rw [sub_eq_zero.mp hsub, ZMod.natCast_zmod_val]

private lemma half_mod2_idempotent_of_sq_eq_one {M X : Matrix (Fin 3) (Fin 3) ℤ}
    (hM : M = 1 + (2 : ℤ) • X) (hsq : M ^ 2 = 1) :
    (X.map (Int.castRingHom (ZMod 2))) ^ 2 = X.map (Int.castRingHom (ZMod 2)) := by
  have hexp : (1 + (2 : ℤ) • X) ^ 2 = 1 + (4 : ℤ) • X + (4 : ℤ) • X ^ 2 := by
    rw [sq, add_mul, mul_add, mul_add]
    simp only [one_mul, mul_one, smul_mul_smul_comm]
    rw [show X * X = X ^ 2 from (sq X).symm]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [← hM, hsq] at hexp
  have hX2 : X ^ 2 + X = 0 := by
    ext i j
    have hij := congrFun (congrFun hexp i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hij ⊢
    linarith
  ext i j
  have hmap : ((X.map (Int.castRingHom (ZMod 2))) ^ 2) i j =
      (((X ^ 2) i j : ℤ) : ZMod 2) := by
    rw [sq, sq, ← Matrix.map_mul]
    rfl
  rw [hmap]
  simp only [Matrix.map_apply, Int.coe_castRingHom]
  have hij : (X ^ 2) i j + X i j = 0 := by
    simpa using congrFun (congrFun hX2 i) j
  have hneg : (X ^ 2) i j = -X i j := eq_neg_of_add_eq_zero_left hij
  rw [hneg, Int.cast_neg]
  generalize (X i j : ZMod 2) = z
  fin_cases z <;> rfl

private lemma v1Mat_spec (i j : Fin 3) :
    v1Mat i j = (1 : Matrix (Fin 3) (Fin 3) (ZMod 4)) i j + 2 * ((x1Mat i j).val : ZMod 4) := by
  fin_cases i <;> fin_cases j <;> decide

private lemma v2Mat_spec (i j : Fin 3) :
    v2Mat i j = (1 : Matrix (Fin 3) (Fin 3) (ZMod 4)) i j + 2 * ((x2Mat i j).val : ZMod 4) := by
  fin_cases i <;> fin_cases j <;> decide

private lemma v3Mat_spec (i j : Fin 3) :
    v3Mat i j = (1 : Matrix (Fin 3) (Fin 3) (ZMod 4)) i j + 2 * ((x3Mat i j).val : ZMod 4) := by
  fin_cases i <;> fin_cases j <;> decide

private lemma x1Mat_not_idempotent : x1Mat ^ 2 ≠ x1Mat := by
  intro h
  have := congrFun (congrFun h 1) 0
  simp [sq, Matrix.mul_apply, Fin.sum_univ_three, x1Mat] at this

private lemma x2Mat_not_idempotent : x2Mat ^ 2 ≠ x2Mat := by
  intro h
  have := congrFun (congrFun h 2) 0
  simp [sq, Matrix.mul_apply, Fin.sum_univ_three, x2Mat] at this

private lemma x3Mat_not_idempotent : x3Mat ^ 2 ≠ x3Mat := by
  intro h
  have := congrFun (congrFun h 2) 0
  simp [sq, Matrix.mul_apply, Fin.sum_univ_three, x3Mat] at this

private lemma not_sq_eq_one_of_nonidempotent {M : Matrix (Fin 3) (Fin 3) ℤ}
    {C : Matrix (Fin 3) (Fin 3) (ZMod 2)}
    (hmod : ∀ i j : Fin 3,
      (M i j : ZMod 4) =
        (1 : Matrix (Fin 3) (Fin 3) (ZMod 4)) i j + 2 * ((C i j).val : ZMod 4))
    (hnot : C ^ 2 ≠ C) (hsq : M ^ 2 = 1) : False := by
  have heven : ∀ i j : Fin 3, (2 : ℤ) ∣ M i j - (1 : Matrix (Fin 3) (Fin 3) ℤ) i j := by
    intro i j
    apply int_dvd_two_of_zmod4_eq_two_mul (c := C i j)
    have h1cast : ((1 : Matrix (Fin 3) (Fin 3) ℤ) i j : ZMod 4) =
        (1 : Matrix (Fin 3) (Fin 3) (ZMod 4)) i j := by
      fin_cases i <;> fin_cases j <;> simp
    rw [Int.cast_sub, h1cast, hmod i j, add_sub_cancel_left]
  let X : Matrix (Fin 3) (Fin 3) ℤ := fun i j => (M i j - (1 : Matrix (Fin 3) (Fin 3) ℤ) i j) / 2
  have hMX : M = 1 + (2 : ℤ) • X := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    change M i j = (1 : Matrix (Fin 3) (Fin 3) ℤ) i j + 2 * ((M i j - (1 : Matrix (Fin 3) (Fin 3) ℤ) i j) / 2)
    have hmul := Int.mul_ediv_cancel' (heven i j)
    linarith
  have hXmap : X.map (Int.castRingHom (ZMod 2)) = C := by
    ext i j
    simp only [Matrix.map_apply, Int.coe_castRingHom]
    apply int_cast_zmod2_of_two_mul_zmod4
    have h1cast : ((1 : Matrix (Fin 3) (Fin 3) ℤ) i j : ZMod 4) =
        (1 : Matrix (Fin 3) (Fin 3) (ZMod 4)) i j := by
      fin_cases i <;> fin_cases j <;> simp
    have h2X : 2 * X i j = M i j - (1 : Matrix (Fin 3) (Fin 3) ℤ) i j :=
      Int.mul_ediv_cancel' (heven i j)
    rw [h2X, Int.cast_sub, h1cast, hmod i j, add_sub_cancel_left]
  have hidemp := half_mod2_idempotent_of_sq_eq_one hMX hsq
  rw [hXmap] at hidemp
  exact hnot hidemp

/-- `H₀` is torsion-free. -/
theorem h0_torsionFree : IsMulTorsionFree H0 := by
  apply isMulTorsionFree_of_pow_eq_one
  intro g n hn hgn
  have hsq : g ^ 2 = 1 := h0_sq_eq_one_of_pow_eq_one g hn hgn
  have hMsq : g.1.1 ^ 2 = 1 := by
    have := congrArg (fun x : H0 => x.1.1) hsq
    simpa using this
  have hmod_entry : ∀ (V : Matrix (Fin 3) (Fin 3) (ZMod 4)),
      (mod4Hom g.1).1 = V → ∀ i j : Fin 3, (g.1.1 i j : ZMod 4) = V i j := by
    intro V hV i j
    have := congrFun (congrFun hV i) j
    simpa [mod4Hom] using this
  rcases g.2 with h0 | h1 | h2 | h3
  · have hker : g.1 ∈ Gamma4 := by
      apply Subtype.ext
      change (mod4Hom g.1).1 = (1 : Matrix (Fin 3) (Fin 3) (ZMod 4))
      rw [h0, v0Mat_eq_one]
    let g' : Gamma4 := ⟨g.1, hker⟩
    have hg' : g' ^ 2 = 1 := by
      apply Subtype.ext
      exact congrArg (Subtype.val : H0 → SL3Z) hsq
    exact Subtype.ext (congrArg (Subtype.val : Gamma4 → SL3Z) (gamma4_pow_eq_one g' 2 (by decide) hg'))
  · exact False.elim <| not_sq_eq_one_of_nonidempotent
      (fun i j => (hmod_entry v1Mat h1 i j).trans (v1Mat_spec i j))
      x1Mat_not_idempotent hMsq
  · exact False.elim <| not_sq_eq_one_of_nonidempotent
      (fun i j => (hmod_entry v2Mat h2 i j).trans (v2Mat_spec i j))
      x2Mat_not_idempotent hMsq
  · exact False.elim <| not_sq_eq_one_of_nonidempotent
      (fun i j => (hmod_entry v3Mat h3 i j).trans (v3Mat_spec i j))
      x3Mat_not_idempotent hMsq

end SL3UP
