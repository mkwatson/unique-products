module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.Nilpotent
public import Order.HigherRank.SL3UP.Gamma4

/-!
# The torsion-free finite-index subgroup `H₀ ≤ SL₃(ℤ)`

Defines `SL3UP.H0` as the preimage under `SL₃(ℤ) → SL₃(ℤ/4ℤ)` of a Klein four-subgroup
`V4Mod4 ≤ Γ(2)/Γ(4) ≤ SL₃(ℤ/4ℤ)` whose three nontrivial classes `(g - I) / 2 mod 2` fail to be
idempotent in `M₃(ℤ/2ℤ)`. Proves `SL3UP.h0_finiteIndex` (since `Γ(4) ≤ H₀`) and
`SL3UP.h0_torsionFree`: any finite-order `g ∈ H₀` has `g² ∈ Γ(4)` of finite order, hence `g² = 1`
by `gamma4_pow_eq_one`, which forces `(g - I) / 2 mod 2` to be idempotent and hence `g ∈ Γ(4)`,
giving `g = 1`.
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

lemma v0Mat_eq_one : v0Mat = (1 : Matrix (Fin 3) (Fin 3) (ZMod 4)) := by decide

lemma carrier_sq_eq_one {u : Matrix.SpecialLinearGroup (Fin 3) (ZMod 4)}
    (hu : u.1 = v0Mat ∨ u.1 = v1Mat ∨ u.1 = v2Mat ∨ u.1 = v3Mat) : u * u = 1 :=
  Subtype.ext <| by
    change u.1 * u.1 = 1
    rcases hu with h | h | h | h <;> rw [h] <;> decide

/-- The Klein four-subgroup `{v0Mat, v1Mat, v2Mat, v3Mat} ≤ SL₃(ℤ/4ℤ)`. -/
def V4Mod4 : Subgroup (Matrix.SpecialLinearGroup (Fin 3) (ZMod 4)) where
  carrier := { u | u.1 = v0Mat ∨ u.1 = v1Mat ∨ u.1 = v2Mat ∨ u.1 = v3Mat }
  one_mem' := Or.inl v0Mat_eq_one.symm
  mul_mem' := by
    intro a b ha hb
    change a.1 * b.1 = v0Mat ∨ a.1 * b.1 = v1Mat ∨ a.1 * b.1 = v2Mat ∨ a.1 * b.1 = v3Mat
    rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
      rw [ha, hb] <;> decide
  inv_mem' := fun {a} ha => by
    rwa [inv_eq_of_mul_eq_one_right (carrier_sq_eq_one ha)]

/-- Every element of `V4Mod4` has order dividing `2`. -/
theorem v4Mod4_sq_eq_one {u : Matrix.SpecialLinearGroup (Fin 3) (ZMod 4)}
    (hu : u ∈ V4Mod4) : u ^ 2 = 1 :=
  (sq u).symm ▸ carrier_sq_eq_one (by exact hu)

/-- The subgroup `H₀ = mod4Hom⁻¹(V4Mod4) ≤ SL₃(ℤ)`. -/
def H0 : Subgroup SL3Z :=
  V4Mod4.comap mod4Hom

/-- `Γ(4) ≤ H₀`. -/
theorem gamma4_le_h0 : Gamma4 ≤ H0 := fun g hg => by
  change mod4Hom g ∈ V4Mod4
  rw [show mod4Hom g = 1 from hg]
  exact V4Mod4.one_mem

/-- `H₀` has finite index in `SL₃(ℤ)`. -/
theorem h0_finiteIndex : H0.FiniteIndex :=
  have : Gamma4.FiniteIndex := gamma4_finiteIndex
  Subgroup.finiteIndex_of_le gamma4_le_h0

private lemma h0_sq_eq_one_of_pow_eq_one (g : H0) {n : ℕ} (hn : 0 < n) (hgn : g ^ n = 1) :
    g ^ 2 = 1 := by
  let g2 : Gamma4 := ⟨g.1 ^ 2, by change mod4Hom (g.1 ^ 2) = 1; rw [map_pow]; exact v4Mod4_sq_eq_one g.2⟩
  have hg2n : g2 ^ n = 1 := Subtype.ext <| by
    change (g.1 ^ 2) ^ n = 1
    rw [← pow_mul, mul_comm, pow_mul, show g.1 ^ n = 1 from congrArg Subtype.val hgn, one_pow]
  exact Subtype.ext (congrArg (Subtype.val : Gamma4 → SL3Z) (gamma4_pow_eq_one g2 n hn hg2n))

private lemma half_mod2_idempotent_of_sq_eq_one {M X : Matrix (Fin 3) (Fin 3) ℤ}
    (hM : M = 1 + (2 : ℤ) • X) (hsq : M ^ 2 = 1) :
    (X.map (Int.castRingHom (ZMod 2))) ^ 2 = X.map (Int.castRingHom (ZMod 2)) := by
  have hexp : (1 + (2 : ℤ) • X) ^ 2 = 1 + (4 : ℤ) • X + (4 : ℤ) • X ^ 2 := by
    rw [sq, add_mul, mul_add, mul_add]
    simp only [one_mul, mul_one, smul_mul_smul_comm]
    rw [show X * X = X ^ 2 from (sq X).symm]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [← hM, hsq] at hexp
  ext i j
  have hij : (X ^ 2) i j + X i j = 0 := by
    have := congrFun (congrFun hexp i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at this
    linarith
  have hmap : ((X.map (Int.castRingHom (ZMod 2))) ^ 2) i j = (((X ^ 2) i j : ℤ) : ZMod 2) := by
    rw [sq, sq, ← Matrix.map_mul]; rfl
  rw [hmap, eq_neg_of_add_eq_zero_left hij, Int.cast_neg]
  simp only [Matrix.map_apply, Int.coe_castRingHom]
  generalize (X i j : ZMod 2) = z; fin_cases z <;> rfl

private lemma not_sq_eq_one_of_nonidempotent {M : Matrix (Fin 3) (Fin 3) ℤ}
    {V : Matrix (Fin 3) (Fin 3) (ZMod 4)} {C : Matrix (Fin 3) (Fin 3) (ZMod 2)}
    (hMV : M.map (Int.castRingHom (ZMod 4)) = V)
    (hVC : ∀ i j : Fin 3, V i j = (1 : Matrix (Fin 3) (Fin 3) (ZMod 4)) i j + 2 * ((C i j).val : ZMod 4))
    (hnot : C ^ 2 ≠ C) (hsq : M ^ 2 = 1) : False := by
  have hmod : ∀ i j : Fin 3, (((M - 1) i j : ℤ) : ZMod 4) = 2 * ((C i j).val : ZMod 4) := fun i j => by
    have h1 : ((1 : Matrix (Fin 3) (Fin 3) ℤ) i j : ZMod 4) =
        (1 : Matrix (Fin 3) (Fin 3) (ZMod 4)) i j := by fin_cases i <;> fin_cases j <;> simp
    have hMij : (M i j : ZMod 4) = V i j := congrFun (congrFun hMV i) j
    rw [Matrix.sub_apply, Int.cast_sub, h1, hMij, hVC i j, add_sub_cancel_left]
  have h4 : ∀ i j : Fin 3, (4 : ℤ) ∣ (M - 1) i j - 2 * (C i j).val := fun i j =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp (by push_cast; rw [hmod i j, sub_self])
  have heven : ∀ i j : Fin 3, (2 : ℤ) ∣ (M - 1) i j := fun i j => by
    obtain ⟨k, hk⟩ := h4 i j; exact ⟨2 * k + (C i j).val, by linarith⟩
  let X : Matrix (Fin 3) (Fin 3) ℤ := fun i j => (M - 1) i j / 2
  have hMX : M = 1 + (2 : ℤ) • X := Matrix.ext fun i j => by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have := Int.mul_ediv_cancel' (heven i j)
    dsimp only [X]; simp only [Matrix.sub_apply] at this ⊢
    linarith
  have hXmap : X.map (Int.castRingHom (ZMod 2)) = C := Matrix.ext fun i j => by
    simp only [Matrix.map_apply, Int.coe_castRingHom]
    obtain ⟨k, hk⟩ := h4 i j
    have h2 : (2 : ℤ) ∣ X i j - (C i j).val :=
      ⟨k, by linarith [Int.mul_ediv_cancel' (heven i j)]⟩
    have h0 : ((X i j - (C i j).val : ℤ) : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h2
    have hsub : (X i j : ZMod 2) - ((C i j).val : ZMod 2) = 0 := by simpa using h0
    rw [sub_eq_zero.mp hsub, ZMod.natCast_zmod_val]
  exact hnot (hXmap ▸ half_mod2_idempotent_of_sq_eq_one hMX hsq)

/-- `H₀` is torsion-free. -/
theorem h0_torsionFree : IsMulTorsionFree H0 := by
  refine isMulTorsionFree_of_pow_eq_one fun g n hn hgn => ?_
  have hsq : g ^ 2 = 1 := h0_sq_eq_one_of_pow_eq_one g hn hgn
  have hMsq : g.1.1 ^ 2 = 1 := by simpa using congrArg (fun x : H0 => x.1.1) hsq
  rcases (show (mod4Hom g.1).1 = v0Mat ∨ (mod4Hom g.1).1 = v1Mat ∨
    (mod4Hom g.1).1 = v2Mat ∨ (mod4Hom g.1).1 = v3Mat from g.2) with h0 | h1 | h2 | h3
  · let g' : Gamma4 := ⟨g.1, Subtype.ext (by change (mod4Hom g.1).1 = 1; rw [h0, v0Mat_eq_one])⟩
    have hg' : g' ^ 2 = 1 := Subtype.ext (congrArg (Subtype.val : H0 → SL3Z) hsq)
    exact Subtype.ext (congrArg (Subtype.val : Gamma4 → SL3Z) (gamma4_pow_eq_one g' 2 (by decide) hg'))
  · exact False.elim <| not_sq_eq_one_of_nonidempotent (C := x1Mat) h1
      (fun i j => by fin_cases i <;> fin_cases j <;> decide) (by decide) hMsq
  · exact False.elim <| not_sq_eq_one_of_nonidempotent (C := x2Mat) h2
      (fun i j => by fin_cases i <;> fin_cases j <;> decide) (by decide) hMsq
  · exact False.elim <| not_sq_eq_one_of_nonidempotent (C := x3Mat) h3
      (fun i j => by fin_cases i <;> fin_cases j <;> decide) (by decide) hMsq

end SL3UP