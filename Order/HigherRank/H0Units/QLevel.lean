module

public import Order.HigherRank.H0Units.PadicClosure
public import Mathlib.GroupTheory.PGroup

/-!
# Level-`2^t` quotients `Q_t = H0Padic / Γ_{2^t}(ℤ₂)` and their normal forms

For every `t ≥ 2`, defines the finite quotient `Q t ht = {M ∈ SL₃(ℤ/2^t ℤ) | M mod 4 ∈ V4Mod4}`
and proves `normalForm_bijective`, `isPGroup_Q`, `normalForm_dvd_of_redQ_eq_one`, and
`commutator_mem_ker_redQ`.

The proof inducts on `t ≥ 2`: the kernel of `Q (t + 1) → Q t` is central in `Q (t + 1)` and
isomorphic to `sl₃(𝔽₂)` via `1 + 2^t • B`, and the `2`-power orders of the eight explicit
generators `z₁, …, z₆, x, y` (using Lifting The Exponent for `5`) produce a basis of `sl₃(𝔽₂)`.
-/

@[expose] public section

namespace H0Units.QLevel

open Matrix

/-- Reduction homomorphism `SL₃(ℤ/2^t₂ ℤ) →* SL₃(ℤ/2^t₁ ℤ)` for `t₁ ≤ t₂`. -/
def redSL3 {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    Matrix.SpecialLinearGroup (Fin 3) (ZMod (2 ^ t₂)) →*
    Matrix.SpecialLinearGroup (Fin 3) (ZMod (2 ^ t₁)) :=
  Matrix.SpecialLinearGroup.map (ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ t₁)))

lemma redSL3_comp {t₁ t₂ t₃ : ℕ} (h₁₂ : t₁ ≤ t₂) (h₂₃ : t₂ ≤ t₃) (M) :
    redSL3 h₁₂ (redSL3 h₂₃ M) = redSL3 (h₁₂.trans h₂₃) M := by
  apply Subtype.ext; ext i j
  change (ZMod.castHom (pow_dvd_pow 2 h₁₂) (ZMod (2 ^ t₁))).comp
      (ZMod.castHom (pow_dvd_pow 2 h₂₃) (ZMod (2 ^ t₂))) (M.1 i j) =
    ZMod.castHom (pow_dvd_pow 2 (h₁₂.trans h₂₃)) (ZMod (2 ^ t₁)) (M.1 i j)
  rw [ZMod.castHom_comp]

/-- The finite level-`2^t` quotient `Q_t ≤ SL₃(ℤ/2^t ℤ)` for `t ≥ 2`. -/
def Q (t : ℕ) (ht : 2 ≤ t) : Subgroup (Matrix.SpecialLinearGroup (Fin 3) (ZMod (2 ^ t))) :=
  V4Mod4.comap (redSL3 ht)

/-- Transition homomorphism `Q t₂ →* Q t₁` for `2 ≤ t₁ ≤ t₂`. -/
def redQ {t₁ t₂ : ℕ} (h₁ : 2 ≤ t₁) (h₁₂ : t₁ ≤ t₂) :
    Q t₂ (h₁.trans h₁₂) →* Q t₁ h₁ where
  toFun g := ⟨redSL3 h₁₂ g.1, by change redSL3 h₁ (redSL3 h₁₂ g.1) ∈ V4Mod4; rw [redSL3_comp]; exact g.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a.1 b.1)

/-- Projection `H0Padic →* Q t ht` induced by `modPow2PadicHom t`. -/
noncomputable def padicToQ (t : ℕ) (ht : 2 ≤ t) : H0Padic →* Q t ht where
  toFun g := ⟨modPow2PadicHom t g.1, by
    change redSL3 ht (modPow2PadicHom t g.1) ∈ V4Mod4
    have hred : redSL3 ht (modPow2PadicHom t g.1) = modPow2PadicHom 2 g.1 := by
      apply Subtype.ext; ext i j
      exact congrFun (congrArg DFunLike.coe (PadicInt.zmod_cast_comp_toZModPow (p := 2) 2 t ht)) (g.1.1 i j)
    rw [hred]; exact g.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a.1 b.1)

lemma redQ_padicToQ {t₁ t₂ : ℕ} (h₁ : 2 ≤ t₁) (h₁₂ : t₁ ≤ t₂) (g : H0Padic) :
    redQ h₁ h₁₂ (padicToQ t₂ (h₁.trans h₁₂) g) = padicToQ t₁ h₁ g :=
  Subtype.ext <| Subtype.ext <| Matrix.ext fun i j =>
    congrFun (congrArg DFunLike.coe (PadicInt.zmod_cast_comp_toZModPow (p := 2) t₁ t₂ h₁₂)) (g.1.1 i j)

/-! ### Lifting The Exponent for `5` and the eight generators of `Q t` -/

/-- Lifting The Exponent for `5` at `p = 2`: `5^(2^k) = 1 + 2^(k+2) * u` with `u` odd. -/
lemma five_pow_two_pow (k : ℕ) : ∃ u : ℕ, u % 2 = 1 ∧ 5 ^ (2 ^ k) = 1 + 2 ^ (k + 2) * u := by
  induction k with
  | zero => exact ⟨1, rfl, by norm_num⟩
  | succ k ih =>
    obtain ⟨u, hu, heq⟩ := ih
    refine ⟨u + 2 ^ (k + 1) * u ^ 2, ?_, ?_⟩
    · have : 2 ∣ 2 ^ (k + 1) * u ^ 2 := dvd_mul_of_dvd_left (dvd_pow_self 2 (Nat.succ_ne_zero k)) _
      omega
    · calc 5 ^ (2 ^ (k + 1)) = (1 + 2 ^ (k + 2) * u) ^ 2 := by rw [← heq, ← pow_mul, ← pow_succ]
        _ = 1 + 2 ^ (k + 3) * (u + 2 ^ (k + 1) * u ^ 2) := by
            have h1 : 2 * 2 ^ (k + 2) = 2 ^ (k + 3) := (pow_succ' 2 (k + 2)).symm
            have h2 : (2 ^ (k + 2)) ^ 2 = 2 ^ (k + 3) * 2 ^ (k + 1) := by
              rw [← pow_mul, ← pow_add]; congr 1; omega
            linear_combination u * h1 + u ^ 2 * h2

/-- `5` as a unit in `ZMod (2 ^ t)`. -/
noncomputable def fiveUnit (t : ℕ) : (ZMod (2 ^ t))ˣ :=
  ((ZMod.isUnit_iff_coprime 5 (2 ^ t)).mpr ((by decide : Nat.Coprime 5 2).pow_right t)).unit

/-- The inverse of `5` in `ZMod (2 ^ t)`. -/
noncomputable def fiveInv (t : ℕ) : ZMod (2 ^ t) :=
  ((fiveUnit t)⁻¹ : (ZMod (2 ^ t))ˣ)

@[simp] lemma fiveUnit_val (t : ℕ) : (fiveUnit t : ZMod (2 ^ t)) = 5 := IsUnit.unit_spec _
@[simp] lemma fiveUnit_mul_fiveInv (t : ℕ) : (fiveUnit t : ZMod (2 ^ t)) * fiveInv t = 1 := (fiveUnit t).mul_inv
@[simp] lemma fiveInv_mul_fiveUnit (t : ℕ) : fiveInv t * (fiveUnit t : ZMod (2 ^ t)) = 1 := (fiveUnit t).inv_mul

lemma fiveInv_two : fiveInv 2 = 1 := by
  have h := fiveUnit_mul_fiveInv 2
  rw [fiveUnit_val, show (5 : ZMod (2 ^ 2)) = 1 by decide, one_mul] at h
  exact h

lemma castHom_fiveInv {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ t₁)) (fiveInv t₂) = fiveInv t₁ := by
  have hmul : (fiveUnit t₁ : ZMod (2 ^ t₁)) *
      ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ t₁)) (fiveInv t₂) = 1 := by
    rw [show (fiveUnit t₁ : ZMod (2 ^ t₁)) =
      ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ t₁)) (fiveUnit t₂ : ZMod (2 ^ t₂)) by
        rw [fiveUnit_val, fiveUnit_val, map_ofNat], ← map_mul, fiveUnit_mul_fiveInv, map_one]
  calc ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ t₁)) (fiveInv t₂)
      = fiveInv t₁ * ((fiveUnit t₁ : ZMod (2 ^ t₁)) *
          ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ t₁)) (fiveInv t₂)) := by
        rw [← mul_assoc, fiveInv_mul_fiveUnit, one_mul]
    _ = fiveInv t₁ := by rw [hmul, mul_one]

/-- Diagonal matrix `diag(5, 5⁻¹, 1)` (at `(i, j)`) in `SL₃(ℤ/2^t ℤ)`. -/
noncomputable def diagFive (t : ℕ) (i j : Fin 3) (hij : i ≠ j) :
    Matrix.SpecialLinearGroup (Fin 3) (ZMod (2 ^ t)) :=
  ⟨Matrix.diagonal fun k => if k = i then (fiveUnit t : ZMod (2 ^ t)) else if k = j then fiveInv t else 1,
    by rw [Matrix.det_diagonal, Fin.prod_univ_three]
       fin_cases i <;> fin_cases j <;> simp_all [-fiveUnit_val]⟩

lemma diagFive_mem_Q {t : ℕ} (ht : 2 ≤ t) (i j : Fin 3) (hij : i ≠ j) :
    diagFive t i j hij ∈ Q t ht := by
  change redSL3 ht (diagFive t i j hij) ∈ V4Mod4
  have h1 : redSL3 ht (diagFive t i j hij) = 1 := by
    apply Subtype.ext; ext r s
    change ZMod.castHom (pow_dvd_pow 2 ht) (ZMod (2 ^ 2)) ((diagFive t i j hij).1 r s) =
      (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ 2))) r s
    have hfi : ZMod.castHom (pow_dvd_pow 2 ht) (ZMod 4) (fiveInv t) = 1 :=
      (castHom_fiveInv ht).trans fiveInv_two
    have h5 : ZMod.castHom (pow_dvd_pow 2 ht) (ZMod 4) (5 : ZMod (2 ^ t)) = 1 := by
      rw [map_ofNat]; decide
    simp only [diagFive, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> simp [fiveUnit_val, h5, hfi, -ZMod.castHom_apply]
  rw [h1]; exact V4Mod4.one_mem

private lemma diagFive_pow (t : ℕ) (i j : Fin 3) (hij : i ≠ j) (n : ℕ) :
    (diagFive t i j hij ^ n).1 = Matrix.diagonal fun k =>
      if k = i then (fiveUnit t : ZMod (2 ^ t)) ^ n else if k = j then fiveInv t ^ n else 1 := by
  change (diagFive t i j hij).1 ^ n = _
  rw [diagFive, Matrix.diagonal_pow]
  congr 1; funext k; split_ifs <;> simp_all

lemma slTransvection_four_mem_V4 {t : ℕ} (ht : 2 ≤ t) (i j : Fin 3) (hij : i ≠ j) :
    slTransvection i j hij (4 : ZMod (2 ^ t)) ∈ Q t ht := by
  change redSL3 ht (slTransvection i j hij (4 : ZMod (2 ^ t))) ∈ V4Mod4
  have h1 : redSL3 ht (slTransvection i j hij (4 : ZMod (2 ^ t))) = 1 := by
    rw [redSL3, map_slTransvection,
      show ZMod.castHom (pow_dvd_pow 2 ht) (ZMod (2 ^ 2)) (4 : ZMod (2 ^ t)) = 0 by rw [map_ofNat]; decide,
      slTransvection_zero]
  rw [h1]; exact V4Mod4.one_mem

/-- The six level-`4` generators `z₁, …, z₆ ∈ Q t`. -/
noncomputable def zGen (t : ℕ) (ht : 2 ≤ t) : Fin 6 → Q t ht
  | 0 => ⟨slTransvection 0 1 (by decide) 4, slTransvection_four_mem_V4 ht 0 1 (by decide)⟩
  | 1 => ⟨slTransvection 0 2 (by decide) 4, slTransvection_four_mem_V4 ht 0 2 (by decide)⟩
  | 2 => ⟨slTransvection 1 2 (by decide) 4, slTransvection_four_mem_V4 ht 1 2 (by decide)⟩
  | 3 => ⟨slTransvection 2 1 (by decide) 4, slTransvection_four_mem_V4 ht 2 1 (by decide)⟩
  | 4 => ⟨diagFive t 0 1 (by decide), diagFive_mem_Q ht 0 1 (by decide)⟩
  | 5 => ⟨diagFive t 1 2 (by decide), diagFive_mem_Q ht 1 2 (by decide)⟩

/-- Generator `x = I + 2 E_{10} ∈ Q t`. -/
def xGen (t : ℕ) (ht : 2 ≤ t) : Q t ht :=
  ⟨slTransvection 1 0 (by decide) 2, by
    change (redSL3 ht _).1 = v0Mat ∨ (redSL3 ht _).1 = v1Mat ∨ _
    right; left; ext i j
    change ZMod.castHom (pow_dvd_pow 2 ht) (ZMod (2 ^ 2))
      ((slTransvection 1 0 (by decide) (2 : ZMod (2 ^ t))).1 i j) = v1Mat i j
    fin_cases i <;> fin_cases j <;>
      simp [slTransvection, Matrix.transvection, v1Mat, map_ofNat, -ZMod.castHom_apply]⟩

/-- Generator `y = diag(-1, 1, -1) + 2 E_{20} ∈ Q t`. -/
def yGen (t : ℕ) (ht : 2 ≤ t) : Q t ht :=
  ⟨⟨!![-1, 0, 0; 0, 1, 0; 2, 0, -1], by rw [Matrix.det_fin_three]; simp⟩, by
    change (redSL3 ht _).1 = v0Mat ∨ (redSL3 ht _).1 = v1Mat ∨ (redSL3 ht _).1 = v2Mat ∨ _
    right; right; left; ext i j
    change ZMod.castHom (pow_dvd_pow 2 ht) (ZMod (2 ^ 2))
      ((!![-1, 0, 0; 0, 1, 0; 2, 0, -1] : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ t))) i j) = v2Mat i j
    fin_cases i <;> fin_cases j <;> simp [v2Mat, map_ofNat, -ZMod.castHom_apply] <;> decide⟩

/-- Unified indexing of the eight generators `(z₁, …, z₆, x, y)` of `Q t`. -/
noncomputable def qGen (t : ℕ) (ht : 2 ≤ t) : Fin 8 → Q t ht
  | 0 => zGen t ht 0 | 1 => zGen t ht 1 | 2 => zGen t ht 2 | 3 => zGen t ht 3
  | 4 => zGen t ht 4 | 5 => zGen t ht 5 | 6 => xGen t ht | 7 => yGen t ht

/-- Order bound exponent for each of the eight generators at level `t`. -/
def qGenExp (t : ℕ) (j : Fin 8) : ℕ :=
  if j.val < 6 then 2 ^ (t - 2) else 2 ^ (t - 1)

lemma redQ_zGen {t₁ t₂ : ℕ} (h₁ : 2 ≤ t₁) (h₁₂ : t₁ ≤ t₂) (i : Fin 6) :
    redQ h₁ h₁₂ (zGen t₂ (h₁.trans h₁₂) i) = zGen t₁ h₁ i := by
  fin_cases i
  all_goals
    apply Subtype.ext; apply Subtype.ext; ext r s
    change ZMod.castHom (pow_dvd_pow 2 h₁₂) (ZMod (2 ^ t₁))
      ((zGen t₂ (h₁.trans h₁₂) _).1.1 r s) = (zGen t₁ h₁ _).1.1 r s
    fin_cases r <;> fin_cases s <;>
      simp [zGen, diagFive, slTransvection, Matrix.transvection,
        fiveUnit_val, castHom_fiveInv h₁₂, map_ofNat, -ZMod.castHom_apply]

lemma redQ_xGen {t₁ t₂ : ℕ} (h₁ : 2 ≤ t₁) (h₁₂ : t₁ ≤ t₂) :
    redQ h₁ h₁₂ (xGen t₂ (h₁.trans h₁₂)) = xGen t₁ h₁ := by
  apply Subtype.ext; apply Subtype.ext; ext r s
  change ZMod.castHom (pow_dvd_pow 2 h₁₂) (ZMod (2 ^ t₁)) ((xGen t₂ _).1.1 r s) = (xGen t₁ h₁).1.1 r s
  fin_cases r <;> fin_cases s <;>
    simp [xGen, slTransvection, Matrix.transvection, map_ofNat, -ZMod.castHom_apply]

lemma redQ_yGen {t₁ t₂ : ℕ} (h₁ : 2 ≤ t₁) (h₁₂ : t₁ ≤ t₂) :
    redQ h₁ h₁₂ (yGen t₂ (h₁.trans h₁₂)) = yGen t₁ h₁ := by
  apply Subtype.ext; apply Subtype.ext; ext r s
  change ZMod.castHom (pow_dvd_pow 2 h₁₂) (ZMod (2 ^ t₁)) ((yGen t₂ _).1.1 r s) = (yGen t₁ h₁).1.1 r s
  fin_cases r <;> fin_cases s <;> simp [yGen, map_ofNat, -ZMod.castHom_apply]

lemma redQ_qGen {t₁ t₂ : ℕ} (h₁ : 2 ≤ t₁) (h₁₂ : t₁ ≤ t₂) (j : Fin 8) :
    redQ h₁ h₁₂ (qGen t₂ (h₁.trans h₁₂) j) = qGen t₁ h₁ j := by
  fin_cases j <;> simp [qGen, redQ_zGen, redQ_xGen, redQ_yGen]

/-! ### Exact powers and relations of the generators -/

lemma yGen_sq (t : ℕ) (ht : 2 ≤ t) :
    (yGen t ht).1 ^ 2 = slTransvection 2 0 (by decide) (-4 : ZMod (2 ^ t)) := by
  apply Subtype.ext; rw [sq]
  change (yGen t ht).1.1 * (yGen t ht).1.1 = (slTransvection 2 0 (by decide) (-4 : ZMod (2 ^ t))).1
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [yGen, slTransvection, Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_three]
  ring

lemma yGen_mul_xGen (t : ℕ) (ht : 2 ≤ t) :
    yGen t ht * xGen t ht = (xGen t ht)⁻¹ * yGen t ht := by
  apply Subtype.ext; apply Subtype.ext
  change (yGen t ht).1.1 * (xGen t ht).1.1 = (xGen t ht)⁻¹.1.1 * (yGen t ht).1.1
  have hxinv : (xGen t ht)⁻¹.1 = slTransvection 1 0 (by decide) (-2 : ZMod (2 ^ t)) :=
    slTransvection_inv 1 0 (by decide) 2
  rw [hxinv]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [yGen, xGen, slTransvection, Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.single_apply, Matrix.one_apply]

lemma zGen_pow_eq_one (t : ℕ) (ht : 2 ≤ t) (i : Fin 6) :
    zGen t ht i ^ (2 ^ (t - 2)) = 1 := by
  have h2t : ((2 ^ (t - 2) : ℕ) : ZMod (2 ^ t)) * 4 = 0 := by
    have hnat : 2 ^ (t - 2) * 4 = 2 ^ t := by
      rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add]; congr 1; omega
    simpa [ZMod.natCast_self] using congrArg (Nat.cast : ℕ → ZMod (2 ^ t)) hnat
  have h5pow : (fiveUnit t : ZMod (2 ^ t)) ^ (2 ^ (t - 2)) = 1 := by
    obtain ⟨u, _, heq⟩ := five_pow_two_pow (t - 2)
    rw [show t - 2 + 2 = t by omega] at heq
    simpa [fiveUnit_val, ZMod.natCast_self] using congrArg (Nat.cast : ℕ → ZMod (2 ^ t)) heq
  have h5invpow : fiveInv t ^ (2 ^ (t - 2)) = 1 := by
    have h1 : (fiveUnit t : ZMod (2 ^ t)) ^ (2 ^ (t - 2)) * fiveInv t ^ (2 ^ (t - 2)) = 1 := by
      rw [← mul_pow, fiveUnit_mul_fiveInv, one_pow]
    rwa [h5pow, one_mul] at h1
  fin_cases i
  · exact Subtype.ext (by rw [Subgroup.coe_pow]; change slTransvection 0 1 (by decide) 4 ^ _ = 1; rw [slTransvection_pow, h2t, slTransvection_zero])
  · exact Subtype.ext (by rw [Subgroup.coe_pow]; change slTransvection 0 2 (by decide) 4 ^ _ = 1; rw [slTransvection_pow, h2t, slTransvection_zero])
  · exact Subtype.ext (by rw [Subgroup.coe_pow]; change slTransvection 1 2 (by decide) 4 ^ _ = 1; rw [slTransvection_pow, h2t, slTransvection_zero])
  · exact Subtype.ext (by rw [Subgroup.coe_pow]; change slTransvection 2 1 (by decide) 4 ^ _ = 1; rw [slTransvection_pow, h2t, slTransvection_zero])
  · exact Subtype.ext <| Subtype.ext <| by
      rw [Subgroup.coe_pow]; change (diagFive t 0 1 (by decide) ^ (2 ^ (t - 2))).1 = 1
      rw [diagFive_pow, h5pow, h5invpow]; ext r s; fin_cases r <;> fin_cases s <;> simp
  · exact Subtype.ext <| Subtype.ext <| by
      rw [Subgroup.coe_pow]; change (diagFive t 1 2 (by decide) ^ (2 ^ (t - 2))).1 = 1
      rw [diagFive_pow, h5pow, h5invpow]; ext r s; fin_cases r <;> fin_cases s <;> simp

lemma xGen_pow_eq_one (t : ℕ) (ht : 2 ≤ t) : xGen t ht ^ (2 ^ (t - 1)) = 1 := by
  have h2t : ((2 ^ (t - 1) : ℕ) : ZMod (2 ^ t)) * 2 = 0 := by
    have hnat : 2 ^ (t - 1) * 2 = 2 ^ t := by rw [← pow_succ]; congr 1; omega
    simpa [ZMod.natCast_self] using congrArg (Nat.cast : ℕ → ZMod (2 ^ t)) hnat
  exact Subtype.ext (by rw [Subgroup.coe_pow]; change slTransvection 1 0 (by decide) 2 ^ _ = 1; rw [slTransvection_pow, h2t, slTransvection_zero])

lemma yGen_pow_eq_one (t : ℕ) (ht : 2 ≤ t) : yGen t ht ^ (2 ^ (t - 1)) = 1 := by
  have hexp : 2 ^ (t - 1) = 2 * 2 ^ (t - 2) := by rw [← pow_succ']; congr 1; omega
  have h2t : ((2 ^ (t - 2) : ℕ) : ZMod (2 ^ t)) * (-4 : ZMod (2 ^ t)) = 0 := by
    have hnat : 2 ^ (t - 2) * 4 = 2 ^ t := by
      rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add]; congr 1; omega
    have h0 : ((2 ^ (t - 2) : ℕ) : ZMod (2 ^ t)) * 4 = 0 := by
      simpa [ZMod.natCast_self] using congrArg (Nat.cast : ℕ → ZMod (2 ^ t)) hnat
    rw [mul_neg, h0, neg_zero]
  exact Subtype.ext <| by
    change (yGen t ht).1 ^ (2 ^ (t - 1)) = 1
    rw [hexp, pow_mul, yGen_sq t ht, slTransvection_pow, h2t, slTransvection_zero]

lemma qGen_pow_eq_one (t : ℕ) (ht : 2 ≤ t) (j : Fin 8) :
    qGen t ht j ^ qGenExp t j = 1 := by
  fin_cases j
  all_goals simp [qGen, qGenExp, zGen_pow_eq_one, xGen_pow_eq_one, yGen_pow_eq_one]

/-! ### Top-layer centrality, basis of `sl₃(𝔽₂)`, and bijective normal form -/

/-- The normal-form map `(c, a, b) ↦ z₁^{c₁} ⋯ z₆^{c₆} x^a y^b` into `Q t`. -/
noncomputable def normalForm (t : ℕ) (ht : 2 ≤ t)
    (p : (Fin 6 → Fin (2 ^ (t - 2))) × Fin (2 ^ (t - 1)) × Fin (2 ^ (t - 1))) : Q t ht :=
  zGen t ht 0 ^ (p.1 0).val *
  zGen t ht 1 ^ (p.1 1).val *
  zGen t ht 2 ^ (p.1 2).val *
  zGen t ht 3 ^ (p.1 3).val *
  zGen t ht 4 ^ (p.1 4).val *
  zGen t ht 5 ^ (p.1 5).val *
  xGen t ht ^ p.2.1.val *
  yGen t ht ^ p.2.2.val

private lemma zmod_two_pow_mul_self_eq_zero {t : ℕ} (ht : 2 ≤ t) :
    ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) * ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) = 0 := by
  have hcast : ((2 ^ t * 2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (by rw [← pow_add]; exact pow_dvd_pow 2 (by omega))
  simpa using hcast

private lemma zmod_two_mul_pow_t_eq_zero (t : ℕ) :
    (2 : ZMod (2 ^ (t + 1))) * ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) = 0 := by
  simpa [ZMod.natCast_self] using congrArg (Nat.cast : ℕ → ZMod (2 ^ (t + 1))) (pow_succ' 2 t).symm

/-- Every `h ∈ ker(redQ t (t+1))` has the form `1 + 2^t • B` for a binary matrix `B`. -/
private lemma exists_mat_of_redQ_eq_one {t : ℕ} (ht : 2 ≤ t)
    (h : Q (t + 1) (Nat.le_succ_of_le ht)) (hh : redQ ht (Nat.le_succ t) h = 1) :
    ∃ B : Matrix (Fin 3) (Fin 3) (Fin 2),
      h.1.1 = 1 + ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) •
        B.map (fun b => (b.val : ZMod (2 ^ (t + 1)))) := by
  have hker : ∀ i j : Fin 3, ∃ b : Fin 2,
      h.1.1 i j = (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ (t + 1)))) i j +
        ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) * (b.val : ZMod (2 ^ (t + 1))) := by
    intro i j
    have hred : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ t)) (ZMod (2 ^ t)) (h.1.1 i j) =
        (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ t))) i j := by
      simpa [redQ, redSL3, Matrix.SpecialLinearGroup.map_apply_coe] using
        congrArg (fun X : Q t ht => X.1.1 i j) hh
    set d := h.1.1 i j - (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ (t + 1)))) i j
    have hsub0 : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ t)) (ZMod (2 ^ t)) d = 0 := by
      rw [map_sub, hred]
      by_cases hij : i = j
      · subst hij; simp only [Matrix.one_apply_eq, map_one, sub_self]
      · simp [Matrix.one_apply_ne hij]
    have hdvd : 2 ^ t ∣ d.val := by
      rw [← ZMod.natCast_eq_zero_iff]
      simpa [ZMod.castHom_apply, ZMod.cast_natCast (pow_dvd_pow 2 (Nat.le_succ t))] using hsub0
    obtain ⟨q, hq⟩ := hdvd
    have hqlt : q < 2 := (Nat.mul_lt_mul_left (pow_pos (by decide : 0 < 2) t)).mp <| by
      have := d.val_lt; rwa [hq, pow_succ] at this
    refine ⟨⟨q, hqlt⟩, ?_⟩
    have hd_eq : d = ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) * (q : ZMod (2 ^ (t + 1))) := by
      simpa [ZMod.natCast_zmod_val] using congrArg (Nat.cast : ℕ → ZMod (2 ^ (t + 1))) hq
    linear_combination hd_eq
  let B : Matrix (Fin 3) (Fin 3) (Fin 2) := fun i j => Classical.choose (hker i j)
  refine ⟨B, Matrix.ext fun i j => ?_⟩
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
  exact Classical.choose_spec (hker i j)

/-- Every element of `Q (t + 1)` in `ker(redQ (t + 1) → Q t)` is central in `Q (t + 1)`. -/
private lemma mem_ker_redQ_commute {t : ℕ} (ht : 2 ≤ t)
    (g h : Q (t + 1) (Nat.le_succ_of_le ht)) (hh : redQ ht (Nat.le_succ t) h = 1) :
    g * h = h * g := by
  obtain ⟨B, hB⟩ := exists_mat_of_redQ_eq_one ht h hh
  have hg2 : ∀ i j : Fin 3, ∃ a : ZMod (2 ^ (t + 1)),
      g.1.1 i j = (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ (t + 1)))) i j + 2 * a := by
    intro i j
    have ht1 : 2 ≤ t + 1 := Nat.le_succ_of_le ht
    set d := g.1.1 i j - (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ (t + 1)))) i j
    have hmod2 : ZMod.castHom (pow_dvd_pow 2 (by omega : 1 ≤ t + 1)) (ZMod (2 ^ 1)) d = 0 := by
      have hcomp : ZMod.castHom (pow_dvd_pow 2 (by omega : 1 ≤ t + 1)) (ZMod (2 ^ 1)) =
          (ZMod.castHom (pow_dvd_pow 2 (by decide : 1 ≤ 2)) (ZMod (2 ^ 1))).comp
            (ZMod.castHom (pow_dvd_pow 2 ht1) (ZMod (2 ^ 2))) := (ZMod.castHom_comp _ _).symm
      rw [hcomp, RingHom.comp_apply, map_sub]
      have h1 : ZMod.castHom (pow_dvd_pow 2 ht1) (ZMod (2 ^ 2))
          ((1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ (t + 1)))) i j) =
          (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ 2))) i j := by
        by_cases hij : i = j
        · subst hij; simp only [Matrix.one_apply_eq, map_one]
        · simp [Matrix.one_apply_ne hij]
      rw [h1, show ZMod.castHom (pow_dvd_pow 2 ht1) (ZMod (2 ^ 2)) (g.1.1 i j) =
        (redSL3 ht1 g.1).1 i j from rfl]
      rcases g.2 with h0 | h1 | h2 | h3
      · rw [h0]; fin_cases i <;> fin_cases j <;> decide
      · rw [h1]; fin_cases i <;> fin_cases j <;> decide
      · rw [h2]; fin_cases i <;> fin_cases j <;> decide
      · rw [h3]; fin_cases i <;> fin_cases j <;> decide
    have hdvd : 2 ∣ d.val := by
      have h0 : 2 ^ 1 ∣ d.val := (ZMod.natCast_eq_zero_iff d.val (2 ^ 1)).mp (by
        simpa [ZMod.castHom_apply, ZMod.cast_natCast (pow_dvd_pow 2 (by omega : 1 ≤ t + 1))] using hmod2)
      simpa using h0
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨(q : ZMod (2 ^ (t + 1))), ?_⟩
    have hd_eq : d = 2 * (q : ZMod (2 ^ (t + 1))) := by
      simpa [ZMod.natCast_zmod_val] using congrArg (Nat.cast : ℕ → ZMod (2 ^ (t + 1))) hq
    linear_combination hd_eq
  let A : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ (t + 1))) := fun i j => Classical.choose (hg2 i j)
  have hA : g.1.1 = 1 + (2 : ZMod (2 ^ (t + 1))) • A := Matrix.ext fun i j => by
    simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using Classical.choose_spec (hg2 i j)
  apply Subtype.ext; apply Subtype.ext
  change g.1.1 * h.1.1 = h.1.1 * g.1.1
  rw [hA, hB]
  have h2t0 := zmod_two_mul_pow_t_eq_zero t
  have h2t0' : ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) * (2 : ZMod (2 ^ (t + 1))) = 0 := by rw [mul_comm, h2t0]
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm, h2t0, h2t0', zero_smul, add_zero]
  abel

/-- Basis of `sl₃(𝔽₂)` produced by the `2`-power orders of the eight generators. -/
private def basisMat : Fin 8 → Matrix (Fin 3) (Fin 3) (ZMod 2)
  | 0 => !![0, 1, 0; 0, 0, 0; 0, 0, 0]
  | 1 => !![0, 0, 1; 0, 0, 0; 0, 0, 0]
  | 2 => !![0, 0, 0; 0, 0, 1; 0, 0, 0]
  | 3 => !![0, 0, 0; 0, 0, 0; 0, 1, 0]
  | 4 => !![1, 0, 0; 0, 1, 0; 0, 0, 0]
  | 5 => !![0, 0, 0; 0, 1, 0; 0, 0, 1]
  | 6 => !![0, 0, 0; 1, 0, 0; 0, 0, 0]
  | 7 => !![0, 0, 0; 0, 0, 0; 1, 0, 0]

private noncomputable def topGen (t : ℕ) (ht : 2 ≤ t) (j : Fin 8) :
    Q (t + 1) (Nat.le_succ_of_le ht) :=
  qGen (t + 1) (Nat.le_succ_of_le ht) j ^ qGenExp t j

private lemma topGen_ker {t : ℕ} (ht : 2 ≤ t) (j : Fin 8) :
    redQ ht (Nat.le_succ t) (topGen t ht j) = 1 := by
  rw [topGen, map_pow, redQ_qGen, qGen_pow_eq_one]

private lemma topGen_comm {t : ℕ} (ht : 2 ≤ t) (j : Fin 8)
    (g : Q (t + 1) (Nat.le_succ_of_le ht)) : g * topGen t ht j = topGen t ht j * g :=
  mem_ker_redQ_commute ht g (topGen t ht j) (topGen_ker ht j)

private lemma topGen_mat {t : ℕ} (ht : 2 ≤ t) (j : Fin 8) :
    (topGen t ht j).1.1 =
      1 + ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) •
        (basisMat j).map (fun c => (c.val : ZMod (2 ^ (t + 1)))) := by
  have h4pow : ((2 ^ (t - 2) : ℕ) : ZMod (2 ^ (t + 1))) * 4 = ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) := by
    have hnat : 2 ^ (t - 2) * 4 = 2 ^ t := by
      rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add]; congr 1; omega
    simpa using congrArg (Nat.cast : ℕ → ZMod (2 ^ (t + 1))) hnat
  have h2pow : ((2 ^ (t - 1) : ℕ) : ZMod (2 ^ (t + 1))) * 2 = ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) := by
    have hnat : 2 ^ (t - 1) * 2 = 2 ^ t := by rw [← pow_succ]; congr 1; omega
    simpa using congrArg (Nat.cast : ℕ → ZMod (2 ^ (t + 1))) hnat
  have hneg2t : -((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) = ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) := by
    linear_combination -(zmod_two_mul_pow_t_eq_zero t)
  have h5_top : (fiveUnit (t + 1) : ZMod (2 ^ (t + 1))) ^ (2 ^ (t - 2)) =
      1 + ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) := by
    obtain ⟨u, hu, heq⟩ := five_pow_two_pow (t - 2)
    rw [show t - 2 + 2 = t by omega] at heq
    have hcast : (5 : ZMod (2 ^ (t + 1))) ^ (2 ^ (t - 2)) =
        1 + ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) * (u : ZMod (2 ^ (t + 1))) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, Nat.cast_mul] using
        congrArg (Nat.cast : ℕ → ZMod (2 ^ (t + 1))) heq
    have hu_eq : ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) * (u : ZMod (2 ^ (t + 1))) =
        ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) := by
      have hucast : (u : ZMod (2 ^ (t + 1))) = 2 * ((u / 2 : ℕ) : ZMod (2 ^ (t + 1))) + 1 := by
        conv_lhs => rw [show u = 2 * (u / 2) + 1 by omega]
        push_cast; ring
      rw [hucast]
      linear_combination ((u / 2 : ℕ) : ZMod (2 ^ (t + 1))) * zmod_two_mul_pow_t_eq_zero t
    rw [fiveUnit_val, hcast, hu_eq]
  have h5inv_top : fiveInv (t + 1) ^ (2 ^ (t - 2)) = 1 + ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) := by
    have hprod : (1 + ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1)))) ^ 2 = 1 := by
      linear_combination zmod_two_pow_mul_self_eq_zero ht + zmod_two_mul_pow_t_eq_zero t
    have h1 : (fiveUnit (t + 1) : ZMod (2 ^ (t + 1))) ^ (2 ^ (t - 2)) *
        fiveInv (t + 1) ^ (2 ^ (t - 2)) = 1 := by rw [← mul_pow, fiveUnit_mul_fiveInv, one_pow]
    rw [h5_top] at h1
    linear_combination (1 + ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1)))) * h1 -
      fiveInv (t + 1) ^ (2 ^ (t - 2)) * hprod
  have hcast1 : (ZMod.cast (1 : ZMod 2) : ZMod (2 ^ (t + 1))) = 1 := by
    rw [ZMod.cast_eq_val, ZMod.val_one, Nat.cast_one]
  fin_cases j
  · change (slTransvection 0 1 (by decide) (4 : ZMod (2 ^ (t + 1))) ^ (2 ^ (t - 2))).1 = _
    rw [slTransvection_pow, h4pow]; ext r s; fin_cases r <;> fin_cases s <;>
      simp [basisMat, slTransvection, Matrix.transvection, hcast1]
  · change (slTransvection 0 2 (by decide) (4 : ZMod (2 ^ (t + 1))) ^ (2 ^ (t - 2))).1 = _
    rw [slTransvection_pow, h4pow]; ext r s; fin_cases r <;> fin_cases s <;>
      simp [basisMat, slTransvection, Matrix.transvection, hcast1]
  · change (slTransvection 1 2 (by decide) (4 : ZMod (2 ^ (t + 1))) ^ (2 ^ (t - 2))).1 = _
    rw [slTransvection_pow, h4pow]; ext r s; fin_cases r <;> fin_cases s <;>
      simp [basisMat, slTransvection, Matrix.transvection, hcast1]
  · change (slTransvection 2 1 (by decide) (4 : ZMod (2 ^ (t + 1))) ^ (2 ^ (t - 2))).1 = _
    rw [slTransvection_pow, h4pow]; ext r s; fin_cases r <;> fin_cases s <;>
      simp [basisMat, slTransvection, Matrix.transvection, hcast1]
  · have h4 : (topGen t ht 4).1 = diagFive (t + 1) 0 1 (by decide) ^ (2 ^ (t - 2)) := by
      rw [topGen, Subgroup.coe_pow]; rfl
    rw [show (topGen t ht ((fun i => i) ⟨4, by decide⟩)).1 = diagFive (t + 1) 0 1 (by decide) ^ (2 ^ (t - 2)) from h4,
      diagFive_pow, h5_top, h5inv_top]
    ext r s; fin_cases r <;> fin_cases s <;> simp [basisMat, hcast1]
  · have h5 : (topGen t ht 5).1 = diagFive (t + 1) 1 2 (by decide) ^ (2 ^ (t - 2)) := by
      rw [topGen, Subgroup.coe_pow]; rfl
    rw [show (topGen t ht ((fun i => i) ⟨5, by decide⟩)).1 = diagFive (t + 1) 1 2 (by decide) ^ (2 ^ (t - 2)) from h5,
      diagFive_pow, h5_top, h5inv_top]
    ext r s; fin_cases r <;> fin_cases s <;> simp [basisMat, hcast1]
  · change (slTransvection 1 0 (by decide) (2 : ZMod (2 ^ (t + 1))) ^ (2 ^ (t - 1))).1 = _
    rw [slTransvection_pow, h2pow]; ext r s; fin_cases r <;> fin_cases s <;>
      simp [basisMat, slTransvection, Matrix.transvection, hcast1]
  · have hexp : 2 ^ (t - 1) = 2 * 2 ^ (t - 2) := by rw [← pow_succ']; congr 1; omega
    change ((yGen (t + 1) (Nat.le_succ_of_le ht)).1 ^ (2 ^ (t - 1))).1 = _
    rw [hexp, pow_mul, yGen_sq, slTransvection_pow, mul_neg, h4pow, hneg2t]
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [basisMat, slTransvection, Matrix.transvection, hcast1]

private lemma basisMat_sum_apply {R : Type*} [CommRing R] (e : Fin 8 → Fin 2) (r s : Fin 3) :
    (∑ j : Fin 8, ((e j).val : R) • (basisMat j).map (fun c => (c.val : R))) r s =
      match r, s with
      | 0, 1 => ((e 0).val : R) | 0, 2 => ((e 1).val : R) | 1, 2 => ((e 2).val : R)
      | 2, 1 => ((e 3).val : R) | 0, 0 => ((e 4).val : R) | 2, 2 => ((e 5).val : R)
      | 1, 0 => ((e 6).val : R) | 2, 0 => ((e 7).val : R)
      | 1, 1 => ((e 4).val : R) + ((e 5).val : R) := by
  have hcast1 : (ZMod.cast (1 : ZMod 2) : R) = 1 := by
    rw [ZMod.cast_eq_val, ZMod.val_one, Nat.cast_one]
  simp only [Fin.sum_univ_eight, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, basisMat]
  fin_cases r <;> fin_cases s <;> simp [hcast1]

private noncomputable def epsProd (t : ℕ) (ht : 2 ≤ t) (e : Fin 8 → Fin 2) :
    Q (t + 1) (Nat.le_succ_of_le ht) :=
  ((List.finRange 8).map fun j => topGen t ht j ^ (e j).val).prod

private lemma epsProd_mat {t : ℕ} (ht : 2 ≤ t) (e : Fin 8 → Fin 2) :
    (epsProd t ht e).1.1 =
      1 + ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) •
        (∑ j : Fin 8, ((e j).val : ZMod (2 ^ (t + 1))) •
          (basisMat j).map (fun c => (c.val : ZMod (2 ^ (t + 1))))) := by
  have htop_pow : ∀ (j : Fin 8) (b : Fin 2), (topGen t ht j ^ b.val).1.1 =
      1 + ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) •
        ((b.val : ZMod (2 ^ (t + 1))) •
          (basisMat j).map (fun c => (c.val : ZMod (2 ^ (t + 1))))) := fun j b => by
    fin_cases b <;> simp [topGen_mat ht j]
  have hlin_mul : ∀ A B : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ (t + 1))),
      (1 + ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) • A) *
      (1 + ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) • B) =
      1 + ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) • (A + B) := fun A B => by
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm,
      zmod_two_pow_mul_self_eq_zero ht, zero_smul, add_zero, smul_add, add_assoc]
  have hlist : ∀ l : List (Fin 8),
      ((l.map fun j => topGen t ht j ^ (e j).val).prod).1.1 =
        1 + ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) •
          (l.map fun j => ((e j).val : ZMod (2 ^ (t + 1))) •
            (basisMat j).map (fun c => (c.val : ZMod (2 ^ (t + 1))))).sum := by
    intro l
    induction l with
    | nil => simp
    | cons j tl ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      change (topGen t ht j ^ (e j).val).1.1 * ((tl.map fun j => topGen t ht j ^ (e j).val).prod).1.1 = _
      rw [htop_pow, ih, hlin_mul]
  rw [epsProd, hlist, ← Fin.sum_univ_def]

private lemma epsProd_inj {t : ℕ} (ht : 2 ≤ t) : Function.Injective (epsProd t ht) := by
  intro e₁ e₂ heq
  have hmat := congrArg (fun g : Q (t + 1) (Nat.le_succ_of_le ht) => g.1.1) heq
  rw [epsProd_mat ht, epsProd_mat ht] at hmat
  have hne : ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (pow_pos (by decide) t) h
    have : 2 ^ t < 2 ^ (t + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self t)
    omega
  have hmod2 : ∀ (r s : Fin 3) (x y : Fin 2),
      (∑ j : Fin 8, ((e₁ j).val : ZMod (2 ^ (t + 1))) •
          (basisMat j).map (fun c => (c.val : ZMod (2 ^ (t + 1))))) r s = (x.val : ZMod (2 ^ (t + 1))) →
      (∑ j : Fin 8, ((e₂ j).val : ZMod (2 ^ (t + 1))) •
          (basisMat j).map (fun c => (c.val : ZMod (2 ^ (t + 1))))) r s = (y.val : ZMod (2 ^ (t + 1))) →
      x = y := by
    intro r s x y hx hy
    have hij := congrFun (congrFun hmat r) s
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hx, hy] at hij
    have hdiff : ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) *
        ((x.val : ZMod (2 ^ (t + 1))) - (y.val : ZMod (2 ^ (t + 1)))) = 0 := by linear_combination hij
    fin_cases x <;> fin_cases y
    · rfl
    · simp only [Nat.cast_zero, Nat.cast_one, zero_sub, mul_neg, mul_one, neg_eq_zero] at hdiff
      exact absurd hdiff hne
    · simp only [Nat.cast_one, Nat.cast_zero, sub_zero, mul_one] at hdiff
      exact absurd hdiff hne
    · rfl
  funext j
  fin_cases j
  · exact hmod2 0 1 _ _ (basisMat_sum_apply e₁ 0 1) (basisMat_sum_apply e₂ 0 1)
  · exact hmod2 0 2 _ _ (basisMat_sum_apply e₁ 0 2) (basisMat_sum_apply e₂ 0 2)
  · exact hmod2 1 2 _ _ (basisMat_sum_apply e₁ 1 2) (basisMat_sum_apply e₂ 1 2)
  · exact hmod2 2 1 _ _ (basisMat_sum_apply e₁ 2 1) (basisMat_sum_apply e₂ 2 1)
  · exact hmod2 0 0 _ _ (basisMat_sum_apply e₁ 0 0) (basisMat_sum_apply e₂ 0 0)
  · exact hmod2 2 2 _ _ (basisMat_sum_apply e₁ 2 2) (basisMat_sum_apply e₂ 2 2)
  · exact hmod2 1 0 _ _ (basisMat_sum_apply e₁ 1 0) (basisMat_sum_apply e₂ 1 0)
  · exact hmod2 2 0 _ _ (basisMat_sum_apply e₁ 2 0) (basisMat_sum_apply e₂ 2 0)

/-- Determinant linearization: if `P^2 = 0` in a commutative ring `R`, then
`det (1 + P • A) - 1 = P * (A 0 0 + A 1 1 + A 2 2)`. -/
private lemma det_one_add_smul_sq_zero {R : Type*} [CommRing R] {P : R} (hP : P * P = 0)
    (A : Matrix (Fin 3) (Fin 3) R) :
    (1 + P • A).det - 1 = P * (A 0 0 + A 1 1 + A 2 2) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    Fin.reduceEq, ↓reduceIte]
  linear_combination
    (A 0 0 * A 1 1 + A 0 0 * A 2 2 + A 1 1 * A 2 2 - A 1 2 * A 2 1 - A 0 1 * A 1 0 - A 0 2 * A 2 0 +
      P * (A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1 - A 0 1 * A 1 0 * A 2 2 +
        A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0)) * hP

private lemma epsProd_surj {t : ℕ} (ht : 2 ≤ t)
    (h : Q (t + 1) (Nat.le_succ_of_le ht)) (hh : redQ ht (Nat.le_succ t) h = 1) :
    ∃ e : Fin 8 → Fin 2, epsProd t ht e = h := by
  obtain ⟨B, hB⟩ := exists_mat_of_redQ_eq_one ht h hh
  have htr_zmod : ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) *
      (((B 0 0).val : ZMod (2 ^ (t + 1))) + ((B 1 1).val : ZMod (2 ^ (t + 1))) +
       ((B 2 2).val : ZMod (2 ^ (t + 1)))) = 0 := by
    have hdet := det_one_add_smul_sq_zero (zmod_two_pow_mul_self_eq_zero ht)
      (B.map fun b => (b.val : ZMod (2 ^ (t + 1))))
    rw [← hB, h.1.2, sub_self] at hdet
    simpa using hdet.symm
  have h2div : 2 ∣ (B 0 0).val + (B 1 1).val + (B 2 2).val := by
    have hdiv : 2 ^ (t + 1) ∣ 2 ^ t * ((B 0 0).val + (B 1 1).val + (B 2 2).val) :=
      (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using htr_zmod)
    rw [pow_succ] at hdiv
    exact (Nat.mul_dvd_mul_iff_left (pow_pos (by decide) t)).mp hdiv
  let e : Fin 8 → Fin 2
    | 0 => B 0 1 | 1 => B 0 2 | 2 => B 1 2 | 3 => B 2 1
    | 4 => B 0 0 | 5 => B 2 2 | 6 => B 1 0 | 7 => B 2 0
  refine ⟨e, Subtype.ext <| Subtype.ext <| ?_⟩
  rw [epsProd_mat ht, hB]
  ext r s
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, basisMat_sum_apply]
  congr 1
  fin_cases r <;> fin_cases s <;> try rfl
  obtain ⟨k, hk⟩ := h2div
  have hcast : ((B 0 0).val : ZMod (2 ^ (t + 1))) + ((B 1 1).val : ZMod (2 ^ (t + 1))) +
      ((B 2 2).val : ZMod (2 ^ (t + 1))) = 2 * (k : ZMod (2 ^ (t + 1))) := by
    simpa [add_assoc] using congrArg (Nat.cast : ℕ → ZMod (2 ^ (t + 1))) hk
  have hneg := zmod_two_mul_pow_t_eq_zero t
  dsimp only [e]
  simp only [Fin.mk_one]
  linear_combination ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) * hcast +
    (k : ZMod (2 ^ (t + 1))) * hneg - ((B 1 1).val : ZMod (2 ^ (t + 1))) * hneg

private lemma list_prod_mul_of_commute {M : Type*} [Monoid M]
    (l : List (M × M)) (hc : ∀ p ∈ l, ∀ x : M, x * p.2 = p.2 * x) :
    (l.map fun p => p.1 * p.2).prod = (l.map Prod.fst).prod * (l.map Prod.snd).prod := by
  induction l with
  | nil => simp
  | cons p tl ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [ih fun q hq => hc q (List.mem_cons_of_mem _ hq), mul_assoc, ← mul_assoc p.2,
      ← hc p List.mem_cons_self _, mul_assoc, mul_assoc]

private lemma div_pow_lt_two {m k n : ℕ} (hm : m < 2 ^ n) (hkn : k + 1 = n) :
    m / 2 ^ k < 2 :=
  (Nat.div_lt_iff_lt_mul (pow_pos (by decide) k)).mpr (by rw [mul_comm, ← pow_succ, hkn]; exact hm)

/-- The normal-form map `normalForm t ht` is bijective for every `t ≥ 2`. -/
theorem normalForm_bijective (t : ℕ) (ht : 2 ≤ t) :
    Function.Bijective (normalForm t ht) := by
  induction t, ht using Nat.le_induction with
  | base =>
    have hval : ∀ p, (normalForm 2 le_rfl p).1.1 =
        match p.2.1.val, p.2.2.val with
        | 0, 0 => v0Mat | 1, 0 => v1Mat | 0, 1 => v2Mat | _, _ => v3Mat := by
      rintro ⟨c, a, b⟩
      have hc : ∀ i : Fin 6, (c i).val = 0 := fun i => Nat.lt_one_iff.mp (c i).isLt
      simp only [normalForm, hc, pow_zero, one_mul]
      fin_cases a <;> fin_cases b
      · simp [v0Mat_eq_one]
      · ext i j; fin_cases i <;> fin_cases j <;> simp [yGen, v2Mat] <;> decide
      · ext i j; fin_cases i <;> fin_cases j <;> simp [xGen, slTransvection, Matrix.transvection, v1Mat]
      · dsimp only; rw [pow_one, pow_one]
        change (xGen 2 le_rfl).1.1 * (yGen 2 le_rfl).1.1 = v3Mat
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [xGen, yGen, slTransvection, Matrix.transvection, Matrix.mul_apply,
            Fin.sum_univ_three, Matrix.single_apply, Matrix.one_apply, v3Mat] <;> decide
    constructor
    · rintro ⟨c₁, a₁, b₁⟩ ⟨c₂, a₂, b₂⟩ heq
      have hm := congrArg (fun g : Q 2 le_rfl => g.1.1) heq
      rw [hval, hval] at hm
      have hc : c₁ = c₂ := funext fun i => Fin.ext (by have := (c₁ i).isLt; have := (c₂ i).isLt; omega)
      fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂
      all_goals first | exact Prod.ext hc rfl | (exfalso; dsimp only at hm; revert hm; decide)
    · rintro ⟨w, h0 | h1 | h2 | h3⟩
      · exact ⟨⟨fun _ => ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩⟩,
          Subtype.ext <| Subtype.ext <| by rw [hval]; simpa [redSL3] using h0.symm⟩
      · exact ⟨⟨fun _ => ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩⟩,
          Subtype.ext <| Subtype.ext <| by rw [hval]; simpa [redSL3] using h1.symm⟩
      · exact ⟨⟨fun _ => ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩⟩,
          Subtype.ext <| Subtype.ext <| by rw [hval]; simpa [redSL3] using h2.symm⟩
      · exact ⟨⟨fun _ => ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩⟩,
          Subtype.ext <| Subtype.ext <| by rw [hval]; simpa [redSL3] using h3.symm⟩
  | succ t ht ih =>
    have ht1 : 2 ≤ t + 1 := Nat.le_succ_of_le ht
    let coord {t' : ℕ} (p : (Fin 6 → Fin (2 ^ (t' - 2))) × Fin (2 ^ (t' - 1)) × Fin (2 ^ (t' - 1))) :
        Fin 8 → ℕ
      | 0 => (p.1 0).val | 1 => (p.1 1).val | 2 => (p.1 2).val
      | 3 => (p.1 3).val | 4 => (p.1 4).val | 5 => (p.1 5).val
      | 6 => p.2.1.val | 7 => p.2.2.val
    have hnf_list : ∀ {t' : ℕ} (ht' : 2 ≤ t') (p),
        normalForm t' ht' p = ((List.finRange 8).map fun j => qGen t' ht' j ^ coord p j).prod := by
      intro t' ht' p
      simp [normalForm, List.finRange_succ, qGen, coord, mul_assoc]
    have hdiv_lt : ∀ (p : (Fin 6 → Fin (2 ^ (t + 1 - 2))) × Fin (2 ^ (t + 1 - 1)) × Fin (2 ^ (t + 1 - 1)))
        (j : Fin 8), coord p j / qGenExp t j < 2 := fun p j => by
      fin_cases j <;>
        exact div_pow_lt_two
          (by dsimp [coord]; first | exact (p.1 _).isLt | exact p.2.1.isLt | exact p.2.2.isLt)
          (by omega)
    have hsplit_nf : ∀ (p : (Fin 6 → Fin (2 ^ (t + 1 - 2))) × Fin (2 ^ (t + 1 - 1)) × Fin (2 ^ (t + 1 - 1))),
        let e : Fin 8 → Fin 2 := fun j => ⟨coord p j / qGenExp t j, hdiv_lt p j⟩
        normalForm (t + 1) ht1 p =
          ((List.finRange 8).map fun j => qGen (t + 1) ht1 j ^ (coord p j % qGenExp t j)).prod *
            epsProd t ht e := by
      intro p e
      rw [hnf_list ht1 p, epsProd]
      have hfactor : (List.finRange 8).map (fun j => qGen (t + 1) ht1 j ^ coord p j) =
          ((List.finRange 8).map fun j =>
            (qGen (t + 1) ht1 j ^ (coord p j % qGenExp t j), topGen t ht j ^ (e j).val)).map
              fun q => q.1 * q.2 := by
        rw [List.map_map]
        refine List.map_congr_left fun j _ => ?_
        dsimp only [Function.comp_apply, topGen, e]
        conv_lhs => rw [← Nat.mod_add_div (coord p j) (qGenExp t j), pow_add, pow_mul]
      rw [hfactor, list_prod_mul_of_commute]
      · simp [List.map_map, Function.comp_def]
      · intro q hq x
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
        exact Commute.pow_right (topGen_comm ht j x) _
    constructor
    · intro p₁ p₂ heq
      have hlow : ∀ p,
          redQ ht (Nat.le_succ t) (normalForm (t + 1) ht1 p) =
            normalForm t ht
              (fun i => ⟨(p.1 i).val % 2 ^ (t - 2), Nat.mod_lt _ (pow_pos (by decide) _)⟩,
               ⟨p.2.1.val % 2 ^ (t - 1), Nat.mod_lt _ (pow_pos (by decide) _)⟩,
               ⟨p.2.2.val % 2 ^ (t - 1), Nat.mod_lt _ (pow_pos (by decide) _)⟩) := by
        intro p
        rw [hsplit_nf p, map_mul,
          show redQ ht (Nat.le_succ t) (epsProd t ht _) = 1 by
            simp [epsProd, map_list_prod, List.map_map, Function.comp_def, topGen_ker],
          mul_one, hnf_list ht, map_list_prod, List.map_map]
        congr 1; refine List.map_congr_left fun j _ => ?_
        fin_cases j <;> simp [coord, qGenExp, redQ_qGen]
      have hbase_eq := ih.1 (by simpa only [hlow] using congrArg (redQ ht (Nat.le_succ t)) heq)
      have hmod : ∀ j : Fin 8, coord p₁ j % qGenExp t j = coord p₂ j % qGenExp t j := fun j => by
        fin_cases j
        · exact congrArg Fin.val (congrFun (congrArg Prod.fst hbase_eq) 0)
        · exact congrArg Fin.val (congrFun (congrArg Prod.fst hbase_eq) 1)
        · exact congrArg Fin.val (congrFun (congrArg Prod.fst hbase_eq) 2)
        · exact congrArg Fin.val (congrFun (congrArg Prod.fst hbase_eq) 3)
        · exact congrArg Fin.val (congrFun (congrArg Prod.fst hbase_eq) 4)
        · exact congrArg Fin.val (congrFun (congrArg Prod.fst hbase_eq) 5)
        · exact congrArg Fin.val (congrArg (fun p => p.2.1) hbase_eq)
        · exact congrArg Fin.val (congrArg (fun p => p.2.2) hbase_eq)
      rw [hsplit_nf p₁, hsplit_nf p₂] at heq
      have hbase_same : ((List.finRange 8).map fun j => qGen (t + 1) ht1 j ^ (coord p₁ j % qGenExp t j)).prod =
          ((List.finRange 8).map fun j => qGen (t + 1) ht1 j ^ (coord p₂ j % qGenExp t j)).prod := by
        congr 1; exact List.map_congr_left fun j _ => by rw [hmod j]
      rw [hbase_same] at heq
      have he_eq := epsProd_inj ht (mul_left_cancel heq)
      have hcoord : ∀ j : Fin 8, coord p₁ j = coord p₂ j := fun j => by
        have hdiv : coord p₁ j / qGenExp t j = coord p₂ j / qGenExp t j :=
          congrArg Fin.val (congrFun he_eq j)
        rw [← Nat.mod_add_div (coord p₁ j) (qGenExp t j),
          ← Nat.mod_add_div (coord p₂ j) (qGenExp t j), hmod j, hdiv]
      refine Prod.ext (funext fun i => Fin.ext ?_) (Prod.ext (Fin.ext (hcoord 6)) (Fin.ext (hcoord 7)))
      fin_cases i
      · exact hcoord 0
      · exact hcoord 1
      · exact hcoord 2
      · exact hcoord 3
      · exact hcoord 4
      · exact hcoord 5
    · intro g
      obtain ⟨p0, hbase⟩ := ih.2 (redQ ht (Nat.le_succ t) g)
      let base : Q (t + 1) ht1 := ((List.finRange 8).map fun j => qGen (t + 1) ht1 j ^ coord p0 j).prod
      have hred_base : redQ ht (Nat.le_succ t) base = redQ ht (Nat.le_succ t) g := by
        rw [← hbase, hnf_list ht p0]
        simp [base, map_list_prod, List.map_map, Function.comp_def, redQ_qGen]
      obtain ⟨e, he⟩ := epsProd_surj ht (base⁻¹ * g) (by rw [map_mul, map_inv, hred_base, inv_mul_cancel])
      have hadd_lt : ∀ {m k n : ℕ} (bit : Fin 2), k + 1 = n → m < 2 ^ k → m + 2 ^ k * bit.val < 2 ^ n := by
        intro m k n bit hkn hm; rw [← hkn, pow_succ]; fin_cases bit <;> simp <;> omega
      let p : (Fin 6 → Fin (2 ^ (t + 1 - 2))) × Fin (2 ^ (t + 1 - 1)) × Fin (2 ^ (t + 1 - 1)) :=
        (fun i => ⟨(p0.1 i).val + 2 ^ (t - 2) * (e i.castSucc.castSucc).val,
            hadd_lt (e i.castSucc.castSucc) (by omega) (p0.1 i).isLt⟩,
         ⟨p0.2.1.val + 2 ^ (t - 1) * (e 6).val, hadd_lt (e 6) (by omega) p0.2.1.isLt⟩,
         ⟨p0.2.2.val + 2 ^ (t - 1) * (e 7).val, hadd_lt (e 7) (by omega) p0.2.2.isLt⟩)
      have hcoord_p : ∀ j : Fin 8, coord p j = coord p0 j + qGenExp t j * (e j).val := fun j => by
        fin_cases j <;> rfl
      have hcoord_lt : ∀ j : Fin 8, coord p0 j < qGenExp t j := fun j => by
        fin_cases j
        all_goals dsimp [coord, qGenExp]; first | exact (p0.1 _).isLt | exact p0.2.1.isLt | exact p0.2.2.isLt
      have hmod_p : ∀ j : Fin 8, coord p j % qGenExp t j = coord p0 j := fun j => by
        rw [hcoord_p j, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hcoord_lt j)]
      have hdiv_p : ∀ j : Fin 8, coord p j / qGenExp t j = (e j).val := fun j => by
        have hpos : 0 < qGenExp t j := by fin_cases j <;> exact pow_pos (by decide) _
        rw [hcoord_p j, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (hcoord_lt j), zero_add]
      refine ⟨p, ?_⟩
      rw [hsplit_nf p]
      have h1 : ((List.finRange 8).map fun j => qGen (t + 1) ht1 j ^ (coord p j % qGenExp t j)).prod = base := by
        congr 1; exact List.map_congr_left fun j _ => by rw [hmod_p j]
      have h2 : (fun j : Fin 8 => (⟨coord p j / qGenExp t j, hdiv_lt p j⟩ : Fin 2)) = e :=
        funext fun j => Fin.ext (hdiv_p j)
      rw [h1, h2, he, mul_inv_cancel_left]

/-- `Q t ht` is a finite `2`-group. -/
theorem isPGroup_Q (t : ℕ) (ht : 2 ≤ t) : IsPGroup 2 (Q t ht) := by
  have hcard : Nat.card (Q t ht) = 2 ^ (6 * (t - 2) + (t - 1) + (t - 1)) := by
    rw [← Nat.card_congr (Equiv.ofBijective (normalForm t ht) (normalForm_bijective t ht))]
    simp [pow_add, pow_mul, mul_comm]; ring
  exact IsPGroup.of_card hcard

/-- Congruence-kernel divisibility in normal form: if `redQ r t hr hrt (normalForm t ht (c, a, b)) = 1`,
then `2^(r-2) ∣ cᵢ` and `2^(r-1) ∣ a, b`. -/
theorem normalForm_dvd_of_redQ_eq_one {r t : ℕ} (hr : 2 ≤ r) (hrt : r ≤ t)
    (c : Fin 6 → Fin (2 ^ (t - 2))) (a b : Fin (2 ^ (t - 1)))
    (h1 : redQ hr hrt (normalForm t (hr.trans hrt) (c, a, b)) = 1) :
    (∀ i : Fin 6, 2 ^ (r - 2) ∣ (c i).val) ∧ 2 ^ (r - 1) ∣ a.val ∧ 2 ^ (r - 1) ∣ b.val := by
  have hpow_mod : ∀ (g : Q r hr) (m n : ℕ), g ^ m = 1 → g ^ n = g ^ (n % m) :=
    fun g m n hg => by conv_lhs => rw [← Nat.mod_add_div n m, pow_add, pow_mul, hg, one_pow, mul_one]
  have hnf_red : redQ hr hrt (normalForm t (hr.trans hrt) (c, a, b)) =
      normalForm r hr
        (fun i => ⟨(c i).val % 2 ^ (r - 2), Nat.mod_lt _ (pow_pos (by decide) _)⟩,
         ⟨a.val % 2 ^ (r - 1), Nat.mod_lt _ (pow_pos (by decide) _)⟩,
         ⟨b.val % 2 ^ (r - 1), Nat.mod_lt _ (pow_pos (by decide) _)⟩) := by
    simp only [normalForm, map_mul, map_pow, redQ_zGen, redQ_xGen, redQ_yGen]
    rw [hpow_mod _ _ _ (zGen_pow_eq_one r hr 0), hpow_mod _ _ _ (zGen_pow_eq_one r hr 1),
      hpow_mod _ _ _ (zGen_pow_eq_one r hr 2), hpow_mod _ _ _ (zGen_pow_eq_one r hr 3),
      hpow_mod _ _ _ (zGen_pow_eq_one r hr 4), hpow_mod _ _ _ (zGen_pow_eq_one r hr 5),
      hpow_mod _ _ _ (xGen_pow_eq_one r hr), hpow_mod _ _ _ (yGen_pow_eq_one r hr)]
  have hnf_one : (1 : Q r hr) = normalForm r hr
      (fun _ => ⟨0, pow_pos (by decide) _⟩, ⟨0, pow_pos (by decide) _⟩, ⟨0, pow_pos (by decide) _⟩) := by
    simp [normalForm]
  have heq := (normalForm_bijective r hr).1 (hnf_red.symm.trans (h1.trans hnf_one))
  exact ⟨fun i => Nat.dvd_of_mod_eq_zero (congrArg Fin.val (congrFun (congrArg Prod.fst heq) i)),
    Nat.dvd_of_mod_eq_zero (congrArg Fin.val (congrArg (fun p => p.2.1) heq)),
    Nat.dvd_of_mod_eq_zero (congrArg Fin.val (congrArg (fun p => p.2.2) heq))⟩

/-- General commutator congruence bound in `Q t`: if `g ≡ 1 mod 2^p` and `h ≡ 1 mod 2^q`
(`p, q ≥ 1`, `r = min t (p + q) ≥ 2`), then `redQ r t _ _ (g * h * g⁻¹ * h⁻¹) = 1`. -/
theorem commutator_mem_ker_redQ {t p q r : ℕ} (ht : 2 ≤ t) (hr : 2 ≤ r) (hrt : r ≤ t)
    (hrpq : r ≤ p + q) (g h : Q t ht)
    (hg : ∀ i j : Fin 3, (2 ^ p : ℕ) ∣ (g.1.1 i j - (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ t))) i j).val)
    (hh : ∀ i j : Fin 3, (2 ^ q : ℕ) ∣ (h.1.1 i j - (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ t))) i j).val) :
    redQ hr hrt (g * h * g⁻¹ * h⁻¹) = 1 := by
  have hmat : ∀ (u : Q t ht) (d : ℕ),
      (∀ a b : Fin 3, (2 ^ d : ℕ) ∣ (u.1.1 a b - (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ t))) a b).val) →
      ∃ A : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ t)),
        u.1.1 = 1 + ((2 ^ d : ℕ) : ZMod (2 ^ t)) • A := fun u d hu => by
    have hE : ∀ a b : Fin 3, ∃ c : ZMod (2 ^ t),
        u.1.1 a b = (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ t))) a b + ((2 ^ d : ℕ) : ZMod (2 ^ t)) * c := by
      intro a b; obtain ⟨k, hk⟩ := hu a b
      refine ⟨(k : ZMod (2 ^ t)), ?_⟩
      have hd := congrArg (Nat.cast : ℕ → ZMod (2 ^ t)) hk
      simp only [ZMod.natCast_zmod_val, Nat.cast_mul] at hd
      linear_combination hd
    let A : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ t)) := fun a b => Classical.choose (hE a b)
    exact ⟨A, Matrix.ext fun a b => by
      rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; exact Classical.choose_spec (hE a b)⟩
  obtain ⟨A, hgA⟩ := hmat g p hg
  obtain ⟨B, hhB⟩ := hmat h q hh
  have hcomm_mat : g.1.1 * h.1.1 - h.1.1 * g.1.1 =
      ((2 ^ (p + q) : ℕ) : ZMod (2 ^ t)) • (A * B - B * A) := by
    rw [hgA, hhB, pow_add]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm, Nat.cast_mul, smul_sub]
    rw [mul_comm ((2 ^ q : ℕ) : ZMod (2 ^ t)) ((2 ^ p : ℕ) : ZMod (2 ^ t))]
    abel
  have hcomm_red : redQ hr hrt (g * h) = redQ hr hrt (h * g) := by
    apply Subtype.ext; apply Subtype.ext; ext i j
    change ZMod.castHom (pow_dvd_pow 2 hrt) (ZMod (2 ^ r)) ((g.1.1 * h.1.1) i j) =
      ZMod.castHom (pow_dvd_pow 2 hrt) (ZMod (2 ^ r)) ((h.1.1 * g.1.1) i j)
    apply sub_eq_zero.mp
    rw [← map_sub, ← Matrix.sub_apply, hcomm_mat, Matrix.smul_apply, smul_eq_mul, map_mul, map_natCast,
      (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow 2 hrpq), zero_mul]
  calc redQ hr hrt (g * h * g⁻¹ * h⁻¹)
      = redQ hr hrt (g * h) * (redQ hr hrt g)⁻¹ * (redQ hr hrt h)⁻¹ := by simp [map_mul, map_inv]
    _ = redQ hr hrt (h * g) * (redQ hr hrt g)⁻¹ * (redQ hr hrt h)⁻¹ := by rw [hcomm_red]
    _ = 1 := by rw [map_mul]; group

end H0Units.QLevel
