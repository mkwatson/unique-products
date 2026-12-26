module

public import Order.HigherRank.H0Units.PadicClosure
public import Mathlib.GroupTheory.PGroup

/-!
# Level-`2^t` quotients `Q_t = H0Padic / Γ_{2^t}(ℤ₂)` and their normal forms

For every `t ≥ 2`, defines the finite quotient
`Q t ht = {M ∈ SL₃(ℤ/2^t ℤ) | M mod 4 ∈ V4Mod4}`
together with its eight explicit generators `zGen 0, …, zGen 5, xGen, yGen`, proves the bijective
normal form `(c, a, b) ↦ z₁^{c₁} ⋯ z₆^{c₆} x^a y^b` (`0 ≤ cᵢ < 2^(t-2)`, `0 ≤ a, b < 2^(t-1)`),
proves that `Q t ht` is a finite `2`-group, and establishes congruence-kernel normal-form
divisibility and generator commutator bounds.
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
  simp only [redSL3, Matrix.SpecialLinearGroup.map, Matrix.map_apply]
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
  toFun g := ⟨redSL3 h₁₂ g.1, by
    change redSL3 h₁ (redSL3 h₁₂ g.1) ∈ V4Mod4
    rw [redSL3_comp]
    exact g.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a.1 b.1)

/-- Projection `H0Padic →* Q t ht` induced by `modPow2PadicHom t`. -/
noncomputable def padicToQ (t : ℕ) (ht : 2 ≤ t) : H0Padic →* Q t ht where
  toFun g := ⟨modPow2PadicHom t g.1, by
    change redSL3 ht (modPow2PadicHom t g.1) ∈ V4Mod4
    have hcomp := PadicInt.zmod_cast_comp_toZModPow (p := 2) 2 t ht
    have hred : redSL3 ht (modPow2PadicHom t g.1) = modPow2PadicHom 2 g.1 := by
      apply Subtype.ext; ext i j
      have h := congrFun (congrArg DFunLike.coe hcomp) (g.1.1 i j)
      simpa [redSL3, modPow2PadicHom, Matrix.SpecialLinearGroup.map_apply_coe] using h
    rw [hred]
    exact g.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a.1 b.1)

lemma redQ_padicToQ {t₁ t₂ : ℕ} (h₁ : 2 ≤ t₁) (h₁₂ : t₁ ≤ t₂) (g : H0Padic) :
    redQ h₁ h₁₂ (padicToQ t₂ (h₁.trans h₁₂) g) = padicToQ t₁ h₁ g := by
  apply Subtype.ext; apply Subtype.ext; ext i j
  have hcomp := PadicInt.zmod_cast_comp_toZModPow (p := 2) t₁ t₂ h₁₂
  have h := congrFun (congrArg DFunLike.coe hcomp) (g.1.1 i j)
  simpa [redQ, redSL3, padicToQ, modPow2PadicHom,
    Matrix.SpecialLinearGroup.map_apply_coe] using h

/-! ### Lifting The Exponent for `5` and the eight generators of `Q t` -/

/-- Lifting The Exponent for `5` at `p = 2`: `5^(2^k) = 1 + 2^(k+2) * u` with `u` odd. -/
lemma five_pow_two_pow (k : ℕ) : ∃ u : ℕ, u % 2 = 1 ∧ 5 ^ (2 ^ k) = 1 + 2 ^ (k + 2) * u := by
  induction k with
  | zero => exact ⟨1, rfl, by norm_num⟩
  | succ k ih =>
    obtain ⟨u, hu, heq⟩ := ih
    refine ⟨u + 2 ^ (k + 1) * u ^ 2, ?_, ?_⟩
    · have h2 : 2 ∣ 2 ^ (k + 1) * u ^ 2 :=
        dvd_mul_of_dvd_left (dvd_pow_self 2 (Nat.succ_ne_zero k)) _
      omega
    · calc 5 ^ (2 ^ (k + 1)) = (5 ^ (2 ^ k)) ^ 2 := by rw [← pow_mul, ← pow_succ]
        _ = (1 + 2 ^ (k + 2) * u) ^ 2 := by rw [heq]
        _ = 1 + 2 * 2 ^ (k + 2) * u + (2 ^ (k + 2)) ^ 2 * u ^ 2 := by ring
        _ = 1 + 2 ^ (k + 3) * (u + 2 ^ (k + 1) * u ^ 2) := by
            have h1 : 2 * 2 ^ (k + 2) = 2 ^ (k + 3) := (pow_succ' 2 (k + 2)).symm
            have h2 : (2 ^ (k + 2)) ^ 2 = 2 ^ (k + 3) * 2 ^ (k + 1) := by
              rw [← pow_mul, ← pow_add]; congr 1; omega
            rw [h1, h2]; ring

/-- `5` as a unit in `ZMod (2 ^ t)`. -/
noncomputable def fiveUnit (t : ℕ) : (ZMod (2 ^ t))ˣ :=
  ((ZMod.isUnit_iff_coprime 5 (2 ^ t)).mpr
    ((by decide : Nat.Coprime 5 2).pow_right t)).unit

/-- The inverse of `5` in `ZMod (2 ^ t)`. -/
noncomputable def fiveInv (t : ℕ) : ZMod (2 ^ t) :=
  ((fiveUnit t)⁻¹ : (ZMod (2 ^ t))ˣ)

@[simp] lemma fiveUnit_val (t : ℕ) : (fiveUnit t : ZMod (2 ^ t)) = 5 :=
  IsUnit.unit_spec _

@[simp] lemma fiveUnit_mul_fiveInv (t : ℕ) :
    (fiveUnit t : ZMod (2 ^ t)) * fiveInv t = 1 :=
  (fiveUnit t).mul_inv

@[simp] lemma five_mul_fiveInv (t : ℕ) :
    (5 : ZMod (2 ^ t)) * fiveInv t = 1 := by
  rw [← fiveUnit_val, fiveUnit_mul_fiveInv]

@[simp] lemma fiveInv_mul_fiveUnit (t : ℕ) :
    fiveInv t * (fiveUnit t : ZMod (2 ^ t)) = 1 :=
  (fiveUnit t).inv_mul

lemma fiveInv_two : fiveInv 2 = 1 := by
  have h := fiveUnit_mul_fiveInv 2
  rw [fiveUnit_val] at h
  have h5 : (5 : ZMod (2 ^ 2)) = 1 := by decide
  rw [h5, one_mul] at h
  exact h

lemma castHom_fiveInv {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ t₁)) (fiveInv t₂) = fiveInv t₁ := by
  have hmul : (fiveUnit t₁ : ZMod (2 ^ t₁)) *
      ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ t₁)) (fiveInv t₂) = 1 := by
    have h5 : (fiveUnit t₁ : ZMod (2 ^ t₁)) =
        ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ t₁)) (fiveUnit t₂ : ZMod (2 ^ t₂)) := by
      rw [fiveUnit_val, fiveUnit_val, map_ofNat]
    rw [h5, ← map_mul, fiveUnit_mul_fiveInv, map_one]
  calc ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ t₁)) (fiveInv t₂)
      = fiveInv t₁ * ((fiveUnit t₁ : ZMod (2 ^ t₁)) *
          ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ t₁)) (fiveInv t₂)) := by
        rw [← mul_assoc, fiveInv_mul_fiveUnit, one_mul]
    _ = fiveInv t₁ := by rw [hmul, mul_one]

lemma slTransvection_four_mem_V4 {t : ℕ} (ht : 2 ≤ t)
    (i j : Fin 3) (hij : i ≠ j) :
    slTransvection i j hij (4 : ZMod (2 ^ t)) ∈ Q t ht := by
  change redSL3 ht (slTransvection i j hij (4 : ZMod (2 ^ t))) ∈ V4Mod4
  have h1 : redSL3 ht (slTransvection i j hij (4 : ZMod (2 ^ t))) = 1 := by
    rw [redSL3, map_slTransvection]
    have h4 : ZMod.castHom (pow_dvd_pow 2 ht) (ZMod (2 ^ 2)) (4 : ZMod (2 ^ t)) = 0 := by
      rw [map_ofNat]; decide
    rw [h4]
    apply Subtype.ext; ext a b
    simp [slTransvection, Matrix.transvection]
  rw [h1]; exact V4Mod4.one_mem

/-- The six level-`4` generators `z₁, …, z₆ ∈ Q t`. -/
noncomputable def zGen (t : ℕ) (ht : 2 ≤ t) : Fin 6 → Q t ht
  | 0 => ⟨slTransvection 0 1 (by decide) 4, slTransvection_four_mem_V4 ht 0 1 (by decide)⟩
  | 1 => ⟨slTransvection 0 2 (by decide) 4, slTransvection_four_mem_V4 ht 0 2 (by decide)⟩
  | 2 => ⟨slTransvection 1 2 (by decide) 4, slTransvection_four_mem_V4 ht 1 2 (by decide)⟩
  | 3 => ⟨slTransvection 2 1 (by decide) 4, slTransvection_four_mem_V4 ht 2 1 (by decide)⟩
  | 4 => ⟨⟨!![(fiveUnit t : ZMod (2 ^ t)), 0, 0; 0, fiveInv t, 0; 0, 0, 1],
      by rw [Matrix.det_fin_three]; simp⟩, by
      change redSL3 ht _ ∈ V4Mod4
      have h1 : redSL3 ht ⟨!![(fiveUnit t : ZMod (2 ^ t)), 0, 0; 0, fiveInv t, 0; 0, 0, 1],
          by rw [Matrix.det_fin_three]; simp⟩ = 1 := by
        apply Subtype.ext; ext i j
        change ZMod.castHom (pow_dvd_pow 2 ht) (ZMod (2 ^ 2))
          ((!![(fiveUnit t : ZMod (2 ^ t)), 0, 0; 0, fiveInv t, 0; 0, 0, 1] :
            Matrix (Fin 3) (Fin 3) (ZMod (2 ^ t))) i j) =
          (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ 2))) i j
        have hfi : ZMod.castHom (pow_dvd_pow 2 ht) (ZMod 4) (fiveInv t) = 1 :=
          (castHom_fiveInv ht).trans fiveInv_two
        fin_cases i <;> fin_cases j <;>
          simp [fiveUnit_val, hfi, map_ofNat, -ZMod.castHom_apply] <;> decide
      rw [h1]; exact V4Mod4.one_mem⟩
  | 5 => ⟨⟨!![1, 0, 0; 0, (fiveUnit t : ZMod (2 ^ t)), 0; 0, 0, fiveInv t],
      by rw [Matrix.det_fin_three]; simp⟩, by
      change redSL3 ht _ ∈ V4Mod4
      have h1 : redSL3 ht ⟨!![1, 0, 0; 0, (fiveUnit t : ZMod (2 ^ t)), 0; 0, 0, fiveInv t],
          by rw [Matrix.det_fin_three]; simp⟩ = 1 := by
        apply Subtype.ext; ext i j
        change ZMod.castHom (pow_dvd_pow 2 ht) (ZMod (2 ^ 2))
          ((!![1, 0, 0; 0, (fiveUnit t : ZMod (2 ^ t)), 0; 0, 0, fiveInv t] :
            Matrix (Fin 3) (Fin 3) (ZMod (2 ^ t))) i j) =
          (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ 2))) i j
        have hfi : ZMod.castHom (pow_dvd_pow 2 ht) (ZMod 4) (fiveInv t) = 1 :=
          (castHom_fiveInv ht).trans fiveInv_two
        fin_cases i <;> fin_cases j <;>
          simp [fiveUnit_val, hfi, map_ofNat, -ZMod.castHom_apply] <;> decide
      rw [h1]; exact V4Mod4.one_mem⟩

/-- Generator `x = I + 2 E_{10} ∈ Q t`. -/
def xGen (t : ℕ) (ht : 2 ≤ t) : Q t ht :=
  ⟨slTransvection 1 0 (by decide) 2, by
    change (redSL3 ht (slTransvection 1 0 (by decide) 2)).1 = v0Mat ∨
      (redSL3 ht (slTransvection 1 0 (by decide) 2)).1 = v1Mat ∨
      (redSL3 ht (slTransvection 1 0 (by decide) 2)).1 = v2Mat ∨
      (redSL3 ht (slTransvection 1 0 (by decide) 2)).1 = v3Mat
    right; left
    ext i j
    change ZMod.castHom (pow_dvd_pow 2 ht) (ZMod (2 ^ 2))
      ((slTransvection 1 0 (by decide) (2 : ZMod (2 ^ t))).1 i j) = v1Mat i j
    fin_cases i <;> fin_cases j <;>
      simp [slTransvection, Matrix.transvection, Matrix.one_apply,
        v1Mat, map_ofNat, -ZMod.castHom_apply]⟩

/-- Generator `y = diag(-1, 1, -1) + 2 E_{20} ∈ Q t`. -/
def yGen (t : ℕ) (ht : 2 ≤ t) : Q t ht :=
  ⟨⟨!![-1, 0, 0; 0, 1, 0; 2, 0, -1], by rw [Matrix.det_fin_three]; simp⟩, by
    change (redSL3 ht _).1 = v0Mat ∨ (redSL3 ht _).1 = v1Mat ∨
      (redSL3 ht _).1 = v2Mat ∨ (redSL3 ht _).1 = v3Mat
    right; right; left
    ext i j
    change ZMod.castHom (pow_dvd_pow 2 ht) (ZMod (2 ^ 2))
      ((!![-1, 0, 0; 0, 1, 0; 2, 0, -1] : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ t))) i j) = v2Mat i j
    fin_cases i <;> fin_cases j <;>
      simp [v2Mat, map_ofNat, -ZMod.castHom_apply] <;> decide⟩

lemma redQ_zGen {t₁ t₂ : ℕ} (h₁ : 2 ≤ t₁) (h₁₂ : t₁ ≤ t₂) (i : Fin 6) :
    redQ h₁ h₁₂ (zGen t₂ (h₁.trans h₁₂) i) = zGen t₁ h₁ i := by
  fin_cases i
  all_goals
    apply Subtype.ext; apply Subtype.ext; ext r s
    change ZMod.castHom (pow_dvd_pow 2 h₁₂) (ZMod (2 ^ t₁))
      ((zGen t₂ (h₁.trans h₁₂) _).1.1 r s) = (zGen t₁ h₁ _).1.1 r s
    fin_cases r <;> fin_cases s <;>
      simp [zGen, slTransvection, Matrix.transvection, Matrix.single_apply, Matrix.one_apply,
        fiveUnit_val, castHom_fiveInv h₁₂, map_ofNat, -ZMod.castHom_apply]

lemma redQ_xGen {t₁ t₂ : ℕ} (h₁ : 2 ≤ t₁) (h₁₂ : t₁ ≤ t₂) :
    redQ h₁ h₁₂ (xGen t₂ (h₁.trans h₁₂)) = xGen t₁ h₁ := by
  apply Subtype.ext; apply Subtype.ext; ext r s
  change ZMod.castHom (pow_dvd_pow 2 h₁₂) (ZMod (2 ^ t₁))
    ((xGen t₂ (h₁.trans h₁₂)).1.1 r s) = (xGen t₁ h₁).1.1 r s
  fin_cases r <;> fin_cases s <;>
    simp [xGen, slTransvection, Matrix.transvection, Matrix.one_apply,
      map_ofNat, -ZMod.castHom_apply]

lemma redQ_yGen {t₁ t₂ : ℕ} (h₁ : 2 ≤ t₁) (h₁₂ : t₁ ≤ t₂) :
    redQ h₁ h₁₂ (yGen t₂ (h₁.trans h₁₂)) = yGen t₁ h₁ := by
  apply Subtype.ext; apply Subtype.ext; ext r s
  change ZMod.castHom (pow_dvd_pow 2 h₁₂) (ZMod (2 ^ t₁))
    ((yGen t₂ (h₁.trans h₁₂)).1.1 r s) = (yGen t₁ h₁).1.1 r s
  fin_cases r <;> fin_cases s <;> simp [yGen, map_ofNat, -ZMod.castHom_apply]

/-! ### Exact powers and relations of the generators -/

private lemma slTransvection_pow {R : Type*} [CommRing R]
    (i j : Fin 3) (hij : i ≠ j) (c : R) (n : ℕ) :
    (slTransvection i j hij c) ^ n = slTransvection i j hij ((n : R) * c) := by
  induction n with
  | zero =>
    rw [pow_zero]
    apply Subtype.ext; ext r s
    simp [slTransvection, Matrix.transvection]
  | succ n ih =>
    rw [pow_succ, ih]
    apply Subtype.ext
    change Matrix.transvection i j ((n : R) * c) * Matrix.transvection i j c =
      Matrix.transvection i j (((n + 1 : ℕ) : R) * c)
    rw [Matrix.transvection_mul_transvection_same i j hij]
    congr 1; push_cast; ring

lemma yGen_sq (t : ℕ) (ht : 2 ≤ t) :
    (yGen t ht).1 ^ 2 = slTransvection 2 0 (by decide) (-4 : ZMod (2 ^ t)) := by
  apply Subtype.ext
  rw [sq]
  change (yGen t ht).1.1 * (yGen t ht).1.1 = (slTransvection 2 0 (by decide) (-4 : ZMod (2 ^ t))).1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [yGen, slTransvection, Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.single_apply, Matrix.one_apply] <;> ring

lemma yGen_mul_xGen (t : ℕ) (ht : 2 ≤ t) :
    yGen t ht * xGen t ht = (xGen t ht)⁻¹ * yGen t ht := by
  have hxinv : (xGen t ht)⁻¹.1 = slTransvection 1 0 (by decide) (-2 : ZMod (2 ^ t)) := by
    apply inv_eq_of_mul_eq_one_right
    apply Subtype.ext
    change Matrix.transvection 1 0 (2 : ZMod (2 ^ t)) * Matrix.transvection 1 0 (-2) = 1
    rw [Matrix.transvection_mul_transvection_same 1 0 (by decide)]
    simp [Matrix.transvection]
  apply Subtype.ext; apply Subtype.ext
  change (yGen t ht).1.1 * (xGen t ht).1.1 = (xGen t ht)⁻¹.1.1 * (yGen t ht).1.1
  rw [hxinv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [yGen, xGen, slTransvection, Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.single_apply, Matrix.one_apply] <;> ring

lemma zGen_pow_eq_one (t : ℕ) (ht : 2 ≤ t) (i : Fin 6) :
    zGen t ht i ^ (2 ^ (t - 2)) = 1 := by
  have h2t : ((2 ^ (t - 2) : ℕ) : ZMod (2 ^ t)) * 4 = 0 := by
    have hnat : 2 ^ (t - 2) * 4 = 2 ^ t := by
      have : 4 = 2 ^ 2 := rfl
      rw [this, ← pow_add]; congr 1; omega
    have := congrArg (Nat.cast : ℕ → ZMod (2 ^ t)) hnat
    simpa [ZMod.natCast_self] using this
  have h5pow : (fiveUnit t : ZMod (2 ^ t)) ^ (2 ^ (t - 2)) = 1 := by
    obtain ⟨u, _, heq⟩ := five_pow_two_pow (t - 2)
    have h5 : (5 : ZMod (2 ^ t)) ^ (2 ^ (t - 2)) = 1 := by
      have hcast := congrArg (Nat.cast : ℕ → ZMod (2 ^ t)) heq
      have hpow_eq : t - 2 + 2 = t := by omega
      rw [hpow_eq] at hcast
      simpa [ZMod.natCast_self] using hcast
    simpa [fiveUnit_val] using h5
  have h5invpow : (fiveInv t) ^ (2 ^ (t - 2)) = 1 := by
    have h1 : (fiveUnit t : ZMod (2 ^ t)) ^ (2 ^ (t - 2)) * (fiveInv t) ^ (2 ^ (t - 2)) = 1 := by
      rw [← mul_pow, fiveUnit_mul_fiveInv, one_pow]
    rw [h5pow, one_mul] at h1
    exact h1
  fin_cases i
  · apply Subtype.ext; change (slTransvection 0 1 (by decide) 4) ^ (2 ^ (t - 2)) = 1
    rw [slTransvection_pow, h2t]; apply Subtype.ext; ext r s; simp [slTransvection, Matrix.transvection]
  · apply Subtype.ext; change (slTransvection 0 2 (by decide) 4) ^ (2 ^ (t - 2)) = 1
    rw [slTransvection_pow, h2t]; apply Subtype.ext; ext r s; simp [slTransvection, Matrix.transvection]
  · apply Subtype.ext; change (slTransvection 1 2 (by decide) 4) ^ (2 ^ (t - 2)) = 1
    rw [slTransvection_pow, h2t]; apply Subtype.ext; ext r s; simp [slTransvection, Matrix.transvection]
  · apply Subtype.ext; change (slTransvection 2 1 (by decide) 4) ^ (2 ^ (t - 2)) = 1
    rw [slTransvection_pow, h2t]; apply Subtype.ext; ext r s; simp [slTransvection, Matrix.transvection]
  · have hdiag : ∀ n : ℕ, ((zGen t ht 4).1 ^ n).1 =
        !![(fiveUnit t : ZMod (2 ^ t)) ^ n, 0, 0;
           0, (fiveInv t) ^ n, 0;
           0, 0, 1] := by
      intro n
      induction n with
      | zero => ext r s; fin_cases r <;> fin_cases s <;> simp
      | succ n ih =>
        rw [pow_succ _ n, Matrix.SpecialLinearGroup.coe_mul, ih]
        ext r s; fin_cases r <;> fin_cases s <;>
          simp [zGen, Matrix.mul_apply, Fin.sum_univ_three, pow_succ]
    apply Subtype.ext; apply Subtype.ext
    change ((zGen t ht 4).1 ^ 2 ^ (t - 2)).1 = 1
    rw [hdiag, h5pow, h5invpow]
    ext r s; fin_cases r <;> fin_cases s <;> simp
  · have hdiag : ∀ n : ℕ, ((zGen t ht 5).1 ^ n).1 =
        !![1, 0, 0;
           0, (fiveUnit t : ZMod (2 ^ t)) ^ n, 0;
           0, 0, (fiveInv t) ^ n] := by
      intro n
      induction n with
      | zero => ext r s; fin_cases r <;> fin_cases s <;> simp
      | succ n ih =>
        rw [pow_succ _ n, Matrix.SpecialLinearGroup.coe_mul, ih]
        ext r s; fin_cases r <;> fin_cases s <;>
          simp [zGen, Matrix.mul_apply, Fin.sum_univ_three, pow_succ]
    apply Subtype.ext; apply Subtype.ext
    change ((zGen t ht 5).1 ^ 2 ^ (t - 2)).1 = 1
    rw [hdiag, h5pow, h5invpow]
    ext r s; fin_cases r <;> fin_cases s <;> simp

lemma xGen_pow_eq_one (t : ℕ) (ht : 2 ≤ t) :
    xGen t ht ^ (2 ^ (t - 1)) = 1 := by
  have h2t : ((2 ^ (t - 1) : ℕ) : ZMod (2 ^ t)) * 2 = 0 := by
    have hnat : 2 ^ (t - 1) * 2 = 2 ^ t := by rw [← pow_succ]; congr 1; omega
    have := congrArg (Nat.cast : ℕ → ZMod (2 ^ t)) hnat
    simpa [ZMod.natCast_self] using this
  apply Subtype.ext
  change (slTransvection 1 0 (by decide) (2 : ZMod (2 ^ t))) ^ (2 ^ (t - 1)) = 1
  rw [slTransvection_pow, h2t]
  apply Subtype.ext; ext r s; simp [slTransvection, Matrix.transvection]

lemma yGen_pow_eq_one (t : ℕ) (ht : 2 ≤ t) :
    yGen t ht ^ (2 ^ (t - 1)) = 1 := by
  have hexp : 2 ^ (t - 1) = 2 * 2 ^ (t - 2) := by rw [← pow_succ']; congr 1; omega
  have h2t : ((2 ^ (t - 2) : ℕ) : ZMod (2 ^ t)) * (-4 : ZMod (2 ^ t)) = 0 := by
    have hnat : 2 ^ (t - 2) * 4 = 2 ^ t := by
      have : 4 = 2 ^ 2 := rfl; rw [this, ← pow_add]; congr 1; omega
    have h0 : ((2 ^ (t - 2) : ℕ) : ZMod (2 ^ t)) * 4 = 0 := by
      have := congrArg (Nat.cast : ℕ → ZMod (2 ^ t)) hnat
      simpa [ZMod.natCast_self] using this
    rw [mul_neg, h0, neg_zero]
  apply Subtype.ext
  change (yGen t ht).1 ^ (2 ^ (t - 1)) = 1
  rw [hexp, pow_mul, yGen_sq t ht, slTransvection_pow, h2t]
  apply Subtype.ext; ext r s; simp [slTransvection, Matrix.transvection]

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
  have hdvd : 2 ^ (t + 1) ∣ 2 ^ t * 2 ^ t := by
    rw [← pow_add]; exact pow_dvd_pow 2 (by omega)
  have hcast : ((2 ^ t * 2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  simpa using hcast

private lemma zmod_two_mul_pow_t_eq_zero (t : ℕ) :
    (2 : ZMod (2 ^ (t + 1))) * ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) = 0 := by
  have hnat : 2 * 2 ^ t = 2 ^ (t + 1) := by rw [pow_succ']
  have := congrArg (Nat.cast : ℕ → ZMod (2 ^ (t + 1))) hnat
  simpa [ZMod.natCast_self] using this

/-- Every element of `Q (t + 1)` in `ker(redQ (t + 1) → Q t)` is central in `Q (t + 1)`. -/
private lemma mem_ker_redQ_commute {t : ℕ} (ht : 2 ≤ t)
    (g h : Q (t + 1) (Nat.le_succ_of_le ht)) (hh : redQ ht (Nat.le_succ t) h = 1) :
    g * h = h * g := by
  have hker : ∀ i j : Fin 3, ∃ b : ZMod (2 ^ (t + 1)),
      h.1.1 i j = (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ (t + 1)))) i j +
        ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) * b := by
    intro i j
    have hred : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ t)) (ZMod (2 ^ t)) (h.1.1 i j) =
        (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ t))) i j := by
      have := congrArg (fun X : Q t ht => X.1.1 i j) hh
      simpa [redQ, redSL3, Matrix.SpecialLinearGroup.map_apply_coe] using this
    have hsub0 : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ t)) (ZMod (2 ^ t))
        (h.1.1 i j - (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ (t + 1)))) i j) = 0 := by
      rw [map_sub, hred]
      have h1 : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ t)) (ZMod (2 ^ t))
          ((1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ (t + 1)))) i j) =
          (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ t))) i j := by
        by_cases hij : i = j
        · subst hij; simp only [Matrix.one_apply_eq, map_one]
        · simp only [Matrix.one_apply_ne hij, map_zero]
      rw [h1, sub_self]
    set d := h.1.1 i j - (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ (t + 1)))) i j
    have hdvd : 2 ^ t ∣ d.val := by
      rw [← ZMod.natCast_eq_zero_iff]
      simpa [ZMod.castHom_apply, ZMod.cast_natCast (pow_dvd_pow 2 (Nat.le_succ t))] using hsub0
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨(q : ZMod (2 ^ (t + 1))), ?_⟩
    have hd_eq : d = ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) * (q : ZMod (2 ^ (t + 1))) := by
      have := congrArg (Nat.cast : ℕ → ZMod (2 ^ (t + 1))) hq
      simpa [ZMod.natCast_zmod_val] using this
    linear_combination hd_eq
  have hg2 : ∀ i j : Fin 3, ∃ a : ZMod (2 ^ (t + 1)),
      g.1.1 i j = (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ (t + 1)))) i j + 2 * a := by
    intro i j
    have ht1 : 2 ≤ t + 1 := Nat.le_succ_of_le ht
    have hmod4 : (redSL3 ht1 g.1).1 = v0Mat ∨ (redSL3 ht1 g.1).1 = v1Mat ∨
        (redSL3 ht1 g.1).1 = v2Mat ∨ (redSL3 ht1 g.1).1 = v3Mat := g.2
    have hmod2 : ZMod.castHom (pow_dvd_pow 2 (by omega : 1 ≤ t + 1)) (ZMod (2 ^ 1))
        (g.1.1 i j - (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ (t + 1)))) i j) = 0 := by
      have hcomp : ZMod.castHom (pow_dvd_pow 2 (by omega : 1 ≤ t + 1)) (ZMod (2 ^ 1)) =
          (ZMod.castHom (pow_dvd_pow 2 (by decide : 1 ≤ 2)) (ZMod (2 ^ 1))).comp
            (ZMod.castHom (pow_dvd_pow 2 ht1) (ZMod (2 ^ 2))) :=
        (ZMod.castHom_comp _ _).symm
      rw [hcomp, RingHom.comp_apply, map_sub]
      have h1 : ZMod.castHom (pow_dvd_pow 2 ht1) (ZMod (2 ^ 2))
          ((1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ (t + 1)))) i j) =
          (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ 2))) i j := by
        by_cases hij : i = j
        · subst hij; simp only [Matrix.one_apply_eq, map_one]
        · simp only [Matrix.one_apply_ne hij, map_zero]
      rw [h1]
      have hg4 : ZMod.castHom (pow_dvd_pow 2 ht1) (ZMod (2 ^ 2)) (g.1.1 i j) =
          (redSL3 ht1 g.1).1 i j := rfl
      rw [hg4]
      rcases hmod4 with h0 | h1 | h2 | h3
      · rw [h0]; fin_cases i <;> fin_cases j <;> decide
      · rw [h1]; fin_cases i <;> fin_cases j <;> decide
      · rw [h2]; fin_cases i <;> fin_cases j <;> decide
      · rw [h3]; fin_cases i <;> fin_cases j <;> decide
    set d := g.1.1 i j - (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ (t + 1)))) i j
    have hdvd : 2 ∣ d.val := by
      have := (ZMod.natCast_eq_zero_iff d.val (2 ^ 1)).mp (by
        simpa [ZMod.castHom_apply, ZMod.cast_natCast (pow_dvd_pow 2 (by omega : 1 ≤ t + 1))] using hmod2)
      simpa using this
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨(q : ZMod (2 ^ (t + 1))), ?_⟩
    have hd_eq : d = 2 * (q : ZMod (2 ^ (t + 1))) := by
      have := congrArg (Nat.cast : ℕ → ZMod (2 ^ (t + 1))) hq
      simpa [ZMod.natCast_zmod_val] using this
    linear_combination hd_eq
  let A : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ (t + 1))) := fun i j => Classical.choose (hg2 i j)
  let B : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ (t + 1))) := fun i j => Classical.choose (hker i j)
  have hA : g.1.1 = 1 + (2 : ZMod (2 ^ (t + 1))) • A := by
    ext i j; rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; exact Classical.choose_spec (hg2 i j)
  have hB : h.1.1 = 1 + ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) • B := by
    ext i j; rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; exact Classical.choose_spec (hker i j)
  apply Subtype.ext; apply Subtype.ext
  change g.1.1 * h.1.1 = h.1.1 * g.1.1
  rw [hA, hB]
  have h2t0 : (2 : ZMod (2 ^ (t + 1))) * ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) = 0 :=
    zmod_two_mul_pow_t_eq_zero t
  have h2t0' : ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) * (2 : ZMod (2 ^ (t + 1))) = 0 := by
    rw [mul_comm, h2t0]
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm, h2t0, h2t0', zero_smul, add_zero]
  abel

/-- Exact top-layer matrix formula `(g^(2^e)).1 = 1 + (2^t) • T` in `SL₃(ℤ/2^(t+1) ℤ)`. -/
private def basisMat : Fin 8 → Matrix (Fin 3) (Fin 3) (ZMod 2)
  | 0 => !![0, 1, 0; 0, 0, 0; 0, 0, 0]
  | 1 => !![0, 0, 1; 0, 0, 0; 0, 0, 0]
  | 2 => !![0, 0, 0; 0, 0, 1; 0, 0, 0]
  | 3 => !![0, 0, 0; 0, 0, 0; 0, 1, 0]
  | 4 => !![1, 0, 0; 0, 1, 0; 0, 0, 0]
  | 5 => !![0, 0, 0; 0, 1, 0; 0, 0, 1]
  | 6 => !![0, 0, 0; 1, 0, 0; 0, 0, 0]
  | 7 => !![0, 0, 0; 0, 0, 0; 1, 0, 0]

private lemma basisMat_top_layer {t : ℕ} (ht : 2 ≤ t) :
    let lift2 (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ (t + 1))) :=
      1 + ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) • M.map (fun c => (c.val : ZMod (2 ^ (t + 1))))
    (zGen (t + 1) (by omega) 0 ^ (2 ^ (t - 2))).1.1 = lift2 (basisMat 0) ∧
    (zGen (t + 1) (by omega) 1 ^ (2 ^ (t - 2))).1.1 = lift2 (basisMat 1) ∧
    (zGen (t + 1) (by omega) 2 ^ (2 ^ (t - 2))).1.1 = lift2 (basisMat 2) ∧
    (zGen (t + 1) (by omega) 3 ^ (2 ^ (t - 2))).1.1 = lift2 (basisMat 3) ∧
    (zGen (t + 1) (by omega) 4 ^ (2 ^ (t - 2))).1.1 = lift2 (basisMat 4) ∧
    (zGen (t + 1) (by omega) 5 ^ (2 ^ (t - 2))).1.1 = lift2 (basisMat 5) ∧
    (xGen (t + 1) (by omega) ^ (2 ^ (t - 1))).1.1 = lift2 (basisMat 6) ∧
    (yGen (t + 1) (by omega) ^ (2 ^ (t - 1))).1.1 = lift2 (basisMat 7) := by
  intro lift2
  have h4pow : ((2 ^ (t - 2) : ℕ) : ZMod (2 ^ (t + 1))) * 4 = ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) := by
    have hnat : 2 ^ (t - 2) * 4 = 2 ^ t := by
      have : 4 = 2 ^ 2 := rfl; rw [this, ← pow_add]; congr 1; omega
    simpa using congrArg (Nat.cast : ℕ → ZMod (2 ^ (t + 1))) hnat
  have h2pow : ((2 ^ (t - 1) : ℕ) : ZMod (2 ^ (t + 1))) * 2 = ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) := by
    have hnat : 2 ^ (t - 1) * 2 = 2 ^ t := by rw [← pow_succ]; congr 1; omega
    simpa using congrArg (Nat.cast : ℕ → ZMod (2 ^ (t + 1))) hnat
  have hneg2t : -((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) = ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) := by
    have h0 := zmod_two_mul_pow_t_eq_zero t
    linear_combination -h0
  have h5_top : (fiveUnit (t + 1) : ZMod (2 ^ (t + 1))) ^ (2 ^ (t - 2)) =
      1 + ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) := by
    obtain ⟨u, hu, heq⟩ := five_pow_two_pow (t - 2)
    have hpow_eq : t - 2 + 2 = t := by omega
    rw [hpow_eq] at heq
    have hcast := congrArg (Nat.cast : ℕ → ZMod (2 ^ (t + 1))) heq
    rw [fiveUnit_val]
    have hu_eq : ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) * (u : ZMod (2 ^ (t + 1))) =
        ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) := by
      have hu2 : u = 2 * (u / 2) + 1 := by omega
      have hucast : (u : ZMod (2 ^ (t + 1))) = 2 * ((u / 2 : ℕ) : ZMod (2 ^ (t + 1))) + 1 := by
        conv_lhs => rw [hu2]
        push_cast; ring
      rw [hucast]
      have h0 := zmod_two_mul_pow_t_eq_zero t
      linear_combination ((u / 2 : ℕ) : ZMod (2 ^ (t + 1))) * h0
    have hcast' : (5 : ZMod (2 ^ (t + 1))) ^ (2 ^ (t - 2)) =
        1 + ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) * (u : ZMod (2 ^ (t + 1))) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, Nat.cast_mul] using hcast
    rw [hcast', hu_eq]
  have h5inv_top : (fiveInv (t + 1)) ^ (2 ^ (t - 2)) =
      1 + ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) := by
    have hprod : (1 + ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1)))) *
        (1 + ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1)))) = 1 := by
      have hsq := zmod_two_pow_mul_self_eq_zero ht
      have h2 := zmod_two_mul_pow_t_eq_zero t
      linear_combination hsq + h2
    have h1 : (fiveUnit (t + 1) : ZMod (2 ^ (t + 1))) ^ (2 ^ (t - 2)) *
        (fiveInv (t + 1)) ^ (2 ^ (t - 2)) = 1 := by
      rw [← mul_pow, fiveUnit_mul_fiveInv, one_pow]
    rw [h5_top] at h1
    calc (fiveInv (t + 1)) ^ (2 ^ (t - 2))
        = (1 + ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1)))) *
            ((1 + ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1)))) *
              (fiveInv (t + 1)) ^ (2 ^ (t - 2))) := by
          rw [← mul_assoc, hprod, one_mul]
      _ = 1 + ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) := by rw [h1, mul_one]
  have hcast1 : (ZMod.cast (1 : ZMod 2) : ZMod (2 ^ (t + 1))) = 1 := by
    rw [ZMod.cast_eq_val, ZMod.val_one, Nat.cast_one]
  have ht1 : 2 ≤ t + 1 := Nat.le_succ_of_le ht
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ((slTransvection 0 1 (by decide) (4 : ZMod (2 ^ (t + 1)))) ^ (2 ^ (t - 2))).1 = _
    rw [slTransvection_pow, h4pow]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [lift2, basisMat, slTransvection, Matrix.transvection, hcast1]
  · change ((slTransvection 0 2 (by decide) (4 : ZMod (2 ^ (t + 1)))) ^ (2 ^ (t - 2))).1 = _
    rw [slTransvection_pow, h4pow]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [lift2, basisMat, slTransvection, Matrix.transvection, hcast1]
  · change ((slTransvection 1 2 (by decide) (4 : ZMod (2 ^ (t + 1)))) ^ (2 ^ (t - 2))).1 = _
    rw [slTransvection_pow, h4pow]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [lift2, basisMat, slTransvection, Matrix.transvection, hcast1]
  · change ((slTransvection 2 1 (by decide) (4 : ZMod (2 ^ (t + 1)))) ^ (2 ^ (t - 2))).1 = _
    rw [slTransvection_pow, h4pow]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [lift2, basisMat, slTransvection, Matrix.transvection, hcast1]
  · have hdiag : ∀ n : ℕ, ((zGen (t + 1) ht1 4).1 ^ n).1 =
        !![(fiveUnit (t + 1) : ZMod (2 ^ (t + 1))) ^ n, 0, 0;
           0, (fiveInv (t + 1)) ^ n, 0;
           0, 0, 1] := by
      intro n; induction n with
      | zero => ext r s; fin_cases r <;> fin_cases s <;> simp
      | succ n ih =>
        rw [pow_succ _ n, Matrix.SpecialLinearGroup.coe_mul, ih]
        ext r s; fin_cases r <;> fin_cases s <;>
          simp [zGen, Matrix.mul_apply, Fin.sum_univ_three, pow_succ]
    change ((zGen (t + 1) ht1 4).1 ^ (2 ^ (t - 2))).1 = _
    rw [hdiag, h5_top, h5inv_top]
    ext i j; fin_cases i <;> fin_cases j <;> simp [lift2, basisMat, hcast1]
  · have hdiag : ∀ n : ℕ, ((zGen (t + 1) ht1 5).1 ^ n).1 =
        !![1, 0, 0;
           0, (fiveUnit (t + 1) : ZMod (2 ^ (t + 1))) ^ n, 0;
           0, 0, (fiveInv (t + 1)) ^ n] := by
      intro n; induction n with
      | zero => ext r s; fin_cases r <;> fin_cases s <;> simp
      | succ n ih =>
        rw [pow_succ _ n, Matrix.SpecialLinearGroup.coe_mul, ih]
        ext r s; fin_cases r <;> fin_cases s <;>
          simp [zGen, Matrix.mul_apply, Fin.sum_univ_three, pow_succ]
    change ((zGen (t + 1) ht1 5).1 ^ (2 ^ (t - 2))).1 = _
    rw [hdiag, h5_top, h5inv_top]
    ext i j; fin_cases i <;> fin_cases j <;> simp [lift2, basisMat, hcast1]
  · change ((slTransvection 1 0 (by decide) (2 : ZMod (2 ^ (t + 1)))) ^ (2 ^ (t - 1))).1 = _
    rw [slTransvection_pow, h2pow]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [lift2, basisMat, slTransvection, Matrix.transvection, hcast1]
  · have hexp : 2 ^ (t - 1) = 2 * 2 ^ (t - 2) := by rw [← pow_succ']; congr 1; omega
    change ((yGen (t + 1) ht1).1 ^ (2 ^ (t - 1))).1 = _
    rw [hexp, pow_mul, yGen_sq (t + 1) ht1, slTransvection_pow]
    have hneg4 : ((2 ^ (t - 2) : ℕ) : ZMod (2 ^ (t + 1))) * (-4 : ZMod (2 ^ (t + 1))) =
        ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) := by
      rw [mul_neg, h4pow, hneg2t]
    rw [hneg4]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [lift2, basisMat, slTransvection, Matrix.transvection, hcast1]

private lemma basisMat_sum_apply {R : Type*} [CommRing R] (e : Fin 8 → Fin 2) (r s : Fin 3) :
    (∑ j : Fin 8, ((e j).val : R) • (basisMat j).map (fun c => (c.val : R))) r s =
      match r, s with
      | 0, 1 => ((e 0).val : R)
      | 0, 2 => ((e 1).val : R)
      | 1, 2 => ((e 2).val : R)
      | 2, 1 => ((e 3).val : R)
      | 0, 0 => ((e 4).val : R)
      | 2, 2 => ((e 5).val : R)
      | 1, 0 => ((e 6).val : R)
      | 2, 0 => ((e 7).val : R)
      | 1, 1 => ((e 4).val : R) + ((e 5).val : R) := by
  have hcast1 : (ZMod.cast (1 : ZMod 2) : R) = 1 := by
    rw [ZMod.cast_eq_val, ZMod.val_one, Nat.cast_one]
  simp only [Fin.sum_univ_eight, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, basisMat]
  fin_cases r <;> fin_cases s <;> simp [hcast1]

private lemma div_pow_lt_two {m k n : ℕ} (hkn : k + 1 = n) (hm : m < 2 ^ n) :
    m / 2 ^ k < 2 :=
  (Nat.div_lt_iff_lt_mul (pow_pos (by decide) k)).mpr (by rw [mul_comm, ← pow_succ, hkn]; exact hm)

private noncomputable def topGen (t : ℕ) (ht : 2 ≤ t) (j : Fin 8) :
    Q (t + 1) (Nat.le_succ_of_le ht) :=
  let ht1 : 2 ≤ t + 1 := Nat.le_succ_of_le ht
  match j with
  | 0 => zGen (t + 1) ht1 0 ^ (2 ^ (t - 2))
  | 1 => zGen (t + 1) ht1 1 ^ (2 ^ (t - 2))
  | 2 => zGen (t + 1) ht1 2 ^ (2 ^ (t - 2))
  | 3 => zGen (t + 1) ht1 3 ^ (2 ^ (t - 2))
  | 4 => zGen (t + 1) ht1 4 ^ (2 ^ (t - 2))
  | 5 => zGen (t + 1) ht1 5 ^ (2 ^ (t - 2))
  | 6 => xGen (t + 1) ht1 ^ (2 ^ (t - 1))
  | 7 => yGen (t + 1) ht1 ^ (2 ^ (t - 1))

private lemma topGen_ker {t : ℕ} (ht : 2 ≤ t) (j : Fin 8) :
    redQ ht (Nat.le_succ t) (topGen t ht j) = 1 := by
  fin_cases j
  · simp [topGen, map_pow, redQ_zGen, zGen_pow_eq_one]
  · simp [topGen, map_pow, redQ_zGen, zGen_pow_eq_one]
  · simp [topGen, map_pow, redQ_zGen, zGen_pow_eq_one]
  · simp [topGen, map_pow, redQ_zGen, zGen_pow_eq_one]
  · simp [topGen, map_pow, redQ_zGen, zGen_pow_eq_one]
  · simp [topGen, map_pow, redQ_zGen, zGen_pow_eq_one]
  · simp [topGen, map_pow, redQ_xGen, xGen_pow_eq_one]
  · simp [topGen, map_pow, redQ_yGen, yGen_pow_eq_one]

private lemma topGen_comm {t : ℕ} (ht : 2 ≤ t) (j : Fin 8)
    (g : Q (t + 1) (Nat.le_succ_of_le ht)) : g * topGen t ht j = topGen t ht j * g :=
  mem_ker_redQ_commute ht g (topGen t ht j) (topGen_ker ht j)

private noncomputable def epsProd (t : ℕ) (ht : 2 ≤ t) (e : Fin 8 → Fin 2) :
    Q (t + 1) (Nat.le_succ_of_le ht) :=
  topGen t ht 0 ^ (e 0).val * topGen t ht 1 ^ (e 1).val * topGen t ht 2 ^ (e 2).val *
  topGen t ht 3 ^ (e 3).val * topGen t ht 4 ^ (e 4).val * topGen t ht 5 ^ (e 5).val *
  topGen t ht 6 ^ (e 6).val * topGen t ht 7 ^ (e 7).val

private lemma epsProd_mat {t : ℕ} (ht : 2 ≤ t) (e : Fin 8 → Fin 2) :
    (epsProd t ht e).1.1 =
      1 + ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) •
        (∑ j : Fin 8, ((e j).val : ZMod (2 ^ (t + 1))) •
          (basisMat j).map (fun c => (c.val : ZMod (2 ^ (t + 1))))) := by
  have htop_mat : ∀ j : Fin 8, (topGen t ht j).1.1 =
      1 + ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) •
        (basisMat j).map (fun c => (c.val : ZMod (2 ^ (t + 1)))) := by
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := basisMat_top_layer ht
    intro j; fin_cases j <;> assumption
  have htop_pow : ∀ (j : Fin 8) (b : Fin 2), (topGen t ht j ^ b.val).1.1 =
      1 + ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) •
        ((b.val : ZMod (2 ^ (t + 1))) •
          (basisMat j).map (fun c => (c.val : ZMod (2 ^ (t + 1))))) := by
    intro j b
    fin_cases b
    · simp
    · simp [htop_mat j]
  have hlin_mul : ∀ A B : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ (t + 1))),
      (1 + ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) • A) *
      (1 + ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) • B) =
      1 + ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) • (A + B) := by
    intro A B
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm,
      zmod_two_pow_mul_self_eq_zero ht, zero_smul, add_zero, smul_add, add_assoc]
  change (topGen t ht 0 ^ (e 0).val).1.1 * (topGen t ht 1 ^ (e 1).val).1.1 *
    (topGen t ht 2 ^ (e 2).val).1.1 * (topGen t ht 3 ^ (e 3).val).1.1 *
    (topGen t ht 4 ^ (e 4).val).1.1 * (topGen t ht 5 ^ (e 5).val).1.1 *
    (topGen t ht 6 ^ (e 6).val).1.1 * (topGen t ht 7 ^ (e 7).val).1.1 = _
  simp only [htop_pow, hlin_mul, Fin.sum_univ_eight]

private lemma epsProd_inj {t : ℕ} (ht : 2 ≤ t) : Function.Injective (epsProd t ht) := by
  intro e₁ e₂ heq
  have hmat := congrArg (fun g : Q (t + 1) (Nat.le_succ_of_le ht) => g.1.1) heq
  rw [epsProd_mat ht, epsProd_mat ht] at hmat
  have hdiff_eq : ∀ r s : Fin 3,
      ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) *
        ((∑ j : Fin 8, ((e₁ j).val : ZMod (2 ^ (t + 1))) •
            (basisMat j).map (fun c => (c.val : ZMod (2 ^ (t + 1))))) r s -
         (∑ j : Fin 8, ((e₂ j).val : ZMod (2 ^ (t + 1))) •
            (basisMat j).map (fun c => (c.val : ZMod (2 ^ (t + 1))))) r s) =
        0 := by
    intro r s
    have hij := congrFun (congrFun hmat r) s
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij
    linear_combination hij
  have hmod2 : ∀ (x y : Fin 2),
      ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) *
        ((x.val : ZMod (2 ^ (t + 1))) - (y.val : ZMod (2 ^ (t + 1)))) = 0 →
      x = y := by
    intro x y hxy
    have hne : ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro h
      have := Nat.le_of_dvd (pow_pos (by decide) t) h
      have : 2 ^ t < 2 ^ (t + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self t)
      omega
    fin_cases x <;> fin_cases y
    · rfl
    · simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_sub, mul_neg,
        mul_one, neg_eq_zero] at hxy
      exact absurd hxy hne
    · simp only [Fin.val_one, Fin.val_zero, Nat.cast_one, Nat.cast_zero, sub_zero, mul_one] at hxy
      exact absurd hxy hne
    · rfl
  funext j
  fin_cases j
  · have h := hdiff_eq 0 1; rw [basisMat_sum_apply, basisMat_sum_apply] at h; exact hmod2 _ _ h
  · have h := hdiff_eq 0 2; rw [basisMat_sum_apply, basisMat_sum_apply] at h; exact hmod2 _ _ h
  · have h := hdiff_eq 1 2; rw [basisMat_sum_apply, basisMat_sum_apply] at h; exact hmod2 _ _ h
  · have h := hdiff_eq 2 1; rw [basisMat_sum_apply, basisMat_sum_apply] at h; exact hmod2 _ _ h
  · have h := hdiff_eq 0 0; rw [basisMat_sum_apply, basisMat_sum_apply] at h; exact hmod2 _ _ h
  · have h := hdiff_eq 2 2; rw [basisMat_sum_apply, basisMat_sum_apply] at h; exact hmod2 _ _ h
  · have h := hdiff_eq 1 0; rw [basisMat_sum_apply, basisMat_sum_apply] at h; exact hmod2 _ _ h
  · have h := hdiff_eq 2 0; rw [basisMat_sum_apply, basisMat_sum_apply] at h; exact hmod2 _ _ h

private lemma epsProd_surj {t : ℕ} (ht : 2 ≤ t)
    (h : Q (t + 1) (Nat.le_succ_of_le ht)) (hh : redQ ht (Nat.le_succ t) h = 1) :
    ∃ e : Fin 8 → Fin 2, epsProd t ht e = h := by
  have hker : ∀ i j : Fin 3, ∃ b : Fin 2,
      h.1.1 i j = (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ (t + 1)))) i j +
        ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) * (b.val : ZMod (2 ^ (t + 1))) := by
    intro i j
    have hred : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ t)) (ZMod (2 ^ t)) (h.1.1 i j) =
        (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ t))) i j := by
      have := congrArg (fun X : Q t ht => X.1.1 i j) hh
      simpa [redQ, redSL3, Matrix.SpecialLinearGroup.map_apply_coe] using this
    set d := h.1.1 i j - (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ (t + 1)))) i j
    have hsub0 : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ t)) (ZMod (2 ^ t)) d = 0 := by
      rw [map_sub, hred]
      have h1 : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ t)) (ZMod (2 ^ t))
          ((1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ (t + 1)))) i j) =
          (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ t))) i j := by
        by_cases hij : i = j
        · subst hij; simp only [Matrix.one_apply_eq, map_one]
        · simp only [Matrix.one_apply_ne hij, map_zero]
      rw [h1, sub_self]
    have hdvd : 2 ^ t ∣ d.val := by
      rw [← ZMod.natCast_eq_zero_iff]
      simpa [ZMod.castHom_apply, ZMod.cast_natCast (pow_dvd_pow 2 (Nat.le_succ t))] using hsub0
    obtain ⟨q, hq⟩ := hdvd
    have hqlt : q < 2 := by
      have hdlt : d.val < 2 ^ (t + 1) := d.val_lt
      rw [hq, pow_succ] at hdlt
      exact (Nat.mul_lt_mul_left (pow_pos (by decide) t)).mp hdlt
    refine ⟨⟨q, hqlt⟩, ?_⟩
    have hd_eq : d = ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) * (q : ZMod (2 ^ (t + 1))) := by
      have := congrArg (Nat.cast : ℕ → ZMod (2 ^ (t + 1))) hq
      simpa [ZMod.natCast_zmod_val] using this
    linear_combination hd_eq
  let B : Matrix (Fin 3) (Fin 3) (Fin 2) := fun i j => Classical.choose (hker i j)
  have hB : ∀ i j : Fin 3,
      h.1.1 i j = (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ (t + 1)))) i j +
        ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) * ((B i j).val : ZMod (2 ^ (t + 1))) :=
    fun i j => Classical.choose_spec (hker i j)
  have htr : ((B 0 0).val : ZMod 2) + ((B 1 1).val : ZMod 2) + ((B 2 2).val : ZMod 2) = 0 := by
    have hsq := zmod_two_pow_mul_self_eq_zero ht
    have htr_zmod : ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) *
        (((B 0 0).val : ZMod (2 ^ (t + 1))) + ((B 1 1).val : ZMod (2 ^ (t + 1))) +
         ((B 2 2).val : ZMod (2 ^ (t + 1)))) = 0 := by
      have hsub : h.1.1.det - 1 = 0 := by rw [h.1.2, sub_self]
      rw [Matrix.det_fin_three] at hsub
      simp only [hB, Matrix.one_apply] at hsub
      set P := ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1)))
      have hlin : (1 + P * ((B 0 0).val : ZMod (2 ^ (t + 1)))) *
          (1 + P * ((B 1 1).val : ZMod (2 ^ (t + 1)))) *
          (1 + P * ((B 2 2).val : ZMod (2 ^ (t + 1)))) -
          (1 + P * ((B 0 0).val : ZMod (2 ^ (t + 1)))) *
          (0 + P * ((B 1 2).val : ZMod (2 ^ (t + 1)))) *
          (0 + P * ((B 2 1).val : ZMod (2 ^ (t + 1)))) -
          (0 + P * ((B 0 1).val : ZMod (2 ^ (t + 1)))) *
          (0 + P * ((B 1 0).val : ZMod (2 ^ (t + 1)))) *
          (1 + P * ((B 2 2).val : ZMod (2 ^ (t + 1)))) +
          (0 + P * ((B 0 1).val : ZMod (2 ^ (t + 1)))) *
          (0 + P * ((B 1 2).val : ZMod (2 ^ (t + 1)))) *
          (0 + P * ((B 2 0).val : ZMod (2 ^ (t + 1)))) +
          (0 + P * ((B 0 2).val : ZMod (2 ^ (t + 1)))) *
          (0 + P * ((B 1 0).val : ZMod (2 ^ (t + 1)))) *
          (0 + P * ((B 2 1).val : ZMod (2 ^ (t + 1)))) -
          (0 + P * ((B 0 2).val : ZMod (2 ^ (t + 1)))) *
          (1 + P * ((B 1 1).val : ZMod (2 ^ (t + 1)))) *
          (0 + P * ((B 2 0).val : ZMod (2 ^ (t + 1)))) - 1 =
          P * (((B 0 0).val : ZMod (2 ^ (t + 1))) + ((B 1 1).val : ZMod (2 ^ (t + 1))) +
            ((B 2 2).val : ZMod (2 ^ (t + 1)))) := by
        have hP2 : P * P = 0 := hsq
        calc _ = P * (((B 0 0).val : ZMod (2 ^ (t + 1))) + ((B 1 1).val : ZMod (2 ^ (t + 1))) +
              ((B 2 2).val : ZMod (2 ^ (t + 1)))) +
            (P * P) * (((B 0 0).val : ZMod (2 ^ (t + 1))) * ((B 1 1).val : ZMod (2 ^ (t + 1))) +
              ((B 0 0).val : ZMod (2 ^ (t + 1))) * ((B 2 2).val : ZMod (2 ^ (t + 1))) +
              ((B 1 1).val : ZMod (2 ^ (t + 1))) * ((B 2 2).val : ZMod (2 ^ (t + 1))) -
              ((B 1 2).val : ZMod (2 ^ (t + 1))) * ((B 2 1).val : ZMod (2 ^ (t + 1))) -
              ((B 0 1).val : ZMod (2 ^ (t + 1))) * ((B 1 0).val : ZMod (2 ^ (t + 1))) -
              ((B 0 2).val : ZMod (2 ^ (t + 1))) * ((B 2 0).val : ZMod (2 ^ (t + 1)))) +
            (P * P) * P * (
              ((B 0 0).val : ZMod (2 ^ (t + 1))) * ((B 1 1).val : ZMod (2 ^ (t + 1))) *
                ((B 2 2).val : ZMod (2 ^ (t + 1))) -
              ((B 0 0).val : ZMod (2 ^ (t + 1))) * ((B 1 2).val : ZMod (2 ^ (t + 1))) *
                ((B 2 1).val : ZMod (2 ^ (t + 1))) -
              ((B 0 1).val : ZMod (2 ^ (t + 1))) * ((B 1 0).val : ZMod (2 ^ (t + 1))) *
                ((B 2 2).val : ZMod (2 ^ (t + 1))) +
              ((B 0 1).val : ZMod (2 ^ (t + 1))) * ((B 1 2).val : ZMod (2 ^ (t + 1))) *
                ((B 2 0).val : ZMod (2 ^ (t + 1))) +
              ((B 0 2).val : ZMod (2 ^ (t + 1))) * ((B 1 0).val : ZMod (2 ^ (t + 1))) *
                ((B 2 1).val : ZMod (2 ^ (t + 1))) -
              ((B 0 2).val : ZMod (2 ^ (t + 1))) * ((B 1 1).val : ZMod (2 ^ (t + 1))) *
                ((B 2 0).val : ZMod (2 ^ (t + 1)))) := by ring
          _ = P * (((B 0 0).val : ZMod (2 ^ (t + 1))) + ((B 1 1).val : ZMod (2 ^ (t + 1))) +
              ((B 2 2).val : ZMod (2 ^ (t + 1)))) := by rw [hP2]; ring
      rw [← hlin]; simpa using hsub
    have hnat : ((2 ^ t * ((B 0 0).val + (B 1 1).val + (B 2 2).val) : ℕ) :
        ZMod (2 ^ (t + 1))) = 0 := by simpa using htr_zmod
    have hdiv : 2 ^ (t + 1) ∣ 2 ^ t * ((B 0 0).val + (B 1 1).val + (B 2 2).val) :=
      (ZMod.natCast_eq_zero_iff _ _).mp hnat
    have h2d : 2 ∣ (B 0 0).val + (B 1 1).val + (B 2 2).val := by
      rw [pow_succ] at hdiv
      exact (Nat.mul_dvd_mul_iff_left (pow_pos (by decide) t)).mp hdiv
    have := (ZMod.natCast_eq_zero_iff _ 2).mpr h2d
    simpa using this
  let e : Fin 8 → Fin 2
    | 0 => B 0 1
    | 1 => B 0 2
    | 2 => B 1 2
    | 3 => B 2 1
    | 4 => B 0 0
    | 5 => B 2 2
    | 6 => B 1 0
    | 7 => B 2 0
  refine ⟨e, ?_⟩
  apply Subtype.ext; apply Subtype.ext
  rw [epsProd_mat ht]
  ext r s
  rw [hB r s]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, basisMat_sum_apply]
  congr 1
  fin_cases r <;> fin_cases s
  · rfl
  · rfl
  · rfl
  · rfl
  · -- Only `(1, 1)` remains: `2^t * (B 0 0 + B 2 2) = 2^t * B 1 1`.
    have h2div : 2 ∣ (B 0 0).val + (B 1 1).val + (B 2 2).val := by
      rw [← ZMod.natCast_eq_zero_iff]; simpa using htr
    obtain ⟨k, hk⟩ := h2div
    have hcast : ((B 0 0).val : ZMod (2 ^ (t + 1))) + ((B 1 1).val : ZMod (2 ^ (t + 1))) +
        ((B 2 2).val : ZMod (2 ^ (t + 1))) = 2 * (k : ZMod (2 ^ (t + 1))) := by
      have := congrArg (Nat.cast : ℕ → ZMod (2 ^ (t + 1))) hk
      simpa [add_assoc] using this
    have hneg := zmod_two_mul_pow_t_eq_zero t
    dsimp only [e]
    linear_combination ((2 ^ t : ℕ) : ZMod (2 ^ (t + 1))) * hcast +
      (k : ZMod (2 ^ (t + 1))) * hneg - ((B 1 1).val : ZMod (2 ^ (t + 1))) * hneg
  · rfl
  · rfl
  · rfl
  · rfl

/-- The normal-form map `normalForm t ht` is bijective for every `t ≥ 2`. -/
theorem normalForm_bijective (t : ℕ) (ht : 2 ≤ t) :
    Function.Bijective (normalForm t ht) := by
  induction t, ht using Nat.le_induction with
  | base =>
    -- `t = 2`: `Fin 1^6 × Fin 2 × Fin 2` bijects onto `Q 2 = V4Mod4`.
    have hval : ∀ p, (normalForm 2 le_rfl p).1.1 =
        match p.2.1.val, p.2.2.val with
        | 0, 0 => v0Mat
        | 1, 0 => v1Mat
        | 0, 1 => v2Mat
        | _, _ => v3Mat := by
      rintro ⟨c, a, b⟩
      have hc : ∀ i : Fin 6, (c i).val = 0 := fun i => Nat.lt_one_iff.mp (c i).isLt
      simp only [normalForm, hc, pow_zero, one_mul]
      fin_cases a <;> fin_cases b
      · simp [v0Mat_eq_one]
      · ext i j; fin_cases i <;> fin_cases j <;> simp [yGen, v2Mat] <;> decide
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [xGen, slTransvection, Matrix.transvection, v1Mat]
      · dsimp only
        rw [pow_one, pow_one]
        change (xGen 2 le_rfl).1.1 * (yGen 2 le_rfl).1.1 = v3Mat
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [xGen, yGen, slTransvection, Matrix.transvection, Matrix.mul_apply,
            Fin.sum_univ_three, Matrix.single_apply, Matrix.one_apply, v3Mat] <;> decide
    constructor
    · rintro ⟨c₁, a₁, b₁⟩ ⟨c₂, a₂, b₂⟩ heq
      have hm := congrArg (fun g : Q 2 le_rfl => g.1.1) heq
      rw [hval, hval] at hm
      have hc : c₁ = c₂ := funext fun i => Fin.ext (by
        have := (c₁ i).isLt; have := (c₂ i).isLt; omega)
      fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂
      all_goals first
        | exact Prod.ext hc rfl
        | (exfalso; dsimp only at hm; revert hm; decide)
    · rintro ⟨w, h0 | h1 | h2 | h3⟩
      · refine ⟨⟨fun _ => ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩⟩, ?_⟩
        apply Subtype.ext; apply Subtype.ext
        rw [hval]; simpa [redSL3] using h0.symm
      · refine ⟨⟨fun _ => ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩⟩, ?_⟩
        apply Subtype.ext; apply Subtype.ext
        rw [hval]; simpa [redSL3] using h1.symm
      · refine ⟨⟨fun _ => ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩⟩, ?_⟩
        apply Subtype.ext; apply Subtype.ext
        rw [hval]; simpa [redSL3] using h2.symm
      · refine ⟨⟨fun _ => ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩⟩, ?_⟩
        apply Subtype.ext; apply Subtype.ext
        rw [hval]; simpa [redSL3] using h3.symm
  | succ t ht ih =>
    have ht1 : 2 ≤ t + 1 := Nat.le_succ_of_le ht
    -- Split any level-`(t+1)` tuple into level-`t` base + top-layer bits `e : Fin 8 → Fin 2`.
    have hsplit_nf : ∀ (c : Fin 6 → Fin (2 ^ (t + 1 - 2)))
        (a b : Fin (2 ^ (t + 1 - 1))),
        let c0 : Fin 6 → Fin (2 ^ (t - 2)) := fun i => ⟨(c i).val % 2 ^ (t - 2), Nat.mod_lt _ (pow_pos (by decide) _)⟩
        let a0 : Fin (2 ^ (t - 1)) := ⟨a.val % 2 ^ (t - 1), Nat.mod_lt _ (pow_pos (by decide) _)⟩
        let b0 : Fin (2 ^ (t - 1)) := ⟨b.val % 2 ^ (t - 1), Nat.mod_lt _ (pow_pos (by decide) _)⟩
        let e : Fin 8 → Fin 2 := fun j =>
          match j with
          | 0 => ⟨(c 0).val / 2 ^ (t - 2), div_pow_lt_two (by omega) (c 0).isLt⟩
          | 1 => ⟨(c 1).val / 2 ^ (t - 2), div_pow_lt_two (by omega) (c 1).isLt⟩
          | 2 => ⟨(c 2).val / 2 ^ (t - 2), div_pow_lt_two (by omega) (c 2).isLt⟩
          | 3 => ⟨(c 3).val / 2 ^ (t - 2), div_pow_lt_two (by omega) (c 3).isLt⟩
          | 4 => ⟨(c 4).val / 2 ^ (t - 2), div_pow_lt_two (by omega) (c 4).isLt⟩
          | 5 => ⟨(c 5).val / 2 ^ (t - 2), div_pow_lt_two (by omega) (c 5).isLt⟩
          | 6 => ⟨a.val / 2 ^ (t - 1), div_pow_lt_two (by omega) a.isLt⟩
          | 7 => ⟨b.val / 2 ^ (t - 1), div_pow_lt_two (by omega) b.isLt⟩
        normalForm (t + 1) ht1 (c, a, b) =
          (zGen (t + 1) ht1 0 ^ (c0 0).val *
           zGen (t + 1) ht1 1 ^ (c0 1).val *
           zGen (t + 1) ht1 2 ^ (c0 2).val *
           zGen (t + 1) ht1 3 ^ (c0 3).val *
           zGen (t + 1) ht1 4 ^ (c0 4).val *
           zGen (t + 1) ht1 5 ^ (c0 5).val *
           xGen (t + 1) ht1 ^ a0.val *
           yGen (t + 1) ht1 ^ b0.val) * epsProd t ht e := by
      intro c a b c0 a0 b0 e
      have hdiv_z : ∀ i : Fin 6, (c i).val = (c0 i).val + 2 ^ (t - 2) * ((c i).val / 2 ^ (t - 2)) :=
        fun i => (Nat.mod_add_div (c i).val (2 ^ (t - 2))).symm
      have hdiv_a : a.val = a0.val + 2 ^ (t - 1) * (a.val / 2 ^ (t - 1)) :=
        (Nat.mod_add_div a.val (2 ^ (t - 1))).symm
      have hdiv_b : b.val = b0.val + 2 ^ (t - 1) * (b.val / 2 ^ (t - 1)) :=
        (Nat.mod_add_div b.val (2 ^ (t - 1))).symm
      have hpow_z : ∀ i : Fin 6, zGen (t + 1) ht1 i ^ (c i).val =
          zGen (t + 1) ht1 i ^ (c0 i).val *
            (zGen (t + 1) ht1 i ^ (2 ^ (t - 2))) ^ ((c i).val / 2 ^ (t - 2)) := by
        intro i; conv_lhs => rw [hdiv_z i, pow_add, pow_mul]
      have hpow_a : xGen (t + 1) ht1 ^ a.val =
          xGen (t + 1) ht1 ^ a0.val *
            (xGen (t + 1) ht1 ^ (2 ^ (t - 1))) ^ (a.val / 2 ^ (t - 1)) := by
        conv_lhs => rw [hdiv_a, pow_add, pow_mul]
      have hpow_b : yGen (t + 1) ht1 ^ b.val =
          yGen (t + 1) ht1 ^ b0.val *
            (yGen (t + 1) ht1 ^ (2 ^ (t - 1))) ^ (b.val / 2 ^ (t - 1)) := by
        conv_lhs => rw [hdiv_b, pow_add, pow_mul]
      have hcent : ∀ (j : Fin 8) (k : ℕ) (g : Q (t + 1) ht1),
          g * topGen t ht j ^ k = topGen t ht j ^ k * g :=
        fun j k g => Commute.pow_right (topGen_comm ht j g) k
      dsimp only [normalForm, epsProd]
      rw [hpow_z 0, hpow_z 1, hpow_z 2, hpow_z 3, hpow_z 4, hpow_z 5, hpow_a, hpow_b]
      change (zGen (t + 1) ht1 0 ^ (c0 0).val * topGen t ht 0 ^ (e 0).val) *
        (zGen (t + 1) ht1 1 ^ (c0 1).val * topGen t ht 1 ^ (e 1).val) *
        (zGen (t + 1) ht1 2 ^ (c0 2).val * topGen t ht 2 ^ (e 2).val) *
        (zGen (t + 1) ht1 3 ^ (c0 3).val * topGen t ht 3 ^ (e 3).val) *
        (zGen (t + 1) ht1 4 ^ (c0 4).val * topGen t ht 4 ^ (e 4).val) *
        (zGen (t + 1) ht1 5 ^ (c0 5).val * topGen t ht 5 ^ (e 5).val) *
        (xGen (t + 1) ht1 ^ a0.val * topGen t ht 6 ^ (e 6).val) *
        (yGen (t + 1) ht1 ^ b0.val * topGen t ht 7 ^ (e 7).val) = _
      have hcomm_prod : ∀ {p₁ p₂ q₁ q₂ : Q (t + 1) ht1},
          (∀ x, x * p₂ = p₂ * x) → (p₁ * p₂) * (q₁ * q₂) = (p₁ * q₁) * (p₂ * q₂) := by
        intro p₁ p₂ q₁ q₂ hp₂
        calc (p₁ * p₂) * (q₁ * q₂) = p₁ * (p₂ * q₁) * q₂ := by group
          _ = p₁ * (q₁ * p₂) * q₂ := by rw [← hp₂ q₁]
          _ = (p₁ * q₁) * (p₂ * q₂) := by group
      have hc0 : ∀ x, x * topGen t ht 0 ^ (e 0).val = topGen t ht 0 ^ (e 0).val * x := hcent 0 _
      have hc1 : ∀ x, x * (topGen t ht 0 ^ (e 0).val * topGen t ht 1 ^ (e 1).val) =
          (topGen t ht 0 ^ (e 0).val * topGen t ht 1 ^ (e 1).val) * x := fun x =>
        Commute.mul_right (hc0 x) (hcent 1 _ x)
      have hc2 : ∀ x, x * (topGen t ht 0 ^ (e 0).val * topGen t ht 1 ^ (e 1).val *
          topGen t ht 2 ^ (e 2).val) = _ := fun x => Commute.mul_right (hc1 x) (hcent 2 _ x)
      have hc3 : ∀ x, x * (topGen t ht 0 ^ (e 0).val * topGen t ht 1 ^ (e 1).val *
          topGen t ht 2 ^ (e 2).val * topGen t ht 3 ^ (e 3).val) = _ :=
        fun x => Commute.mul_right (hc2 x) (hcent 3 _ x)
      have hc4 : ∀ x, x * (topGen t ht 0 ^ (e 0).val * topGen t ht 1 ^ (e 1).val *
          topGen t ht 2 ^ (e 2).val * topGen t ht 3 ^ (e 3).val *
          topGen t ht 4 ^ (e 4).val) = _ := fun x => Commute.mul_right (hc3 x) (hcent 4 _ x)
      have hc5 : ∀ x, x * (topGen t ht 0 ^ (e 0).val * topGen t ht 1 ^ (e 1).val *
          topGen t ht 2 ^ (e 2).val * topGen t ht 3 ^ (e 3).val *
          topGen t ht 4 ^ (e 4).val * topGen t ht 5 ^ (e 5).val) = _ :=
        fun x => Commute.mul_right (hc4 x) (hcent 5 _ x)
      have hc6 : ∀ x, x * (topGen t ht 0 ^ (e 0).val * topGen t ht 1 ^ (e 1).val *
          topGen t ht 2 ^ (e 2).val * topGen t ht 3 ^ (e 3).val *
          topGen t ht 4 ^ (e 4).val * topGen t ht 5 ^ (e 5).val *
          topGen t ht 6 ^ (e 6).val) = _ := fun x => Commute.mul_right (hc5 x) (hcent 6 _ x)
      rw [hcomm_prod hc0, hcomm_prod hc1, hcomm_prod hc2, hcomm_prod hc3, hcomm_prod hc4,
        hcomm_prod hc5, hcomm_prod hc6]
    -- Now prove injectivity and surjectivity of `normalForm (t + 1)`.
    constructor
    · rintro ⟨c₁, a₁, b₁⟩ ⟨c₂, a₂, b₂⟩ heq
      -- Reduce mod `2^t` to equate the low parts `(c0, a0, b0)`.
      have hlow : ∀ (c : Fin 6 → Fin (2 ^ (t + 1 - 2))) (a b : Fin (2 ^ (t + 1 - 1))),
          redQ ht (Nat.le_succ t) (normalForm (t + 1) ht1 (c, a, b)) =
          normalForm t ht
            (fun i => ⟨(c i).val % 2 ^ (t - 2), Nat.mod_lt _ (pow_pos (by decide) _)⟩,
             ⟨a.val % 2 ^ (t - 1), Nat.mod_lt _ (pow_pos (by decide) _)⟩,
             ⟨b.val % 2 ^ (t - 1), Nat.mod_lt _ (pow_pos (by decide) _)⟩) := by
        intro c a b
        rw [hsplit_nf c a b, map_mul]
        have heps1 : ∀ e, redQ ht (Nat.le_succ t) (epsProd t ht e) = 1 := fun e => by
          simp only [epsProd, map_mul, map_pow, topGen_ker, one_pow, mul_one]
        rw [heps1, mul_one]
        simp only [normalForm, map_mul, map_pow, redQ_zGen, redQ_xGen, redQ_yGen]
      have hred_eq := congrArg (redQ ht (Nat.le_succ t)) heq
      rw [hlow, hlow] at hred_eq
      have hbase_eq := ih.1 hred_eq
      have hc0 : ∀ i : Fin 6, (c₁ i).val % 2 ^ (t - 2) = (c₂ i).val % 2 ^ (t - 2) := fun i =>
        congrArg Fin.val (congrFun (congrArg Prod.fst hbase_eq) i)
      have ha0 : a₁.val % 2 ^ (t - 1) = a₂.val % 2 ^ (t - 1) :=
        congrArg Fin.val (congrArg (fun p => p.2.1) hbase_eq)
      have hb0 : b₁.val % 2 ^ (t - 1) = b₂.val % 2 ^ (t - 1) :=
        congrArg Fin.val (congrArg (fun p => p.2.2) hbase_eq)
      -- Cancel the common base factor in `Q (t + 1)` to equate `epsProd e₁ = epsProd e₂`.
      rw [hsplit_nf c₁ a₁ b₁, hsplit_nf c₂ a₂ b₂] at heq
      simp only [hc0, ha0, hb0] at heq
      have he_eq := epsProd_inj ht (mul_left_cancel heq)
      have hdiv_z : ∀ i : Fin 6, (c₁ i).val / 2 ^ (t - 2) = (c₂ i).val / 2 ^ (t - 2) := fun i => by
        fin_cases i
        · exact congrArg Fin.val (congrFun he_eq 0)
        · exact congrArg Fin.val (congrFun he_eq 1)
        · exact congrArg Fin.val (congrFun he_eq 2)
        · exact congrArg Fin.val (congrFun he_eq 3)
        · exact congrArg Fin.val (congrFun he_eq 4)
        · exact congrArg Fin.val (congrFun he_eq 5)
      have hdiv_a : a₁.val / 2 ^ (t - 1) = a₂.val / 2 ^ (t - 1) :=
        congrArg Fin.val (congrFun he_eq 6)
      have hdiv_b : b₁.val / 2 ^ (t - 1) = b₂.val / 2 ^ (t - 1) :=
        congrArg Fin.val (congrFun he_eq 7)
      refine Prod.ext (funext fun i => Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
      · rw [← Nat.mod_add_div (c₁ i).val (2 ^ (t - 2)), ← Nat.mod_add_div (c₂ i).val (2 ^ (t - 2)),
          hc0 i, hdiv_z i]
      · rw [← Nat.mod_add_div a₁.val (2 ^ (t - 1)), ← Nat.mod_add_div a₂.val (2 ^ (t - 1)),
          ha0, hdiv_a]
      · rw [← Nat.mod_add_div b₁.val (2 ^ (t - 1)), ← Nat.mod_add_div b₂.val (2 ^ (t - 1)),
          hb0, hdiv_b]
    · intro g
      obtain ⟨⟨c0, a0, b0⟩, hbase⟩ := ih.2 (redQ ht (Nat.le_succ t) g)
      let base : Q (t + 1) ht1 :=
        zGen (t + 1) ht1 0 ^ (c0 0).val *
        zGen (t + 1) ht1 1 ^ (c0 1).val *
        zGen (t + 1) ht1 2 ^ (c0 2).val *
        zGen (t + 1) ht1 3 ^ (c0 3).val *
        zGen (t + 1) ht1 4 ^ (c0 4).val *
        zGen (t + 1) ht1 5 ^ (c0 5).val *
        xGen (t + 1) ht1 ^ a0.val *
        yGen (t + 1) ht1 ^ b0.val
      have hred_base : redQ ht (Nat.le_succ t) base = redQ ht (Nat.le_succ t) g := by
        rw [← hbase]
        simp only [base, normalForm, map_mul, map_pow, redQ_zGen, redQ_xGen, redQ_yGen]
      have hker : redQ ht (Nat.le_succ t) (base⁻¹ * g) = 1 := by
        rw [map_mul, map_inv, hred_base, inv_mul_cancel]
      obtain ⟨e, he⟩ := epsProd_surj ht (base⁻¹ * g) hker
      have hadd_lt : ∀ {m k n : ℕ} (bit : Fin 2), k + 1 = n → m < 2 ^ k →
          m + 2 ^ k * bit.val < 2 ^ n := by
        intro m k n bit hkn hm
        rw [← hkn, pow_succ]
        fin_cases bit <;> simp <;> omega
      let c : Fin 6 → Fin (2 ^ (t + 1 - 2)) := fun i =>
        ⟨(c0 i).val + 2 ^ (t - 2) * (e i.castSucc.castSucc).val,
          hadd_lt (e i.castSucc.castSucc) (by omega) (c0 i).isLt⟩
      let a : Fin (2 ^ (t + 1 - 1)) :=
        ⟨a0.val + 2 ^ (t - 1) * (e 6).val, hadd_lt (e 6) (by omega) a0.isLt⟩
      let b : Fin (2 ^ (t + 1 - 1)) :=
        ⟨b0.val + 2 ^ (t - 1) * (e 7).val, hadd_lt (e 7) (by omega) b0.isLt⟩
      refine ⟨(c, a, b), ?_⟩
      rw [hsplit_nf c a b]
      have hc_mod : ∀ i : Fin 6, (c i).val % 2 ^ (t - 2) = (c0 i).val := fun i => by
        dsimp only [c]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (c0 i).isLt]
      have hc_div : ∀ i : Fin 6, (c i).val / 2 ^ (t - 2) = (e i.castSucc.castSucc).val := fun i => by
        dsimp only [c]
        rw [Nat.add_mul_div_left _ _ (pow_pos (by decide) _), Nat.div_eq_of_lt (c0 i).isLt, zero_add]
      have ha_mod : a.val % 2 ^ (t - 1) = a0.val := by
        dsimp only [a]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a0.isLt]
      have ha_div : a.val / 2 ^ (t - 1) = (e 6).val := by
        dsimp only [a]
        rw [Nat.add_mul_div_left _ _ (pow_pos (by decide) _), Nat.div_eq_of_lt a0.isLt, zero_add]
      have hb_mod : b.val % 2 ^ (t - 1) = b0.val := by
        dsimp only [b]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b0.isLt]
      have hb_div : b.val / 2 ^ (t - 1) = (e 7).val := by
        dsimp only [b]
        rw [Nat.add_mul_div_left _ _ (pow_pos (by decide) _), Nat.div_eq_of_lt b0.isLt, zero_add]
      have he_eq : (fun j : Fin 8 => match j with
          | 0 => ⟨(c 0).val / 2 ^ (t - 2), div_pow_lt_two (by omega) (c 0).isLt⟩
          | 1 => ⟨(c 1).val / 2 ^ (t - 2), div_pow_lt_two (by omega) (c 1).isLt⟩
          | 2 => ⟨(c 2).val / 2 ^ (t - 2), div_pow_lt_two (by omega) (c 2).isLt⟩
          | 3 => ⟨(c 3).val / 2 ^ (t - 2), div_pow_lt_two (by omega) (c 3).isLt⟩
          | 4 => ⟨(c 4).val / 2 ^ (t - 2), div_pow_lt_two (by omega) (c 4).isLt⟩
          | 5 => ⟨(c 5).val / 2 ^ (t - 2), div_pow_lt_two (by omega) (c 5).isLt⟩
          | 6 => ⟨a.val / 2 ^ (t - 1), div_pow_lt_two (by omega) a.isLt⟩
          | 7 => ⟨b.val / 2 ^ (t - 1), div_pow_lt_two (by omega) b.isLt⟩) = e := by
        funext j; fin_cases j
        · exact Fin.ext (hc_div 0)
        · exact Fin.ext (hc_div 1)
        · exact Fin.ext (hc_div 2)
        · exact Fin.ext (hc_div 3)
        · exact Fin.ext (hc_div 4)
        · exact Fin.ext (hc_div 5)
        · exact Fin.ext ha_div
        · exact Fin.ext hb_div
      simp only [hc_mod, ha_mod, hb_mod]
      change base * epsProd t ht _ = g
      rw [he_eq, he, mul_inv_cancel_left]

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
  have hmod_z : ∀ i : Fin 6,
      zGen r hr i ^ (c i).val = zGen r hr i ^ ((c i).val % 2 ^ (r - 2)) := by
    intro i
    conv_lhs => rw [← Nat.mod_add_div (c i).val (2 ^ (r - 2)), pow_add, pow_mul,
      zGen_pow_eq_one r hr i, one_pow, mul_one]
  have hmod_x : xGen r hr ^ a.val = xGen r hr ^ (a.val % 2 ^ (r - 1)) := by
    conv_lhs => rw [← Nat.mod_add_div a.val (2 ^ (r - 1)), pow_add, pow_mul,
      xGen_pow_eq_one r hr, one_pow, mul_one]
  have hmod_y : yGen r hr ^ b.val = yGen r hr ^ (b.val % 2 ^ (r - 1)) := by
    conv_lhs => rw [← Nat.mod_add_div b.val (2 ^ (r - 1)), pow_add, pow_mul,
      yGen_pow_eq_one r hr, one_pow, mul_one]
  have hnf_red : redQ hr hrt (normalForm t (hr.trans hrt) (c, a, b)) =
      normalForm r hr
        (fun i => ⟨(c i).val % 2 ^ (r - 2), Nat.mod_lt _ (pow_pos (by decide) _)⟩,
         ⟨a.val % 2 ^ (r - 1), Nat.mod_lt _ (pow_pos (by decide) _)⟩,
         ⟨b.val % 2 ^ (r - 1), Nat.mod_lt _ (pow_pos (by decide) _)⟩) := by
    simp only [normalForm, map_mul, map_pow, redQ_zGen, redQ_xGen, redQ_yGen, hmod_z, hmod_x, hmod_y]
  have hnf_one : (1 : Q r hr) = normalForm r hr
      (fun _ => ⟨0, pow_pos (by decide) _⟩, ⟨0, pow_pos (by decide) _⟩, ⟨0, pow_pos (by decide) _⟩) := by
    simp [normalForm]
  rw [hnf_red, hnf_one] at h1
  have heq := (normalForm_bijective r hr).1 h1
  refine ⟨fun i => Nat.dvd_of_mod_eq_zero (congrArg Fin.val (congrFun (congrArg Prod.fst heq) i)),
    Nat.dvd_of_mod_eq_zero (congrArg Fin.val (congrArg (fun p => p.2.1) heq)),
    Nat.dvd_of_mod_eq_zero (congrArg Fin.val (congrArg (fun p => p.2.2) heq))⟩

/-- General commutator congruence bound in `Q t`: if `g ≡ 1 mod 2^p` and `h ≡ 1 mod 2^q`
(`p, q ≥ 1`, `r = min t (p + q) ≥ 2`), then `redQ r t _ _ (g * h * g⁻¹ * h⁻¹) = 1`. -/
theorem commutator_mem_ker_redQ {t p q r : ℕ} (ht : 2 ≤ t) (hr : 2 ≤ r) (hrt : r ≤ t)
    (hrpq : r ≤ p + q) (g h : Q t ht)
    (hg : ∀ i j : Fin 3, (2 ^ p : ℕ) ∣ (g.1.1 i j - (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ t))) i j).val)
    (hh : ∀ i j : Fin 3, (2 ^ q : ℕ) ∣ (h.1.1 i j - (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ t))) i j).val) :
    redQ hr hrt (g * h * g⁻¹ * h⁻¹) = 1 := by
  have hgh : ∀ i j : Fin 3,
      ZMod.castHom (pow_dvd_pow 2 hrt) (ZMod (2 ^ r)) ((g.1.1 * h.1.1 - h.1.1 * g.1.1) i j) = 0 := by
    intro i j
    have hA : ∀ a b : Fin 3, ∃ c : ZMod (2 ^ t),
        g.1.1 a b = (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ t))) a b + ((2 ^ p : ℕ) : ZMod (2 ^ t)) * c := by
      intro a b
      obtain ⟨k, hk⟩ := hg a b
      refine ⟨(k : ZMod (2 ^ t)), ?_⟩
      have hd := congrArg (Nat.cast : ℕ → ZMod (2 ^ t)) hk
      simp only [ZMod.natCast_zmod_val, Nat.cast_mul] at hd
      linear_combination hd
    have hB : ∀ a b : Fin 3, ∃ c : ZMod (2 ^ t),
        h.1.1 a b = (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ t))) a b + ((2 ^ q : ℕ) : ZMod (2 ^ t)) * c := by
      intro a b
      obtain ⟨k, hk⟩ := hh a b
      refine ⟨(k : ZMod (2 ^ t)), ?_⟩
      have hd := congrArg (Nat.cast : ℕ → ZMod (2 ^ t)) hk
      simp only [ZMod.natCast_zmod_val, Nat.cast_mul] at hd
      linear_combination hd
    let A : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ t)) := fun a b => Classical.choose (hA a b)
    let B : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ t)) := fun a b => Classical.choose (hB a b)
    have hgA : g.1.1 = 1 + ((2 ^ p : ℕ) : ZMod (2 ^ t)) • A := by
      ext a b
      rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact Classical.choose_spec (hA a b)
    have hhB : h.1.1 = 1 + ((2 ^ q : ℕ) : ZMod (2 ^ t)) • B := by
      ext a b
      rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact Classical.choose_spec (hB a b)
    have hcomm_mat : g.1.1 * h.1.1 - h.1.1 * g.1.1 =
        ((2 ^ (p + q) : ℕ) : ZMod (2 ^ t)) • (A * B - B * A) := by
      rw [hgA, hhB, pow_add]
      simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm, Nat.cast_mul, smul_sub]
      rw [mul_comm ((2 ^ q : ℕ) : ZMod (2 ^ t)) ((2 ^ p : ℕ) : ZMod (2 ^ t))]
      abel
    rw [hcomm_mat, Matrix.smul_apply, smul_eq_mul, map_mul, map_natCast]
    have h0 : ((2 ^ (p + q) : ℕ) : ZMod (2 ^ r)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow 2 hrpq)
    rw [h0, zero_mul]
  have hcomm_red : redQ hr hrt (g * h) = redQ hr hrt (h * g) := by
    apply Subtype.ext; apply Subtype.ext; ext i j
    have h := hgh i j
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at h
    exact h
  calc redQ hr hrt (g * h * g⁻¹ * h⁻¹)
      = redQ hr hrt (g * h) * (redQ hr hrt g)⁻¹ * (redQ hr hrt h)⁻¹ := by simp [map_mul, map_inv]
    _ = redQ hr hrt (h * g) * (redQ hr hrt g)⁻¹ * (redQ hr hrt h)⁻¹ := by rw [hcomm_red]
    _ = 1 := by rw [map_mul]; group

end H0Units.QLevel
