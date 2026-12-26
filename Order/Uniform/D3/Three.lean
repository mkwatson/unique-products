/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Uniform.D3.Statement
public import Order.Uniform.D3.ThreeData
import Mathlib.Tactic.Ring

/-!
# Non-Diffuseness of `SL₁¹(𝒪_{D₃})` at `p = 3` (Theorem 6)

Using the kernel-checked Newton certificate in `Order/Uniform/D3/ThreeData.lean` (`r = 12`, `s = 25`,
`L = 13630935`, `M = 8842228`, `dropIdx = 2`) and the Teichmüller `13`-th root of unity
`ω ∈ ℤ₃[w] / (w³ - w + 1)`, we prove `¬ Collision.Diffuse (SL1D3GammaK 3 1 (-1) σ 1)` for every
Frobenius lift `σ`.
-/

@[expose] public section

namespace Collision.D3.Proof

private theorem mod3_cert_checks :
    ((⟨0, 1, 0⟩ : CubicRing (ZMod (3 ^ 1)) 1 (-1)) ^ 3 = ⟨2, 1, 0⟩) ∧
    ((⟨2, 1, 0⟩ : CubicRing (ZMod (3 ^ 1)) 1 (-1)) ^ 2 = ⟨1, 1, 1⟩) ∧
    ((3 * (⟨2, 1, 0⟩ : CubicRing (ZMod (3 ^ 1)) 1 (-1)) ^ 2 + CubicRing.ofBase (-1)) *
      ⟨2, 0, 0⟩ - 1 = 0) ∧
    (((2 : ZMod (3 ^ 1)) * 1 - 1 * (1 - 1)) ≠ 0) ∧
    ((⟨0, 0, 1⟩ : CubicRing (ZMod (3 ^ 1)) 1 (-1)) ^ 13 - 1 = 0) ∧
    ((13 : CubicRing (ZMod (3 ^ 1)) 1 (-1)) *
      (⟨0, 0, 1⟩ : CubicRing (ZMod (3 ^ 1)) 1 (-1)) ^ 12 * ⟨0, 0, 1⟩ - 1 = 0) ∧
    ((((⟨0, 0, 1⟩ : CubicRing (ZMod (3 ^ 1)) 1 (-1)) +
      (⟨1, 1, 1⟩ : CubicRing (ZMod (3 ^ 1)) 1 (-1)) +
      (⟨1, 1, 1⟩ : CubicRing (ZMod (3 ^ 1)) 1 (-1)) ^ 3).a₀) ≠ 0) ∧
    (ThreeCert.P.σw.toCubic (3 ^ 1) 1 (-1) = ⟨2, 1, 0⟩) ∧
    (ThreeCert.omNat.toCubic (3 ^ 1) 1 (-1) = ⟨0, 0, 1⟩) ∧
    (ThreeCert.invSigP.toCubic (3 ^ 1) 1 (-1) = ⟨2, 0, 0⟩) := by
  decide

private theorem zmod_cast_three :
    ((847288609442 : ℕ) : ZMod (3 ^ 25)) = -(1 : ZMod (3 ^ 25)) ∧
    ((1 : ℕ) : ZMod (3 ^ 25)) = -((-1 : ZMod (3 ^ 25))) ∧
    ((847288609442 : ℕ) : ZMod (3 ^ 25)) = (-1 : ZMod (3 ^ 25)) ∧
    ((ThreeCert.nc0R1 : ℕ) : ZMod (3 ^ 13)) = -(1 : ZMod (3 ^ 13)) ∧
    ((ThreeCert.nc1R1 : ℕ) : ZMod (3 ^ 13)) = -((-1 : ZMod (3 ^ 13))) := by
  decide

/-- **Theorem 6 (Non-diffuseness of `SL₁¹(𝒪_{D₃})` at `p = 3`).** -/
theorem sl1D3GammaK_three_not_diffuse [Fact (Nat.Prime 3)]
    (σ : CubicPadicInt 3 1 (-1) ≃+* CubicPadicInt 3 1 (-1))
    (hσ : IsFrobeniusLift 3 1 (-1) σ) :
    ¬ Collision.Diffuse (SL1D3GammaK 3 1 (-1) σ 1) := by
  have h₀ : PadicInt.toZModPow 1 (1 : ℤ_[3]) = 1 := by simp
  have h₁ : PadicInt.toZModPow 1 (-1 : ℤ_[3]) = -1 := by simp
  have hgen_cast :
      cubicRingCast h₀ h₁ (cubicToZModPow 3 1 (-1) 1 (CubicRing.gen)) = ⟨0, 1, 0⟩ := by
    refine CubicRing.ext ?_ ?_ ?_ <;> simp [cubicRingCast, cubicToZModPow, CubicRing.map,
      CubicRing.gen]
  have hσw_cast1 :
      cubicRingCast h₀ h₁ (cubicToZModPow 3 1 (-1) 1 (σ CubicRing.gen)) = ⟨2, 1, 0⟩ := by
    rw [hσ.2.2, map_pow, map_pow, hgen_cast, mod3_cert_checks.1]
  have hσw2_cast1 :
      cubicRingCast h₀ h₁ (cubicToZModPow 3 1 (-1) 1 (σ (CubicRing.gen ^ 2))) = ⟨1, 1, 1⟩ := by
    rw [map_pow, map_pow, map_pow, hσw_cast1, mod3_cert_checks.2.1]
  have hto_cast1 : ∀ x : CubNat,
      cubicRingCast h₀ h₁ (cubicToZModPow 3 1 (-1) 1 (x.toPadic (p := 3) (c₀ := 1) (c₁ := -1))) =
        x.toCubic (3 ^ 1) 1 (-1) := by
    intro x; refine CubicRing.ext ?_ ?_ ?_ <;>
      simp [cubicRingCast, cubicToZModPow, CubicRing.map, CubNat.toPadic, CubNat.toCubic]
  have hfix : ∀ z : CubicPadicInt 3 1 (-1), σ z = z → z = CubicRing.ofBase z.a₀ := by
    refine sigma_fixed_eq_ofBase_a01 σ hσ.1 ?_
    rw [padicInt_isUnit_iff_toZModPow_one_ne_zero]
    have ha0 : PadicInt.toZModPow 1 (σ CubicRing.gen).a₀ = 2 :=
      congrArg (CubicRing.a₀ (c₀ := (1 : ZMod (3 ^ 1))) (c₁ := -1)) hσw_cast1
    have ha1 : PadicInt.toZModPow 1 (σ CubicRing.gen).a₁ = 1 :=
      congrArg (CubicRing.a₁ (c₀ := (1 : ZMod (3 ^ 1))) (c₁ := -1)) hσw_cast1
    have hb0 : PadicInt.toZModPow 1 (σ (CubicRing.gen ^ 2)).a₀ = 1 :=
      congrArg (CubicRing.a₀ (c₀ := (1 : ZMod (3 ^ 1))) (c₁ := -1)) hσw2_cast1
    have hb1 : PadicInt.toZModPow 1 (σ (CubicRing.gen ^ 2)).a₁ = 1 :=
      congrArg (CubicRing.a₁ (c₀ := (1 : ZMod (3 ^ 1))) (c₁ := -1)) hσw2_cast1
    simp only [map_sub, map_mul, map_one, ha0, ha1, hb0, hb1]
    exact mod3_cert_checks.2.2.2.1
  -- Identify `σ(w)` and `σ(w²)` mod `3^25`
  have hσw_root : (σ CubicRing.gen) ^ 3 + CubicRing.ofBase (-1 : ℤ_[3]) * σ CubicRing.gen +
      CubicRing.ofBase (1 : ℤ_[3]) = 0 := by
    have hw : (CubicRing.gen : CubicPadicInt 3 1 (-1)) ^ 3 +
        CubicRing.ofBase (-1) * CubicRing.gen + CubicRing.ofBase 1 = 0 := by
      refine CubicRing.ext ?_ ?_ ?_ <;>
        simp [CubicRing.gen, CubicRing.ofBase, pow_succ]
    have h := congrArg σ hw
    simpa [map_add, map_mul, map_pow, hσ.1, map_zero] using h
  have hnc0_s : ((847288609442 : ℕ) : ZMod (3 ^ 25)) = -PadicInt.toZModPow 25 (1 : ℤ_[3]) := by
    simpa using zmod_cast_three.1
  have hnc1_s : ((1 : ℕ) : ZMod (3 ^ 25)) = -PadicInt.toZModPow 25 (-1 : ℤ_[3]) := by
    simp
  have hc1_s : ((847288609442 : ℕ) : ZMod (3 ^ 25)) = PadicInt.toZModPow 25 (-1 : ℤ_[3]) := by
    simpa using zmod_cast_three.2.2.1
  have hσw_approx := cubicDvd_of_cubNat_cubic_root (p := 3) (c₀ := 1) (c₁ := -1) (s := 25)
    ThreeCert.P.σw hnc0_s hnc1_s (by simp) hc1_s ThreeCert.hsig_root
  have hσw_mod1 : CubicDvd 1 (σ CubicRing.gen - ThreeCert.P.σw.toPadic) := by
    apply cubicDvd_one_of_cast h₀ h₁
    rw [map_sub, map_sub, hσw_cast1, hto_cast1, mod3_cert_checks.2.2.2.2.2.2.2.1, sub_self]
  have hσw_inv1 : CubicDvd 1 ((3 * (σ CubicRing.gen) ^ 2 + CubicRing.ofBase (-1)) *
      ThreeCert.invSigP.toPadic - 1) := by
    apply cubicDvd_one_of_cast h₀ h₁
    have hof1 : cubicRingCast h₀ h₁ (cubicToZModPow 3 1 (-1) 1 (CubicRing.ofBase (-1))) =
        CubicRing.ofBase (-1) := by
      refine CubicRing.ext ?_ ?_ ?_ <;> simp [cubicRingCast, cubicToZModPow, CubicRing.map,
        CubicRing.ofBase]
    simp only [map_sub, map_mul, map_add, map_pow, map_ofNat, map_one, hσw_cast1, hof1,
      hto_cast1, mod3_cert_checks.2.2.2.2.2.2.2.2.2]
    exact mod3_cert_checks.2.2.1
  have hσw : cubicToZModPow 3 1 (-1) 25 (σ CubicRing.gen) =
      ThreeCert.P.σw.toCubic (3 ^ 25) (PadicInt.toZModPow 25 1) (PadicInt.toZModPow 25 (-1)) :=
    cubicToZModPow_eq_of_cubicDvd _ _
      (cubicDvd_of_cubic_root_mod_pow _ _ _ hσw_root hσw_approx hσw_mod1 hσw_inv1)
  have hσw2 : cubicToZModPow 3 1 (-1) 25 (σ (CubicRing.gen ^ 2)) =
      ThreeCert.P.σw2.toCubic (3 ^ 25) (PadicInt.toZModPow 25 1) (PadicInt.toZModPow 25 (-1)) := by
    rw [map_pow, map_pow, pow_two, hσw]
    have h := CubNat.eqMod_sound (3 ^ 25) (PadicInt.toZModPow 25 1) (PadicInt.toZModPow 25 (-1))
      _ _ ThreeCert.hsig2_sq
    simpa only [CubNat.mul_toCubic hnc0_s hnc1_s] using h
  -- Construct the Teichmüller 13th root of unity `ω`
  let ω₀ : CubicPadicInt 3 1 (-1) := ⟨0, 0, 1⟩
  have hω₀_cast : cubicRingCast h₀ h₁ (cubicToZModPow 3 1 (-1) 1 ω₀) = ⟨0, 0, 1⟩ := by
    refine CubicRing.ext ?_ ?_ ?_ <;> simp [ω₀, cubicRingCast, cubicToZModPow, CubicRing.map]
  obtain ⟨ω_val, ⟨hω13, hω_mod1⟩, _⟩ := existsUnique_root_of_unity_cubic (N := 13) ω₀ ω₀
    (cubicDvd_one_of_cast h₀ h₁ (by
      simp only [map_sub, map_pow, map_one, hω₀_cast]; exact mod3_cert_checks.2.2.2.2.1))
    (cubicDvd_one_of_cast h₀ h₁ (by
      simp only [map_sub, map_mul, map_pow, map_natCast, map_one, hω₀_cast]
      exact mod3_cert_checks.2.2.2.2.2.1))
  let ω : (CubicPadicInt 3 1 (-1))ˣ := unitOfPowEqOne (by omega) hω13
  have hσω : σ ω_val = ω_val ^ 3 := by
    refine frobeniusLift_teichmuller_eq_pow σ hσ ω_val (ω_val ^ 3) hω13 ?_
    rw [cubicDvd_iff_exists_smul]
    refine ⟨4, ?_⟩
    have hpow : (ω_val ^ 3) ^ 12 * ω_val ^ 3 = 1 := by
      rw [← pow_succ, ← pow_mul, mul_comm 3 13, pow_mul, hω13, one_pow]
    rw [mul_assoc, hpow, mul_one, pow_one, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    norm_num
  have hω_approx := cubicDvd_of_cubNat_pow_one (p := 3) (c₀ := 1) (c₁ := -1) (N := 13) (s := 25)
    (by omega) ThreeCert.omNat hnc0_s hnc1_s ThreeCert.hom_pow
  have hω_mod1' : CubicDvd 1 (ω_val - ThreeCert.omNat.toPadic) := by
    have h1 : CubicDvd 1 (ω₀ - ThreeCert.omNat.toPadic) := by
      apply cubicDvd_one_of_cast h₀ h₁
      rw [map_sub, map_sub, hω₀_cast, hto_cast1, mod3_cert_checks.2.2.2.2.2.2.2.2.1, sub_self]
    have : ω_val - ThreeCert.omNat.toPadic =
        (ω_val - ω₀) + (ω₀ - ThreeCert.omNat.toPadic) := by ring
    rw [this]; exact cubicDvd_add hω_mod1 h1
  have hω_inv1 : CubicDvd 1 ((13 : CubicPadicInt 3 1 (-1)) * ω_val ^ 12 * ω_val - 1) := by
    rw [cubicDvd_iff_exists_smul]
    refine ⟨4, ?_⟩
    rw [mul_assoc, ← pow_succ, hω13, mul_one, pow_one, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    norm_num
  have hωs : cubicToZModPow 3 1 (-1) 25 ω_val =
      ThreeCert.omNat.toCubic (3 ^ 25) (PadicInt.toZModPow 25 1) (PadicInt.toZModPow 25 (-1)) :=
    cubicToZModPow_eq_of_cubicDvd _ _
      (cubicDvd_of_root_of_unity_mod_pow _ _ _ hω13 hω_approx hω_mod1' hω_inv1)
  have hσωs : cubicToZModPow 3 1 (-1) 25 (σ ω_val) =
      (CubNat.applySig (3 ^ 25) ThreeCert.P.σw ThreeCert.P.σw2 ThreeCert.omNat).toCubic
        (3 ^ 25) (PadicInt.toZModPow 25 1) (PadicInt.toZModPow 25 (-1)) := by
    rw [← Cyc3.applySig_eq_sigma σ hσ.1 ω_val, cubicToZModPow, Cyc3.map_applySig]
    change Cyc3.applySig (cubicToZModPow 3 1 (-1) 25 (σ CubicRing.gen))
      (cubicToZModPow 3 1 (-1) 25 (σ (CubicRing.gen ^ 2)))
      (cubicToZModPow 3 1 (-1) 25 ω_val) = _
    rw [hσw, hσw2, hωs, CubNat.applySig_toCubic]
  have hσ2ωs : cubicToZModPow 3 1 (-1) 25 (σ (σ ω_val)) =
      (CubNat.applySig (3 ^ 25) ThreeCert.P.σw ThreeCert.P.σw2
        (CubNat.applySig (3 ^ 25) ThreeCert.P.σw ThreeCert.P.σw2 ThreeCert.omNat)).toCubic
        (3 ^ 25) (PadicInt.toZModPow 25 1) (PadicInt.toZModPow 25 (-1)) := by
    rw [← Cyc3.applySig_eq_sigma σ hσ.1 (σ ω_val), cubicToZModPow, Cyc3.map_applySig]
    change Cyc3.applySig (cubicToZModPow 3 1 (-1) 25 (σ CubicRing.gen))
      (cubicToZModPow 3 1 (-1) 25 (σ (CubicRing.gen ^ 2)))
      (cubicToZModPow 3 1 (-1) 25 (σ ω_val)) = _
    rw [hσw, hσw2, hσωs, ← CubNat.applySig_toCubic]
  have hcw1 : cubicToZModPow 3 1 (-1) 25
      ((ω : CubicPadicInt 3 1 (-1)) * σ (↑ω⁻¹ : CubicPadicInt 3 1 (-1))) =
      ThreeCert.P.cw₁.toCubic (3 ^ 25) (PadicInt.toZModPow 25 1) (PadicInt.toZModPow 25 (-1)) := by
    let u := Units.map σ.toMonoidHom ω
    have hu_inv : (↑u⁻¹ : CubicPadicInt 3 1 (-1)) = σ (↑ω⁻¹ : CubicPadicInt 3 1 (-1)) := by
      simp [u]
    rw [← hu_inv]
    exact cubicToZModPow_mul_inv_eq hnc0_s hnc1_s ω_val u _ _ _ hωs hσωs ThreeCert.hcw1_mul
  have hcw2 : cubicToZModPow 3 1 (-1) 25
      ((ω : CubicPadicInt 3 1 (-1)) * σ (σ (↑ω⁻¹ : CubicPadicInt 3 1 (-1)))) =
      ThreeCert.P.cw₂.toCubic (3 ^ 25) (PadicInt.toZModPow 25 1) (PadicInt.toZModPow 25 (-1)) := by
    let u := Units.map (σ.trans σ).toMonoidHom ω
    have hu_inv : (↑u⁻¹ : CubicPadicInt 3 1 (-1)) = σ (σ (↑ω⁻¹ : CubicPadicInt 3 1 (-1))) := by
      simp [u]
    rw [← hu_inv]
    exact cubicToZModPow_mul_inv_eq hnc0_s hnc1_s ω_val u _ _ _ hωs hσ2ωs ThreeCert.hcw2_mul
  -- Finite automorphism group `H = ⟨diagConjAut ω, tau2Aut⟩`
  have hfinH : Finite (Subgroup.closure
      ({diagConjAut σ hσ.2.1 1 ω, tau2Aut σ hσ.1 hσ.2.1 1} :
        Set (MulAut (SL1D3GammaK 3 1 (-1) σ 1)))) := by
    refine finite_closure_pair_of_semidirect _ _ (N := 13) (r := 3) (by omega) ?_ ?_ ?_
    · rw [diagConjAut_pow]
      refine diagConjAut_ofBase σ hσ.1 hσ.2.1 1 (ω ^ 13) 1 ?_
      change ω_val ^ 13 = CubicRing.ofBase 1
      rw [hω13]; rfl
    · exact tau2Aut_pow_three σ hσ.1 hσ.2.1 1
    · rw [tau2Aut_mul_diagConjAut, diagConjAut_pow]
      have hσωu : Units.map σ.toMonoidHom ω = ω ^ 3 := by
        apply Units.ext; simpa [ω, unitOfPowEqOne] using hσω
      rw [hσωu]
  -- Trace of `u₀ = w²` is a unit in `ℤ_[3]` (`Tr(w²) ≡ 2 (mod 3)`)
  let u₀ : CubicPadicInt 3 1 (-1) := CubicRing.gen ^ 2
  let T : CubicPadicInt 3 1 (-1) := u₀ + σ u₀ + σ (σ u₀)
  have hT_fix : σ T = T := by
    simp only [T, map_add, hσ.2.1]
    ring
  have htr : u₀ + σ u₀ + σ (σ u₀) = CubicRing.ofBase T.a₀ := hfix T hT_fix
  have htr_unit : IsUnit T.a₀ := by
    rw [padicInt_isUnit_iff_toZModPow_one_ne_zero]
    have hσ_mod : ∀ x : CubicPadicInt 3 1 (-1),
        cubicRingCast h₀ h₁ (cubicToZModPow 3 1 (-1) 1 (σ x)) =
          (cubicRingCast h₀ h₁ (cubicToZModPow 3 1 (-1) 1 x)) ^ 3 := by
      intro x
      have hd := cubicDvd_endo_sub_pow σ.toRingHom hσ.1
        (by rw [cubicDvd_iff_toZModPow_eq_zero, map_sub]; simpa using sub_eq_zero.mpr hσ.2.2) x
      have h0 := (cubicDvd_iff_toZModPow_eq_zero 1 _).mp hd
      have hc := congrArg (cubicRingCast h₀ h₁) h0
      simpa [map_sub, map_pow, sub_eq_zero] using hc
    have hu0_cast : cubicRingCast h₀ h₁ (cubicToZModPow 3 1 (-1) 1 u₀) = ⟨0, 0, 1⟩ := by
      refine CubicRing.ext ?_ ?_ ?_ <;>
        simp [u₀, cubicRingCast, cubicToZModPow, CubicRing.map, CubicRing.gen, pow_two]
    have hT_cast : cubicRingCast h₀ h₁ (cubicToZModPow 3 1 (-1) 1 T) =
        ⟨0, 0, 1⟩ + ⟨1, 1, 1⟩ + ⟨1, 1, 1⟩ ^ 3 := by
      have hσu0 : cubicRingCast h₀ h₁ (cubicToZModPow 3 1 (-1) 1 (σ u₀)) = ⟨1, 1, 1⟩ := hσw2_cast1
      have hσ2u0 : cubicRingCast h₀ h₁ (cubicToZModPow 3 1 (-1) 1 (σ (σ u₀))) =
          ⟨1, 1, 1⟩ ^ 3 := by
        rw [hσ_mod (σ u₀), hσu0]
      change cubicRingCast h₀ h₁ (cubicToZModPow 3 1 (-1) 1 (u₀ + σ u₀ + σ (σ u₀))) = _
      simp only [map_add, hu0_cast, hσu0, hσ2u0]
    have ha0 := congrArg (CubicRing.a₀ (c₀ := (1 : ZMod (3 ^ 1))) (c₁ := -1)) hT_cast
    change PadicInt.toZModPow 1 T.a₀ = _ at ha0
    rw [ha0]
    exact mod3_cert_checks.2.2.2.2.2.2.1
  exact not_diffuse_of_nat_cert σ hσ hfix ω 1 12 25 le_rfl (by omega) (by omega) hfinH
    ThreeCert.P rfl 847288609442 1 ThreeCert.nc0R1 ThreeCert.nc1R1
    hnc0_s hnc1_s (by simpa using zmod_cast_three.2.2.2.1)
    (by simpa using zmod_cast_three.2.2.2.2)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    u₀ T.a₀ htr htr_unit (drop_two_spec (p := 3) (c₀ := 1) (c₁ := -1)) hσw hσw2 hcw1 hcw2
    ThreeCert.x0 ThreeCert.J ThreeCert.B ThreeCert.evalWit ThreeCert.jacWit
    ThreeCert.hF ThreeCert.hJ ThreeCert.hJB ThreeCert.hcong
    ⟨0, by omega⟩ ⟨0, by omega⟩ ThreeCert.hg_nz ThreeCert.hh_nz

end Collision.D3.Proof
end
