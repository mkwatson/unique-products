/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Uniform.D3.Statement
public import Order.Uniform.D3.TwoData
import Mathlib.Tactic.Ring

/-!
# Non-Diffuseness of `SL₁²(𝒪_{D₃})` at `p = 2` (Theorem 7)

Using the kernel-checked Newton certificate in `Order/Uniform/D3/TwoData.lean` (`r = 17`, `s = 35`,
`L = 4698558`, `M = 3`, `m₁ = 1336351`) and the Teichmüller `7`-th root of unity
`ω ∈ ℤ₂[w] / (w³ + w + 1)`, we prove `¬ Collision.Diffuse (SL1D3GammaK 2 1 1 σ 2)` for every
Frobenius lift `σ`.
-/

@[expose] public section

namespace Collision.D3.Proof

private theorem mod2_cert_checks :
    ((⟨0, 1, 0⟩ : CubicRing (ZMod (2 ^ 1)) 1 1) ^ 2 = ⟨0, 0, 1⟩) ∧
    ((⟨0, 0, 1⟩ : CubicRing (ZMod (2 ^ 1)) 1 1) ^ 2 = ⟨0, 1, 1⟩) ∧
    ((3 * (⟨0, 0, 1⟩ : CubicRing (ZMod (2 ^ 1)) 1 1) ^ 2 + CubicRing.ofBase 1) *
      ⟨0, 0, 1⟩ - 1 = 0) ∧
    (((0 : ZMod (2 ^ 1)) - 1) * (1 - 1) - 1 * 1 ≠ 0) ∧
    ((⟨0, 1, 0⟩ : CubicRing (ZMod (2 ^ 1)) 1 1) ^ 7 - 1 = 0) ∧
    ((7 : CubicRing (ZMod (2 ^ 1)) 1 1) * (⟨0, 1, 0⟩ : CubicRing (ZMod (2 ^ 1)) 1 1) ^ 6 *
      ⟨0, 1, 0⟩ - 1 = 0) ∧
    ((3 : ZMod (2 ^ 1)) ≠ 0) ∧
    (TwoCert.P.σw.toCubic (2 ^ 1) 1 1 = ⟨0, 0, 1⟩) ∧
    (TwoCert.omNat.toCubic (2 ^ 1) 1 1 = ⟨0, 1, 0⟩) ∧
    (TwoCert.invSigP.toCubic (2 ^ 1) 1 1 = ⟨0, 0, 1⟩) := by
  decide

private theorem zmod_cast_two :
    ((34359738367 : ℕ) : ZMod (2 ^ 35)) = -(1 : ZMod (2 ^ 35)) ∧
    ((TwoCert.nc0R1 : ℕ) : ZMod (2 ^ 18)) = -(1 : ZMod (2 ^ 18)) ∧
    ((TwoCert.nc1R1 : ℕ) : ZMod (2 ^ 18)) = -(1 : ZMod (2 ^ 18)) := by
  decide

/-- **Theorem 7 (Non-diffuseness of `SL₁²(𝒪_{D₃})` at `p = 2`).** -/
theorem sl1D3GammaK_two_not_diffuse [Fact (Nat.Prime 2)]
    (σ : CubicPadicInt 2 1 1 ≃+* CubicPadicInt 2 1 1)
    (hσ : IsFrobeniusLift 2 1 1 σ) :
    ¬ Collision.Diffuse (SL1D3GammaK 2 1 1 σ 2) := by
  have h₀ : PadicInt.toZModPow 1 (1 : ℤ_[2]) = 1 := by simp
  have h₁ : PadicInt.toZModPow 1 (1 : ℤ_[2]) = 1 := by simp
  have hgen_cast : cubicRingCast h₀ h₁ (cubicToZModPow 2 1 1 1 (CubicRing.gen)) = ⟨0, 1, 0⟩ := by
    refine CubicRing.ext ?_ ?_ ?_ <;> simp [cubicRingCast, cubicToZModPow, CubicRing.map,
      CubicRing.gen]
  have hσw_cast1 : cubicRingCast h₀ h₁ (cubicToZModPow 2 1 1 1 (σ CubicRing.gen)) = ⟨0, 0, 1⟩ := by
    rw [hσ.2.2, map_pow, map_pow, hgen_cast, mod2_cert_checks.1]
  have hσw2_cast1 :
      cubicRingCast h₀ h₁ (cubicToZModPow 2 1 1 1 (σ (CubicRing.gen ^ 2))) = ⟨0, 1, 1⟩ := by
    rw [map_pow, map_pow, map_pow, hσw_cast1, mod2_cert_checks.2.1]
  have hto_cast1 : ∀ x : CubNat,
      cubicRingCast h₀ h₁ (cubicToZModPow 2 1 1 1 (x.toPadic (p := 2) (c₀ := 1) (c₁ := 1))) =
        x.toCubic (2 ^ 1) 1 1 := by
    intro x; refine CubicRing.ext ?_ ?_ ?_ <;>
      simp [cubicRingCast, cubicToZModPow, CubicRing.map, CubNat.toPadic, CubNat.toCubic]
  have hfix : ∀ z : CubicPadicInt 2 1 1, σ z = z → z = CubicRing.ofBase z.a₀ := by
    refine sigma_fixed_eq_ofBase σ hσ.1 ?_
    rw [padicInt_isUnit_iff_toZModPow_one_ne_zero]
    have ha1 : PadicInt.toZModPow 1 (σ CubicRing.gen).a₁ = 0 :=
      congrArg (CubicRing.a₁ (c₀ := (1 : ZMod (2 ^ 1))) (c₁ := 1)) hσw_cast1
    have ha2 : PadicInt.toZModPow 1 (σ CubicRing.gen).a₂ = 1 :=
      congrArg (CubicRing.a₂ (c₀ := (1 : ZMod (2 ^ 1))) (c₁ := 1)) hσw_cast1
    have hb1 : PadicInt.toZModPow 1 (σ (CubicRing.gen ^ 2)).a₁ = 1 :=
      congrArg (CubicRing.a₁ (c₀ := (1 : ZMod (2 ^ 1))) (c₁ := 1)) hσw2_cast1
    have hb2 : PadicInt.toZModPow 1 (σ (CubicRing.gen ^ 2)).a₂ = 1 :=
      congrArg (CubicRing.a₂ (c₀ := (1 : ZMod (2 ^ 1))) (c₁ := 1)) hσw2_cast1
    simp only [map_sub, map_mul, map_one, ha1, ha2, hb1, hb2]
    exact mod2_cert_checks.2.2.2.1
  -- Identify `σ(w)` and `σ(w²)` mod `2^35`
  have hσw_root : (σ CubicRing.gen) ^ 3 + CubicRing.ofBase (1 : ℤ_[2]) * σ CubicRing.gen +
      CubicRing.ofBase (1 : ℤ_[2]) = 0 := by
    have hw : (CubicRing.gen : CubicPadicInt 2 1 1) ^ 3 +
        CubicRing.ofBase 1 * CubicRing.gen + CubicRing.ofBase 1 = 0 := by
      refine CubicRing.ext ?_ ?_ ?_ <;>
        simp [CubicRing.gen, CubicRing.ofBase, pow_succ]
    have h := congrArg σ hw
    simpa [map_add, map_mul, map_pow, hσ.1, map_zero] using h
  have hnc_s : ((34359738367 : ℕ) : ZMod (2 ^ 35)) = -PadicInt.toZModPow 35 (1 : ℤ_[2]) := by
    simpa using zmod_cast_two.1
  have hσw_approx := cubicDvd_of_cubNat_cubic_root (p := 2) (c₀ := 1) (c₁ := 1) (s := 35)
    TwoCert.P.σw hnc_s hnc_s (by simp) (by simp) TwoCert.hsig_root
  have hσw_mod1 : CubicDvd 1 (σ CubicRing.gen - TwoCert.P.σw.toPadic) := by
    apply cubicDvd_one_of_cast h₀ h₁
    rw [map_sub, map_sub, hσw_cast1, hto_cast1, mod2_cert_checks.2.2.2.2.2.2.2.1, sub_self]
  have hσw_inv1 : CubicDvd 1 ((3 * (σ CubicRing.gen) ^ 2 + CubicRing.ofBase 1) *
      TwoCert.invSigP.toPadic - 1) := by
    apply cubicDvd_one_of_cast h₀ h₁
    have hof1 : cubicRingCast h₀ h₁ (cubicToZModPow 2 1 1 1 (CubicRing.ofBase 1)) =
        CubicRing.ofBase 1 := by
      refine CubicRing.ext ?_ ?_ ?_ <;> simp [cubicRingCast, cubicToZModPow, CubicRing.map,
        CubicRing.ofBase]
    simp only [map_sub, map_mul, map_add, map_pow, map_ofNat, map_one, hσw_cast1, hof1,
      hto_cast1, mod2_cert_checks.2.2.2.2.2.2.2.2.2]
    exact mod2_cert_checks.2.2.1
  have hσw : cubicToZModPow 2 1 1 35 (σ CubicRing.gen) =
      TwoCert.P.σw.toCubic (2 ^ 35) (PadicInt.toZModPow 35 1) (PadicInt.toZModPow 35 1) :=
    cubicToZModPow_eq_of_cubicDvd _ _
      (cubicDvd_of_cubic_root_mod_pow _ _ _ hσw_root hσw_approx hσw_mod1 hσw_inv1)
  have hσw2 : cubicToZModPow 2 1 1 35 (σ (CubicRing.gen ^ 2)) =
      TwoCert.P.σw2.toCubic (2 ^ 35) (PadicInt.toZModPow 35 1) (PadicInt.toZModPow 35 1) := by
    rw [map_pow, map_pow, pow_two, hσw]
    have h := CubNat.eqMod_sound (2 ^ 35) (PadicInt.toZModPow 35 1) (PadicInt.toZModPow 35 1)
      _ _ TwoCert.hsig2_sq
    simpa only [CubNat.mul_toCubic hnc_s hnc_s] using h
  -- Construct the Teichmüller 7th root of unity `ω`
  let ω₀ : CubicPadicInt 2 1 1 := ⟨0, 1, 0⟩
  have hω₀_cast : cubicRingCast h₀ h₁ (cubicToZModPow 2 1 1 1 ω₀) = ⟨0, 1, 0⟩ := by
    refine CubicRing.ext ?_ ?_ ?_ <;> simp [ω₀, cubicRingCast, cubicToZModPow, CubicRing.map]
  obtain ⟨ω_val, ⟨hω7, hω_mod1⟩, _⟩ := existsUnique_root_of_unity_cubic (N := 7) ω₀ ω₀
    (cubicDvd_one_of_cast h₀ h₁ (by
      simp only [map_sub, map_pow, map_one, hω₀_cast]; exact mod2_cert_checks.2.2.2.2.1))
    (cubicDvd_one_of_cast h₀ h₁ (by
      simp only [map_sub, map_mul, map_pow, map_natCast, map_one, hω₀_cast]
      exact mod2_cert_checks.2.2.2.2.2.1))
  let ω : (CubicPadicInt 2 1 1)ˣ := unitOfPowEqOne (by omega) hω7
  have hσω : σ ω_val = ω_val ^ 2 := by
    refine frobeniusLift_teichmuller_eq_pow σ hσ ω_val (ω_val ^ 2) hω7 ?_
    rw [cubicDvd_iff_exists_smul]
    refine ⟨3, ?_⟩
    have hpow : (ω_val ^ 2) ^ 6 * ω_val ^ 2 = 1 := by
      rw [← pow_succ, ← pow_mul, mul_comm 2 7, pow_mul, hω7, one_pow]
    rw [mul_assoc, hpow, mul_one, pow_one, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    norm_num
  have hω_approx := cubicDvd_of_cubNat_pow_one (p := 2) (c₀ := 1) (c₁ := 1) (N := 7) (s := 35)
    (by omega) TwoCert.omNat hnc_s hnc_s TwoCert.hom_pow
  have hω_mod1' : CubicDvd 1 (ω_val - TwoCert.omNat.toPadic) := by
    have h1 : CubicDvd 1 (ω₀ - TwoCert.omNat.toPadic) := by
      apply cubicDvd_one_of_cast h₀ h₁
      rw [map_sub, map_sub, hω₀_cast, hto_cast1, mod2_cert_checks.2.2.2.2.2.2.2.2.1, sub_self]
    have : ω_val - TwoCert.omNat.toPadic = (ω_val - ω₀) + (ω₀ - TwoCert.omNat.toPadic) := by ring
    rw [this]; exact cubicDvd_add hω_mod1 h1
  have hω_inv1 : CubicDvd 1 ((7 : CubicPadicInt 2 1 1) * ω_val ^ 6 * ω_val - 1) := by
    rw [cubicDvd_iff_exists_smul]
    refine ⟨3, ?_⟩
    rw [mul_assoc, ← pow_succ, hω7, mul_one, pow_one, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    norm_num
  have hωs : cubicToZModPow 2 1 1 35 ω_val =
      TwoCert.omNat.toCubic (2 ^ 35) (PadicInt.toZModPow 35 1) (PadicInt.toZModPow 35 1) :=
    cubicToZModPow_eq_of_cubicDvd _ _
      (cubicDvd_of_root_of_unity_mod_pow _ _ _ hω7 hω_approx hω_mod1' hω_inv1)
  have hσωs : cubicToZModPow 2 1 1 35 (σ ω_val) =
      (CubNat.applySig (2 ^ 35) TwoCert.P.σw TwoCert.P.σw2 TwoCert.omNat).toCubic
        (2 ^ 35) (PadicInt.toZModPow 35 1) (PadicInt.toZModPow 35 1) := by
    rw [← Cyc3.applySig_eq_sigma σ hσ.1 ω_val, cubicToZModPow, Cyc3.map_applySig]
    change Cyc3.applySig (cubicToZModPow 2 1 1 35 (σ CubicRing.gen))
      (cubicToZModPow 2 1 1 35 (σ (CubicRing.gen ^ 2))) (cubicToZModPow 2 1 1 35 ω_val) = _
    rw [hσw, hσw2, hωs, CubNat.applySig_toCubic]
  have hσ2ωs : cubicToZModPow 2 1 1 35 (σ (σ ω_val)) =
      (CubNat.applySig (2 ^ 35) TwoCert.P.σw TwoCert.P.σw2
        (CubNat.applySig (2 ^ 35) TwoCert.P.σw TwoCert.P.σw2 TwoCert.omNat)).toCubic
        (2 ^ 35) (PadicInt.toZModPow 35 1) (PadicInt.toZModPow 35 1) := by
    rw [← Cyc3.applySig_eq_sigma σ hσ.1 (σ ω_val), cubicToZModPow, Cyc3.map_applySig]
    change Cyc3.applySig (cubicToZModPow 2 1 1 35 (σ CubicRing.gen))
      (cubicToZModPow 2 1 1 35 (σ (CubicRing.gen ^ 2))) (cubicToZModPow 2 1 1 35 (σ ω_val)) = _
    rw [hσw, hσw2, hσωs, ← CubNat.applySig_toCubic]
  have hcw1 : cubicToZModPow 2 1 1 35
      ((ω : CubicPadicInt 2 1 1) * σ (↑ω⁻¹ : CubicPadicInt 2 1 1)) =
      TwoCert.P.cw₁.toCubic (2 ^ 35) (PadicInt.toZModPow 35 1) (PadicInt.toZModPow 35 1) := by
    let u := Units.map σ.toMonoidHom ω
    have hu_inv : (↑u⁻¹ : CubicPadicInt 2 1 1) = σ (↑ω⁻¹ : CubicPadicInt 2 1 1) := by
      simp [u]
    rw [← hu_inv]
    exact cubicToZModPow_mul_inv_eq hnc_s hnc_s ω_val u _ _ _ hωs hσωs TwoCert.hcw1_mul
  have hcw2 : cubicToZModPow 2 1 1 35
      ((ω : CubicPadicInt 2 1 1) * σ (σ (↑ω⁻¹ : CubicPadicInt 2 1 1))) =
      TwoCert.P.cw₂.toCubic (2 ^ 35) (PadicInt.toZModPow 35 1) (PadicInt.toZModPow 35 1) := by
    let u := Units.map (σ.trans σ).toMonoidHom ω
    have hu_inv : (↑u⁻¹ : CubicPadicInt 2 1 1) = σ (σ (↑ω⁻¹ : CubicPadicInt 2 1 1)) := by
      simp [u]
    rw [← hu_inv]
    exact cubicToZModPow_mul_inv_eq hnc_s hnc_s ω_val u _ _ _ hωs hσ2ωs TwoCert.hcw2_mul
  -- Finite automorphism group `H = ⟨diagConjAut ω, tau2Aut⟩`
  have hfinH : Finite (Subgroup.closure
      ({diagConjAut σ hσ.2.1 2 ω, tau2Aut σ hσ.1 hσ.2.1 2} :
        Set (MulAut (SL1D3GammaK 2 1 1 σ 2)))) := by
    refine finite_closure_pair_of_semidirect _ _ (N := 7) (r := 2) (by omega) ?_ ?_ ?_
    · rw [diagConjAut_pow]
      refine diagConjAut_ofBase σ hσ.1 hσ.2.1 2 (ω ^ 7) 1 ?_
      change ω_val ^ 7 = CubicRing.ofBase 1
      rw [hω7]; rfl
    · exact tau2Aut_pow_three σ hσ.1 hσ.2.1 2
    · rw [tau2Aut_mul_diagConjAut, diagConjAut_pow]
      have hσωu : Units.map σ.toMonoidHom ω = ω ^ 2 := by
        apply Units.ext; simpa [ω, unitOfPowEqOne] using hσω
      rw [hσωu]
  have htr : (1 : CubicPadicInt 2 1 1) + σ 1 + σ (σ 1) = CubicRing.ofBase (3 : ℤ_[2]) := by
    rw [map_one, map_one]
    refine CubicRing.ext ?_ ?_ ?_ <;> simp [CubicRing.ofBase]
    norm_num
  have htr_unit : IsUnit (3 : ℤ_[2]) := by
    rw [padicInt_isUnit_iff_toZModPow_one_ne_zero, map_ofNat]
    exact mod2_cert_checks.2.2.2.2.2.2.1
  exact not_diffuse_of_nat_cert σ hσ hfix ω 2 17 35 (by omega) (by omega) (by omega) hfinH
    TwoCert.P rfl 34359738367 34359738367 TwoCert.nc0R1 TwoCert.nc1R1
    hnc_s hnc_s (by simpa using zmod_cast_two.2.1) (by simpa using zmod_cast_two.2.2)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    1 3 htr htr_unit drop_zero_spec hσw hσw2 hcw1 hcw2
    TwoCert.x0 TwoCert.J TwoCert.B TwoCert.evalWit TwoCert.jacWit
    TwoCert.hF TwoCert.hJ TwoCert.hJB TwoCert.hcong
    ⟨0, by omega⟩ ⟨0, by omega⟩ TwoCert.hg_nz TwoCert.hh_nz

end Collision.D3.Proof
end
