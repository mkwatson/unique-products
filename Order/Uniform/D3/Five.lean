/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Uniform.D3.Statement
public import Order.Uniform.D3.FiveData
import Mathlib.Tactic.Ring

/-!
# Non-Diffuseness of `SL₁¹(𝒪_{D₃})` at `p = 5` (Theorem 5)

Using the kernel-checked Newton certificate in `Order/Uniform/D3/FiveData.lean` (`r = 5`, `s = 11`,
`L = 22802`, `M = 21506`) and the Teichmüller `31`-st root of unity `ω ∈ ℤ₅[w] / (w³ + w + 1)`,
we prove `¬ Collision.Diffuse (SL1D3GammaK 5 1 1 σ 1)` for every Frobenius lift `σ`.
-/

@[expose] public section

namespace Collision.D3.Proof

private theorem mod5_cert_checks :
    ((⟨0, 1, 0⟩ : CubicRing (ZMod (5 ^ 1)) 1 1) ^ 5 = ⟨1, 1, 4⟩) ∧
    ((⟨1, 1, 4⟩ : CubicRing (ZMod (5 ^ 1)) 1 1) ^ 2 = ⟨3, 3, 3⟩) ∧
    ((3 * (⟨1, 1, 4⟩ : CubicRing (ZMod (5 ^ 1)) 1 1) ^ 2 + CubicRing.ofBase 1) *
      ⟨3, 4, 2⟩ - 1 = 0) ∧
    (((1 : ZMod (5 ^ 1)) - 1) * (3 - 1) - 4 * 3 ≠ 0) ∧
    ((((⟨0, 4, 4⟩ : CubicRing (ZMod (5 ^ 1)) 1 1) ^ 5) ^ 6) * ⟨0, 4, 4⟩ - 1 = 0) ∧
    ((31 : CubicRing (ZMod (5 ^ 1)) 1 1) * (((⟨0, 4, 4⟩ : CubicRing (ZMod (5 ^ 1)) 1 1) ^ 5) ^ 6) *
      ⟨0, 4, 4⟩ - 1 = 0) ∧
    ((3 : ZMod (5 ^ 1)) ≠ 0) ∧
    (FiveCert.P.σw.toCubic (5 ^ 1) 1 1 = ⟨1, 1, 4⟩) ∧
    (FiveCert.omNat.toCubic (5 ^ 1) 1 1 = ⟨0, 4, 4⟩) ∧
    (FiveCert.invSigP.toCubic (5 ^ 1) 1 1 = ⟨3, 4, 2⟩) := by
  decide

private theorem zmod_cast_five :
    ((48828124 : ℕ) : ZMod (5 ^ 11)) = -(1 : ZMod (5 ^ 11)) ∧
    ((FiveCert.nc0R1 : ℕ) : ZMod (5 ^ 6)) = -(1 : ZMod (5 ^ 6)) ∧
    ((FiveCert.nc1R1 : ℕ) : ZMod (5 ^ 6)) = -(1 : ZMod (5 ^ 6)) := by
  decide

/-- **Theorem 5 (Non-diffuseness of `SL₁¹(𝒪_{D₃})` at `p = 5`).** -/
theorem sl1D3GammaK_five_not_diffuse [Fact (Nat.Prime 5)]
    (σ : CubicPadicInt 5 1 1 ≃+* CubicPadicInt 5 1 1)
    (hσ : IsFrobeniusLift 5 1 1 σ) :
    ¬ Collision.Diffuse (SL1D3GammaK 5 1 1 σ 1) := by
  have h₀ : PadicInt.toZModPow 1 (1 : ℤ_[5]) = 1 := by simp
  have h₁ : PadicInt.toZModPow 1 (1 : ℤ_[5]) = 1 := by simp
  have hgen_cast : cubicRingCast h₀ h₁ (cubicToZModPow 5 1 1 1 (CubicRing.gen)) = ⟨0, 1, 0⟩ := by
    refine CubicRing.ext ?_ ?_ ?_ <;> simp [cubicRingCast, cubicToZModPow, CubicRing.map,
      CubicRing.gen]
  have hσw_cast1 : cubicRingCast h₀ h₁ (cubicToZModPow 5 1 1 1 (σ CubicRing.gen)) = ⟨1, 1, 4⟩ := by
    rw [hσ.2.2, map_pow, map_pow, hgen_cast, mod5_cert_checks.1]
  have hσw2_cast1 :
      cubicRingCast h₀ h₁ (cubicToZModPow 5 1 1 1 (σ (CubicRing.gen ^ 2))) = ⟨3, 3, 3⟩ := by
    rw [map_pow, map_pow, map_pow, hσw_cast1, mod5_cert_checks.2.1]
  have hto_cast1 : ∀ x : CubNat,
      cubicRingCast h₀ h₁ (cubicToZModPow 5 1 1 1 (x.toPadic (p := 5) (c₀ := 1) (c₁ := 1))) =
        x.toCubic (5 ^ 1) 1 1 := by
    intro x; refine CubicRing.ext ?_ ?_ ?_ <;>
      simp [cubicRingCast, cubicToZModPow, CubicRing.map, CubNat.toPadic, CubNat.toCubic]
  have hfix : ∀ z : CubicPadicInt 5 1 1, σ z = z → z = CubicRing.ofBase z.a₀ := by
    refine sigma_fixed_eq_ofBase σ hσ.1 ?_
    rw [padicInt_isUnit_iff_toZModPow_one_ne_zero]
    have ha1 : PadicInt.toZModPow 1 (σ CubicRing.gen).a₁ = 1 :=
      congrArg (CubicRing.a₁ (c₀ := (1 : ZMod (5 ^ 1))) (c₁ := 1)) hσw_cast1
    have ha2 : PadicInt.toZModPow 1 (σ CubicRing.gen).a₂ = 4 :=
      congrArg (CubicRing.a₂ (c₀ := (1 : ZMod (5 ^ 1))) (c₁ := 1)) hσw_cast1
    have hb1 : PadicInt.toZModPow 1 (σ (CubicRing.gen ^ 2)).a₁ = 3 :=
      congrArg (CubicRing.a₁ (c₀ := (1 : ZMod (5 ^ 1))) (c₁ := 1)) hσw2_cast1
    have hb2 : PadicInt.toZModPow 1 (σ (CubicRing.gen ^ 2)).a₂ = 3 :=
      congrArg (CubicRing.a₂ (c₀ := (1 : ZMod (5 ^ 1))) (c₁ := 1)) hσw2_cast1
    simp only [map_sub, map_mul, map_one, ha1, ha2, hb1, hb2]
    exact mod5_cert_checks.2.2.2.1
  -- Identify `σ(w)` and `σ(w²)` mod `5^11`
  have hσw_root : (σ CubicRing.gen) ^ 3 + CubicRing.ofBase (1 : ℤ_[5]) * σ CubicRing.gen +
      CubicRing.ofBase (1 : ℤ_[5]) = 0 := by
    have hw : (CubicRing.gen : CubicPadicInt 5 1 1) ^ 3 +
        CubicRing.ofBase 1 * CubicRing.gen + CubicRing.ofBase 1 = 0 := by
      refine CubicRing.ext ?_ ?_ ?_ <;>
        simp [CubicRing.gen, CubicRing.ofBase, pow_succ]
    have h := congrArg σ hw
    simpa [map_add, map_mul, map_pow, hσ.1, map_zero] using h
  have hnc_s : ((48828124 : ℕ) : ZMod (5 ^ 11)) = -PadicInt.toZModPow 11 (1 : ℤ_[5]) := by
    simpa using zmod_cast_five.1
  have hσw_approx := cubicDvd_of_cubNat_cubic_root (p := 5) (c₀ := 1) (c₁ := 1) (s := 11)
    FiveCert.P.σw hnc_s hnc_s (by simp) (by simp) FiveCert.hsig_root
  have hσw_mod1 : CubicDvd 1 (σ CubicRing.gen - FiveCert.P.σw.toPadic) := by
    apply cubicDvd_one_of_cast h₀ h₁
    rw [map_sub, map_sub, hσw_cast1, hto_cast1, mod5_cert_checks.2.2.2.2.2.2.2.1, sub_self]
  have hσw_inv1 : CubicDvd 1 ((3 * (σ CubicRing.gen) ^ 2 + CubicRing.ofBase 1) *
      FiveCert.invSigP.toPadic - 1) := by
    apply cubicDvd_one_of_cast h₀ h₁
    have hof1 : cubicRingCast h₀ h₁ (cubicToZModPow 5 1 1 1 (CubicRing.ofBase 1)) =
        CubicRing.ofBase 1 := by
      refine CubicRing.ext ?_ ?_ ?_ <;> simp [cubicRingCast, cubicToZModPow, CubicRing.map,
        CubicRing.ofBase]
    simp only [map_sub, map_mul, map_add, map_pow, map_ofNat, map_one, hσw_cast1, hof1,
      hto_cast1, mod5_cert_checks.2.2.2.2.2.2.2.2.2]
    exact mod5_cert_checks.2.2.1
  have hσw : cubicToZModPow 5 1 1 11 (σ CubicRing.gen) =
      FiveCert.P.σw.toCubic (5 ^ 11) (PadicInt.toZModPow 11 1) (PadicInt.toZModPow 11 1) :=
    cubicToZModPow_eq_of_cubicDvd _ _
      (cubicDvd_of_cubic_root_mod_pow _ _ _ hσw_root hσw_approx hσw_mod1 hσw_inv1)
  have hσw2 : cubicToZModPow 5 1 1 11 (σ (CubicRing.gen ^ 2)) =
      FiveCert.P.σw2.toCubic (5 ^ 11) (PadicInt.toZModPow 11 1) (PadicInt.toZModPow 11 1) := by
    rw [map_pow, map_pow, pow_two, hσw]
    have h := CubNat.eqMod_sound (5 ^ 11) (PadicInt.toZModPow 11 1) (PadicInt.toZModPow 11 1)
      _ _ FiveCert.hsig2_sq
    simpa only [CubNat.mul_toCubic hnc_s hnc_s] using h
  -- Construct the Teichmüller 31st root of unity `ω`
  let ω₀ : CubicPadicInt 5 1 1 := ⟨0, 4, 4⟩
  have hω₀_cast : cubicRingCast h₀ h₁ (cubicToZModPow 5 1 1 1 ω₀) = ⟨0, 4, 4⟩ := by
    refine CubicRing.ext ?_ ?_ ?_ <;>
      simp [ω₀, cubicRingCast, cubicToZModPow, CubicRing.map, map_ofNat]
  obtain ⟨ω_val, ⟨hω31, hω_mod1⟩, _⟩ := existsUnique_root_of_unity_cubic (N := 31) ω₀ ω₀
    (cubicDvd_one_of_cast h₀ h₁ (by
      simp only [map_sub, map_pow, map_one, hω₀_cast]
      have h31 : (⟨0, 4, 4⟩ : CubicRing (ZMod (5 ^ 1)) 1 1) ^ 31 =
          ((⟨0, 4, 4⟩ : CubicRing (ZMod (5 ^ 1)) 1 1) ^ 5) ^ 6 * ⟨0, 4, 4⟩ := by ring
      rw [h31]; exact mod5_cert_checks.2.2.2.2.1))
    (cubicDvd_one_of_cast h₀ h₁ (by
      simp only [map_sub, map_mul, map_pow, map_natCast, map_one, hω₀_cast]
      have h30 : (⟨0, 4, 4⟩ : CubicRing (ZMod (5 ^ 1)) 1 1) ^ 30 =
          ((⟨0, 4, 4⟩ : CubicRing (ZMod (5 ^ 1)) 1 1) ^ 5) ^ 6 := by ring
      rw [h30]; exact mod5_cert_checks.2.2.2.2.2.1))
  let ω : (CubicPadicInt 5 1 1)ˣ := unitOfPowEqOne (by omega) hω31
  have hσω : σ ω_val = ω_val ^ 5 := by
    refine frobeniusLift_teichmuller_eq_pow σ hσ ω_val (ω_val ^ 5) hω31 ?_
    rw [cubicDvd_iff_exists_smul]
    refine ⟨6, ?_⟩
    have hpow : (ω_val ^ 5) ^ 30 * ω_val ^ 5 = 1 := by
      rw [← pow_succ, ← pow_mul, mul_comm 5 31, pow_mul, hω31, one_pow]
    rw [mul_assoc, hpow, mul_one, pow_one, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    norm_num
  have hω_approx := cubicDvd_of_cubNat_pow_one (p := 5) (c₀ := 1) (c₁ := 1) (N := 31) (s := 11)
    (by omega) FiveCert.omNat hnc_s hnc_s FiveCert.hom_pow
  have hω_mod1' : CubicDvd 1 (ω_val - FiveCert.omNat.toPadic) := by
    have h1 : CubicDvd 1 (ω₀ - FiveCert.omNat.toPadic) := by
      apply cubicDvd_one_of_cast h₀ h₁
      rw [map_sub, map_sub, hω₀_cast, hto_cast1, mod5_cert_checks.2.2.2.2.2.2.2.2.1, sub_self]
    have : ω_val - FiveCert.omNat.toPadic = (ω_val - ω₀) + (ω₀ - FiveCert.omNat.toPadic) := by ring
    rw [this]; exact cubicDvd_add hω_mod1 h1
  have hω_inv1 : CubicDvd 1 ((31 : CubicPadicInt 5 1 1) * ω_val ^ 30 * ω_val - 1) := by
    rw [cubicDvd_iff_exists_smul]
    refine ⟨6, ?_⟩
    rw [mul_assoc, ← pow_succ, hω31, mul_one, pow_one, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    norm_num
  have hωs : cubicToZModPow 5 1 1 11 ω_val =
      FiveCert.omNat.toCubic (5 ^ 11) (PadicInt.toZModPow 11 1) (PadicInt.toZModPow 11 1) :=
    cubicToZModPow_eq_of_cubicDvd _ _
      (cubicDvd_of_root_of_unity_mod_pow _ _ _ hω31 hω_approx hω_mod1' hω_inv1)
  have hσωs : cubicToZModPow 5 1 1 11 (σ ω_val) =
      (CubNat.applySig (5 ^ 11) FiveCert.P.σw FiveCert.P.σw2 FiveCert.omNat).toCubic
        (5 ^ 11) (PadicInt.toZModPow 11 1) (PadicInt.toZModPow 11 1) := by
    rw [← Cyc3.applySig_eq_sigma σ hσ.1 ω_val, cubicToZModPow, Cyc3.map_applySig]
    change Cyc3.applySig (cubicToZModPow 5 1 1 11 (σ CubicRing.gen))
      (cubicToZModPow 5 1 1 11 (σ (CubicRing.gen ^ 2))) (cubicToZModPow 5 1 1 11 ω_val) = _
    rw [hσw, hσw2, hωs, CubNat.applySig_toCubic]
  have hσ2ωs : cubicToZModPow 5 1 1 11 (σ (σ ω_val)) =
      (CubNat.applySig (5 ^ 11) FiveCert.P.σw FiveCert.P.σw2
        (CubNat.applySig (5 ^ 11) FiveCert.P.σw FiveCert.P.σw2 FiveCert.omNat)).toCubic
        (5 ^ 11) (PadicInt.toZModPow 11 1) (PadicInt.toZModPow 11 1) := by
    rw [← Cyc3.applySig_eq_sigma σ hσ.1 (σ ω_val), cubicToZModPow, Cyc3.map_applySig]
    change Cyc3.applySig (cubicToZModPow 5 1 1 11 (σ CubicRing.gen))
      (cubicToZModPow 5 1 1 11 (σ (CubicRing.gen ^ 2))) (cubicToZModPow 5 1 1 11 (σ ω_val)) = _
    rw [hσw, hσw2, hσωs, ← CubNat.applySig_toCubic]
  have hcw1 : cubicToZModPow 5 1 1 11
      ((ω : CubicPadicInt 5 1 1) * σ (↑ω⁻¹ : CubicPadicInt 5 1 1)) =
      FiveCert.P.cw₁.toCubic (5 ^ 11) (PadicInt.toZModPow 11 1) (PadicInt.toZModPow 11 1) := by
    let u := Units.map σ.toMonoidHom ω
    have hu_inv : (↑u⁻¹ : CubicPadicInt 5 1 1) = σ (↑ω⁻¹ : CubicPadicInt 5 1 1) := by
      simp [u]
    rw [← hu_inv]
    exact cubicToZModPow_mul_inv_eq hnc_s hnc_s ω_val u _ _ _ hωs hσωs FiveCert.hcw1_mul
  have hcw2 : cubicToZModPow 5 1 1 11
      ((ω : CubicPadicInt 5 1 1) * σ (σ (↑ω⁻¹ : CubicPadicInt 5 1 1))) =
      FiveCert.P.cw₂.toCubic (5 ^ 11) (PadicInt.toZModPow 11 1) (PadicInt.toZModPow 11 1) := by
    let u := Units.map (σ.trans σ).toMonoidHom ω
    have hu_inv : (↑u⁻¹ : CubicPadicInt 5 1 1) = σ (σ (↑ω⁻¹ : CubicPadicInt 5 1 1)) := by
      simp [u]
    rw [← hu_inv]
    exact cubicToZModPow_mul_inv_eq hnc_s hnc_s ω_val u _ _ _ hωs hσ2ωs FiveCert.hcw2_mul
  -- Finite automorphism group `H = ⟨diagConjAut ω, tau2Aut⟩`
  have hfinH : Finite (Subgroup.closure
      ({diagConjAut σ hσ.2.1 1 ω, tau2Aut σ hσ.1 hσ.2.1 1} :
        Set (MulAut (SL1D3GammaK 5 1 1 σ 1)))) := by
    refine finite_closure_pair_of_semidirect _ _ (N := 31) (r := 5) (by omega) ?_ ?_ ?_
    · rw [diagConjAut_pow]
      refine diagConjAut_ofBase σ hσ.1 hσ.2.1 1 (ω ^ 31) 1 ?_
      change ω_val ^ 31 = CubicRing.ofBase 1
      rw [hω31]; rfl
    · exact tau2Aut_pow_three σ hσ.1 hσ.2.1 1
    · rw [tau2Aut_mul_diagConjAut, diagConjAut_pow]
      have hσωu : Units.map σ.toMonoidHom ω = ω ^ 5 := by
        apply Units.ext; simpa [ω, unitOfPowEqOne] using hσω
      rw [hσωu]
  have htr : (1 : CubicPadicInt 5 1 1) + σ 1 + σ (σ 1) = CubicRing.ofBase (3 : ℤ_[5]) := by
    rw [map_one, map_one]
    refine CubicRing.ext ?_ ?_ ?_ <;> simp [CubicRing.ofBase]
    norm_num
  have htr_unit : IsUnit (3 : ℤ_[5]) := by
    rw [padicInt_isUnit_iff_toZModPow_one_ne_zero, map_ofNat]
    exact mod5_cert_checks.2.2.2.2.2.2.1
  exact not_diffuse_of_nat_cert σ hσ hfix ω 1 5 11 le_rfl (by omega) (by omega) hfinH
    FiveCert.P rfl 48828124 48828124 FiveCert.nc0R1 FiveCert.nc1R1
    hnc_s hnc_s (by simpa using zmod_cast_five.2.1) (by simpa using zmod_cast_five.2.2)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    1 3 htr htr_unit drop_zero_spec hσw hσw2 hcw1 hcw2
    FiveCert.x0 FiveCert.J FiveCert.B FiveCert.evalWit FiveCert.jacWit
    FiveCert.hF FiveCert.hJ FiveCert.hJB FiveCert.hcong
    ⟨0, by omega⟩ ⟨0, by omega⟩ FiveCert.hg_nz FiveCert.hh_nz

end Collision.D3.Proof
end
