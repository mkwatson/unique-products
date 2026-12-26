/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Uniform.D3.Statement
public import Order.Uniform.D3.SevenK1Data
public import Order.Uniform.D3.SevenPolyData
public import Order.Uniform.D3.SevenPolyApprox
public import Order.Uniform.D3.SevenBifurc
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Non-Diffuseness and Non-Left-Orderability of `SL₁^k(𝒪_{D₃})` at `p = 7` (All `k ≥ 1`)

We prove Theorem 4 (`sl1D3GammaK_seven_not_diffuse`) for every Frobenius lift `σ` on
`ℤ₇[w] / (w³ - 2)` and every congruence depth `k ≥ 1`, together with Corollary 8
(`sl1D3GammaK_seven_not_isLeftOrderable`):

* For `k = 1`, we verify the finite-precision `7`-adic Newton certificate in `Order/Uniform/D3/SevenK1Data.lean`
  (`r = 7`, `s = 15`).
* For all `k ≥ 2`, we lift the kernel-verified exact degree-7 formal power series solution
  `v_poly(X₀, X₁)` in `ℤ[ζ, r][X₀, X₁] / (X₀, X₁)⁸` (`Order/Uniform/D3/SevenPolyData.lean`) via a single
  `27`-dimensional `r = 0, s = 1` Newton step in `MvPolynomial (Fin 27) ℤ_[7]` with the shifted
  chain lengths `L_k ≡ L_∞ - 9 · 7^{6k}` and `M_k ≡ M_∞ + 2 · 7^{6k} (mod 7^{7k+2})`.
-/

@[expose] public section

namespace Collision.D3.Proof

open Finset

/-! ### Part 1: Shared `p = 7` Automorphism Setup (`H ≅ C₃ × C₃`) -/

/-- The unit `ω = w` in `ℤ₇[w] / (w³ - 2)` (`w³ = 2`, a unit in `ℤ_[7]`). -/
private noncomputable def omegaSeven [Fact (Nat.Prime 7)] : (CubicPadicInt 7 (-2) 0)ˣ :=
  let u2 := isUnit_two_padic7.unit
  { val := CubicRing.gen
    inv := CubicRing.ofBase (↑u2⁻¹ : ℤ_[7]) * CubicRing.gen ^ 2
    val_inv := by
      have h2 : (2 : ℤ_[7]) * (↑u2⁻¹ : ℤ_[7]) = 1 := by simp [u2]
      refine CubicRing.ext ?_ ?_ ?_
      · simp only [CubicRing.mul_a₀, CubicRing.mul_a₁, CubicRing.mul_a₂, CubicRing.gen,
          CubicRing.ofBase, pow_two, CubicRing.one_a₀]
        linear_combination h2
      · simp [CubicRing.gen, CubicRing.ofBase, pow_two]
      · simp [CubicRing.gen, CubicRing.ofBase, pow_two]
    inv_val := by
      have h2 : (↑u2⁻¹ : ℤ_[7]) * (2 : ℤ_[7]) = 1 := by simp [u2]
      refine CubicRing.ext ?_ ?_ ?_
      · simp only [CubicRing.mul_a₀, CubicRing.mul_a₁, CubicRing.mul_a₂, CubicRing.gen,
          CubicRing.ofBase, pow_two, CubicRing.one_a₀]
        linear_combination h2
      · simp [CubicRing.gen, CubicRing.ofBase, pow_two]
      · simp [CubicRing.gen, CubicRing.ofBase, pow_two] }

private theorem seven_cw1_cw2 [Fact (Nat.Prime 7)]
    (σ : CubicPadicInt 7 (-2) 0 ≃+* CubicPadicInt 7 (-2) 0)
    (hσ : IsFrobeniusLift 7 (-2) 0 σ)
    {ζ : ℤ_[7]} (hζ3 : ζ ^ 3 = 1) (hζmod : PadicInt.toZModPow 1 ζ = 4) :
    ((omegaSeven : CubicPadicInt 7 (-2) 0) * σ (↑omegaSeven⁻¹ : CubicPadicInt 7 (-2) 0) =
      CubicRing.ofBase (ζ ^ 2)) ∧
    ((omegaSeven : CubicPadicInt 7 (-2) 0) * σ (σ (↑omegaSeven⁻¹ : CubicPadicInt 7 (-2) 0)) =
      CubicRing.ofBase ζ) := by
  let u2 := isUnit_two_padic7.unit
  have h2 : (2 : ℤ_[7]) * (↑u2⁻¹ : ℤ_[7]) = 1 := by
    simp [u2]
  have hinv_eq : (↑omegaSeven⁻¹ : CubicPadicInt 7 (-2) 0) = ⟨0, 0, ↑u2⁻¹⟩ := by
    refine CubicRing.ext ?_ ?_ ?_ <;>
      simp [omegaSeven, u2, CubicRing.gen, CubicRing.ofBase, pow_two]
  have hσ_app := fun x ↦ frobeniusLift_seven_apply σ hσ hζ3 hζmod x
  constructor
  · rw [hinv_eq, hσ_app]
    refine CubicRing.ext ?_ ?_ ?_ <;>
      simp [omegaSeven, CubicRing.gen, CubicRing.ofBase]
    linear_combination ζ ^ 2 * h2
  · rw [hinv_eq, hσ_app, hσ_app]
    refine CubicRing.ext ?_ ?_ ?_ <;>
      simp [omegaSeven, CubicRing.gen, CubicRing.ofBase]
    linear_combination ζ * h2 + 2 * ↑u2⁻¹ * ζ * hζ3

private theorem seven_hfix [Fact (Nat.Prime 7)]
    (σ : CubicPadicInt 7 (-2) 0 ≃+* CubicPadicInt 7 (-2) 0)
    (hσ : IsFrobeniusLift 7 (-2) 0 σ)
    {ζ : ℤ_[7]} (hζ3 : ζ ^ 3 = 1) (hζmod : PadicInt.toZModPow 1 ζ = 4) :
    ∀ z : CubicPadicInt 7 (-2) 0, σ z = z → z = CubicRing.ofBase z.a₀ := by
  intro z hz
  rw [frobeniusLift_seven_apply σ hσ hζ3 hζmod z] at hz
  have h1 : (ζ - 1) * z.a₁ = 0 := by
    have := congrArg CubicRing.a₁ hz; dsimp at this; linear_combination this
  have h2 : (ζ ^ 2 - 1) * z.a₂ = 0 := by
    have := congrArg CubicRing.a₂ hz; dsimp at this; linear_combination this
  have hζ1 : ζ - 1 ≠ 0 := by
    intro h0
    have := congrArg (PadicInt.toZModPow 1) h0
    simp only [map_sub, hζmod, map_one, map_zero] at this
    exact mod7_basic_checks.2.2.2.2.1 this
  have hζ2 : ζ ^ 2 - 1 ≠ 0 := by
    intro h0
    have := congrArg (PadicInt.toZModPow 1) h0
    simp only [map_sub, map_pow, hζmod, map_one, map_zero] at this
    exact mod7_basic_checks.2.2.2.2.2.1 this
  have ha1 : z.a₁ = 0 := (mul_eq_zero.mp h1).resolve_left hζ1
  have ha2 : z.a₂ = 0 := (mul_eq_zero.mp h2).resolve_left hζ2
  refine CubicRing.ext ?_ ?_ ?_ <;> simp [CubicRing.ofBase, ha1, ha2]

private theorem seven_hfinH [Fact (Nat.Prime 7)]
    (σ : CubicPadicInt 7 (-2) 0 ≃+* CubicPadicInt 7 (-2) 0)
    (hσ : IsFrobeniusLift 7 (-2) 0 σ)
    {ζ : ℤ_[7]} (hζ3 : ζ ^ 3 = 1) (hζmod : PadicInt.toZModPow 1 ζ = 4) (k : ℕ) :
    Finite (Subgroup.closure
      ({diagConjAut σ hσ.2.1 k omegaSeven, tau2Aut σ hσ.1 hσ.2.1 k} :
        Set (MulAut (SL1D3GammaK 7 (-2) 0 σ k)))) := by
  refine finite_closure_pair_of_semidirect _ _ (N := 3) (r := 1) (by omega) ?_ ?_ ?_
  · rw [diagConjAut_pow]
    refine diagConjAut_ofBase σ hσ.1 hσ.2.1 k (omegaSeven ^ 3) 2 ?_
    change (CubicRing.gen : CubicPadicInt 7 (-2) 0) ^ 3 = CubicRing.ofBase 2
    refine CubicRing.ext ?_ ?_ ?_ <;> simp [CubicRing.gen, CubicRing.ofBase, pow_succ]
  · exact tau2Aut_pow_three σ hσ.1 hσ.2.1 k
  · rw [tau2Aut_mul_diagConjAut]
    change diagConjAut σ hσ.2.1 k (Units.map σ.toMonoidHom omegaSeven) *
        tau2Aut σ hσ.1 hσ.2.1 k =
      diagConjAut σ hσ.2.1 k omegaSeven * tau2Aut σ hσ.1 hσ.2.1 k
    refine congrArg (· * tau2Aut σ hσ.1 hσ.2.1 k) ?_
    let ζu : (CubicPadicInt 7 (-2) 0)ˣ := unitOfPowEqOne (N := 3) (by omega) (by
      have : (CubicRing.ofBase (c₀ := (-2 : ℤ_[7])) (c₁ := 0) ζ) ^ 3 =
          CubicRing.ofBase (ζ ^ 3) :=
        ((CubicRing.ofBaseHom (R := ℤ_[7]) (c₀ := -2) (c₁ := 0)).map_pow ζ 3).symm
      rw [this, hζ3]; rfl)
    have hσω : Units.map σ.toMonoidHom omegaSeven = ζu * omegaSeven := by
      apply Units.ext
      change σ CubicRing.gen = CubicRing.ofBase ζ * CubicRing.gen
      rw [frobeniusLift_seven_apply σ hσ hζ3 hζmod]
      refine CubicRing.ext ?_ ?_ ?_ <;> simp [CubicRing.gen, CubicRing.ofBase]
    have hζ_id : diagConjAut σ hσ.2.1 k ζu = 1 :=
      diagConjAut_ofBase σ hσ.1 hσ.2.1 k ζu ζ rfl
    rw [hσω, diagConjAut_mul, hζ_id, one_mul]

private theorem seven_htr [Fact (Nat.Prime 7)]
    (σ : CubicPadicInt 7 (-2) 0 ≃+* CubicPadicInt 7 (-2) 0) :
    (1 : CubicPadicInt 7 (-2) 0) + σ 1 + σ (σ 1) = CubicRing.ofBase (3 : ℤ_[7]) := by
  rw [map_one, map_one]
  refine CubicRing.ext ?_ ?_ ?_ <;> simp [CubicRing.ofBase]
  norm_num

/-! ### Part 2: Case `k = 1` via `Order/Uniform/D3/SevenK1Data.lean` -/

/-- Non-diffuseness of `SL₁¹(𝒪_{D₃})` at `p = 7` (`k = 1`). -/
theorem sl1D3GammaK_seven_k1_not_diffuse [Fact (Nat.Prime 7)]
    (σ : CubicPadicInt 7 (-2) 0 ≃+* CubicPadicInt 7 (-2) 0)
    (hσ : IsFrobeniusLift 7 (-2) 0 σ) :
    ¬ Collision.Diffuse (SL1D3GammaK 7 (-2) 0 σ 1) := by
  obtain ⟨ζ, hζ2, hζ3, hζmod⟩ := exists_zeta_seven
  have hζ15 : PadicInt.toZModPow 15 ζ = (SevenK1Cert.zetaS : ZMod (7 ^ 15)) := by
    let z0 : ℤ_[7] := (SevenK1Cert.zetaS : ℤ_[7])
    have hz0_root : (7 : ℤ_[7]) ^ 15 ∣ (z0 ^ 2 + z0 + 1) := by
      exact (toZModPow_eq_zero_iff_dvd (p := 7) 15 _).mp (by
        simp only [z0, map_add, map_pow, map_natCast, map_one]
        have hrem := SevenK1Cert.hzeta.1
        have hcast : ((SevenK1Cert.zetaS * SevenK1Cert.zetaS + SevenK1Cert.zetaS + 1 : ℕ) :
            ZMod (7 ^ 15)) = 0 := by
          rw [ZMod.natCast_eq_zero_iff]
          exact Nat.dvd_of_mod_eq_zero hrem
        simpa [pow_two] using hcast)
    have hz0_mod1 : PadicInt.toZModPow 1 z0 = 4 := by
      have hrem := SevenK1Cert.hzeta.2.2
      simp only [z0, map_natCast]
      have : (SevenK1Cert.zetaS : ZMod (7 ^ 1)) =
          ((SevenK1Cert.zetaS % 7 : ℕ) : ZMod (7 ^ 1)) :=
        (ZMod.natCast_mod SevenK1Cert.zetaS 7).symm
      rw [this, hrem]; rfl
    have hunit : IsUnit (ζ + z0 + 1) := by
      rw [padicInt_isUnit_iff_toZModPow_one_ne_zero]
      simp only [map_add, hζmod, hz0_mod1, map_one]
      exact mod7_basic_checks.2.2.2.2.2.2.1
    have hfact : (ζ + z0 + 1) * (ζ - z0) = -(z0 ^ 2 + z0 + 1) := by
      linear_combination hζ2
    have hdvd : (7 : ℤ_[7]) ^ 15 ∣ (ζ - z0) := by
      obtain ⟨u, hu⟩ := hunit
      obtain ⟨q, hq⟩ := dvd_neg.mpr hz0_root
      rw [← hfact] at hq
      refine ⟨↑u⁻¹ * q, ?_⟩
      have h1 := congrArg (fun x ↦ (↑u⁻¹ : ℤ_[7]) * x) hq
      rw [← mul_assoc, ← hu, Units.inv_mul, one_mul] at h1
      rw [h1]; ring
    have h0 := (toZModPow_eq_zero_iff_dvd 15 (ζ - z0)).mpr hdvd
    rw [map_sub] at h0
    simpa [z0] using sub_eq_zero.mp h0
  have hζ2_15 : PadicInt.toZModPow 15 (ζ ^ 2) = (SevenK1Cert.zeta2S : ZMod (7 ^ 15)) := by
    rw [map_pow, hζ15, pow_two]
    have hrem := SevenK1Cert.hzeta.2.1
    have : ((SevenK1Cert.zetaS * SevenK1Cert.zetaS : ℕ) : ZMod (7 ^ 15)) =
        (SevenK1Cert.zeta2S : ZMod (7 ^ 15)) := by
      rw [← ZMod.natCast_mod, hrem]
    simpa using this
  have hσ_app := fun x ↦ frobeniusLift_seven_apply σ hσ hζ3 hζmod x
  have hσw : cubicToZModPow 7 (-2) 0 15 (σ CubicRing.gen) =
      SevenK1Cert.P.σw.toCubic (7 ^ 15) (PadicInt.toZModPow 15 (-2)) (PadicInt.toZModPow 15 0) := by
    rw [hσ_app]
    refine CubicRing.ext ?_ ?_ ?_ <;>
      simp [cubicToZModPow, CubicRing.map, CubicRing.gen, CubNat.toCubic, SevenK1Cert.P, hζ15,
        SevenK1Cert.zetaS]
  have hσw2 : cubicToZModPow 7 (-2) 0 15 (σ (CubicRing.gen ^ 2)) =
      SevenK1Cert.P.σw2.toCubic (7 ^ 15) (PadicInt.toZModPow 15 (-2))
        (PadicInt.toZModPow 15 0) := by
    have hgen2 : (CubicRing.gen : CubicPadicInt 7 (-2) 0) ^ 2 = ⟨0, 0, 1⟩ := by
      refine CubicRing.ext ?_ ?_ ?_ <;> simp [CubicRing.gen, pow_two]
    rw [hgen2, hσ_app]
    refine CubicRing.ext ?_ ?_ ?_ <;>
      simp [cubicToZModPow, CubicRing.map, CubNat.toCubic, SevenK1Cert.P, hζ2_15,
        SevenK1Cert.zeta2S]
  obtain ⟨hcw1_eq, hcw2_eq⟩ := seven_cw1_cw2 σ hσ hζ3 hζmod
  have hcw1 : cubicToZModPow 7 (-2) 0 15
      ((omegaSeven : CubicPadicInt 7 (-2) 0) * σ (↑omegaSeven⁻¹ : CubicPadicInt 7 (-2) 0)) =
      SevenK1Cert.P.cw₁.toCubic (7 ^ 15) (PadicInt.toZModPow 15 (-2))
        (PadicInt.toZModPow 15 0) := by
    rw [hcw1_eq]
    refine CubicRing.ext ?_ ?_ ?_ <;>
      simp [cubicToZModPow, CubicRing.map, CubicRing.ofBase, CubNat.toCubic, SevenK1Cert.P, hζ2_15,
        SevenK1Cert.zeta2S]
  have hcw2 : cubicToZModPow 7 (-2) 0 15
      ((omegaSeven : CubicPadicInt 7 (-2) 0) * σ (σ (↑omegaSeven⁻¹ : CubicPadicInt 7 (-2) 0))) =
      SevenK1Cert.P.cw₂.toCubic (7 ^ 15) (PadicInt.toZModPow 15 (-2))
        (PadicInt.toZModPow 15 0) := by
    rw [hcw2_eq]
    refine CubicRing.ext ?_ ?_ ?_ <;>
      simp [cubicToZModPow, CubicRing.map, CubicRing.ofBase, CubNat.toCubic, SevenK1Cert.P, hζ15,
        SevenK1Cert.zetaS]
  have hnc0_s : ((2 : ℕ) : ZMod (7 ^ 15)) = -PadicInt.toZModPow 15 (-2 : ℤ_[7]) := by
    rw [map_neg, map_ofNat, neg_neg]; rfl
  have hnc0_r1 : ((2 : ℕ) : ZMod (7 ^ 8)) = -PadicInt.toZModPow 8 (-2 : ℤ_[7]) := by
    rw [map_neg, map_ofNat, neg_neg]; rfl
  exact not_diffuse_of_nat_cert σ hσ (seven_hfix σ hσ hζ3 hζmod) omegaSeven 1 7 15
    le_rfl (by omega) (by omega) (seven_hfinH σ hσ hζ3 hζmod 1)
    SevenK1Cert.P rfl 2 0 2 0 hnc0_s (by simp) hnc0_r1 (by simp)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    1 3 (seven_htr σ) isUnit_three_padic7 drop_zero_spec hσw hσw2 hcw1 hcw2
    SevenK1Cert.x0 SevenK1Cert.J SevenK1Cert.B SevenK1Cert.evalWit SevenK1Cert.jacWit
    SevenK1Cert.hF SevenK1Cert.hJ SevenK1Cert.hJB SevenK1Cert.hcong
    ⟨0, by omega⟩ ⟨0, by omega⟩ SevenK1Cert.hg_nz SevenK1Cert.hh_nz

/-! ### Part 3: Case `k ≥ 2` via `MvPolynomial (Fin 27) ℤ_[7]` Newton Lift -/

private theorem mod7_LM_checks :
    ((4 : ZMod (7 ^ 1)) * (1 - 3 * 4 + 1) = 2) ∧
    ((4 : ZMod (7 ^ 1)) * (1 - 3 * 4 - 1) = 1) ∧
    ((1 : ZMod (7 ^ 1)) - 4 * 1 * 1 = 4) ∧
    (-(3 : ZMod (7 ^ 1)) = 4) ∧
    ((4 : ZMod (7 ^ 1)) * 2 - 1 = 0) ∧
    ((4 : ZMod (7 ^ 1)) * 6 + 4 = 0) ∧
    ((6 : ZMod (7 ^ 1)) * 6 - 1 = 0) ∧
    ((1 : ZMod (7 ^ 1)) ≠ 0) := by
  decide

private theorem poly27Eval_congr_c {S : Type*} [CommRing S] {c₀ c₁ c₀' c₁' : S}
    (hc₀ : c₀ = c₀') (hc₁ : c₁ = c₁')
    (P : Poly27Params S c₀ c₁) (P' : Poly27Params S c₀' c₁')
    (hπ : P.π = P'.π)
    (hσw : P.σw.a₀ = P'.σw.a₀ ∧ P.σw.a₁ = P'.σw.a₁ ∧ P.σw.a₂ = P'.σw.a₂)
    (hσw2 : P.σw2.a₀ = P'.σw2.a₀ ∧ P.σw2.a₁ = P'.σw2.a₁ ∧ P.σw2.a₂ = P'.σw2.a₂)
    (hcw1 : P.cw₁.a₀ = P'.cw₁.a₀ ∧ P.cw₁.a₁ = P'.cw₁.a₁ ∧ P.cw₁.a₂ = P'.cw₁.a₂)
    (hcw2 : P.cw₂.a₀ = P'.cw₂.a₀ ∧ P.cw₂.a₁ = P'.cw₂.a₁ ∧ P.cw₂.a₂ = P'.cw₂.a₂)
    (hL : P.L = P'.L) (hM : P.M = P'.M)
    (hm1 : P.m₁ = P'.m₁) (hm2 : P.m₂ = P'.m₂) (hn1 : P.n₁ = P'.n₁) (hn2 : P.n₂ = P'.n₂)
    (hdrop : P.dropIdx = P'.dropIdx)
    (v : Fin 27 → S) (i : Fin 27) :
    poly27Eval P v i = poly27Eval P' v i := by
  subst hc₀ hc₁
  have hP : P = P' := by
    cases P; cases P'
    simp only at hπ hσw hσw2 hcw1 hcw2 hL hM hm1 hm2 hn1 hn2 hdrop
    congr 1
    · exact CubicRing.ext hσw.1 hσw.2.1 hσw.2.2
    · exact CubicRing.ext hσw2.1 hσw2.2.1 hσw2.2.2
    · exact CubicRing.ext hcw1.1 hcw1.2.1 hcw1.2.2
    · exact CubicRing.ext hcw2.1 hcw2.2.1 hcw2.2.2
  rw [hP]

private theorem poly27Jac_congr_c {S : Type*} [CommRing S] {c₀ c₁ c₀' c₁' : S}
    (hc₀ : c₀ = c₀') (hc₁ : c₁ = c₁')
    (P : Poly27Params S c₀ c₁) (P' : Poly27Params S c₀' c₁')
    (hπ : P.π = P'.π)
    (hσw : P.σw.a₀ = P'.σw.a₀ ∧ P.σw.a₁ = P'.σw.a₁ ∧ P.σw.a₂ = P'.σw.a₂)
    (hσw2 : P.σw2.a₀ = P'.σw2.a₀ ∧ P.σw2.a₁ = P'.σw2.a₁ ∧ P.σw2.a₂ = P'.σw2.a₂)
    (hcw1 : P.cw₁.a₀ = P'.cw₁.a₀ ∧ P.cw₁.a₁ = P'.cw₁.a₁ ∧ P.cw₁.a₂ = P'.cw₁.a₂)
    (hcw2 : P.cw₂.a₀ = P'.cw₂.a₀ ∧ P.cw₂.a₁ = P'.cw₂.a₁ ∧ P.cw₂.a₂ = P'.cw₂.a₂)
    (hL : P.L = P'.L) (hM : P.M = P'.M)
    (hm1 : P.m₁ = P'.m₁) (hm2 : P.m₂ = P'.m₂) (hn1 : P.n₁ = P'.n₁) (hn2 : P.n₂ = P'.n₂)
    (hdrop : P.dropIdx = P'.dropIdx)
    (v : Fin 27 → S) (i j : Fin 27) :
    poly27Jac P v i j = poly27Jac P' v i j := by
  subst hc₀ hc₁
  have hP : P = P' := by
    cases P; cases P'
    simp only at hπ hσw hσw2 hcw1 hcw2 hL hM hm1 hm2 hn1 hn2 hdrop
    congr 1
    · exact CubicRing.ext hσw.1 hσw.2.1 hσw.2.2
    · exact CubicRing.ext hσw2.1 hσw2.2.1 hσw2.2.2
    · exact CubicRing.ext hcw1.1 hcw1.2.1 hcw1.2.2
    · exact CubicRing.ext hcw2.1 hcw2.2.1 hcw2.2.2
  rw [hP]

private theorem map_poly27Eval_seven {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (ζ : R) (L M : ℕ) (v : Fin 27 → R) (i : Fin 27) :
    f (poly27Eval (sevenPoly27Params ζ L M) v i) =
      poly27Eval (sevenPoly27Params (f ζ) L M) (fun t ↦ f (v t)) i := by
  rw [map_poly27Eval]
  exact poly27Eval_congr_c (by simp [map_ofNat]) (by simp)
    ((sevenPoly27Params ζ L M).map f) (sevenPoly27Params (f ζ) L M)
    (by simp [Poly27Params.map, sevenPoly27Params, map_ofNat])
    (by simp [Poly27Params.map, sevenPoly27Params, CubicRing.map])
    (by simp [Poly27Params.map, sevenPoly27Params, CubicRing.map])
    (by simp [Poly27Params.map, sevenPoly27Params, CubicRing.map, CubicRing.ofBase])
    (by simp [Poly27Params.map, sevenPoly27Params, CubicRing.map, CubicRing.ofBase])
    rfl rfl rfl rfl rfl rfl rfl (fun t ↦ f (v t)) i

private theorem map_poly27Jac_seven {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (ζ : R) (L M : ℕ) (v : Fin 27 → R) (i j : Fin 27) :
    f (poly27Jac (sevenPoly27Params ζ L M) v i j) =
      poly27Jac (sevenPoly27Params (f ζ) L M) (fun t ↦ f (v t)) i j := by
  rw [map_poly27Jac]
  exact poly27Jac_congr_c (by simp [map_ofNat]) (by simp)
    ((sevenPoly27Params ζ L M).map f) (sevenPoly27Params (f ζ) L M)
    (by simp [Poly27Params.map, sevenPoly27Params, map_ofNat])
    (by simp [Poly27Params.map, sevenPoly27Params, CubicRing.map])
    (by simp [Poly27Params.map, sevenPoly27Params, CubicRing.map])
    (by simp [Poly27Params.map, sevenPoly27Params, CubicRing.map, CubicRing.ofBase])
    (by simp [Poly27Params.map, sevenPoly27Params, CubicRing.map, CubicRing.ofBase])
    rfl rfl rfl rfl rfl rfl rfl (fun t ↦ f (v t)) i j

private theorem map_linDeriv7 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (ζ L M : R) (dv : Fin 27 → R) (i : Fin 27) :
    f (linDeriv7 ζ L M dv i) = linDeriv7 (f ζ) (f L) (f M) (fun t ↦ f (dv t)) i := by
  let lCub : CubicRing R (-2) 0 → CubicRing S (-2) 0 := fun x ↦ ⟨f x.a₀, f x.a₁, f x.a₂⟩
  let lCyc : Cyc3 R (-2) 0 → Cyc3 S (-2) 0 := fun X ↦ ⟨lCub X.a, lCub X.b, lCub X.c⟩
  have hCub_add : ∀ x y, lCub (x + y) = lCub x + lCub y := fun x y ↦ by
    refine CubicRing.ext ?_ ?_ ?_ <;> simp [lCub]
  have hCub_sub : ∀ x y, lCub (x - y) = lCub x - lCub y := fun x y ↦ by
    refine CubicRing.ext ?_ ?_ ?_ <;> simp [lCub]
  have hCub_mul : ∀ x y, lCub (x * y) = lCub x * lCub y := fun x y ↦ by
    refine CubicRing.ext ?_ ?_ ?_ <;> simp [lCub, map_ofNat]
  have hCub_sig : ∀ a b x, lCub (Cyc3.applySig a b x) =
      Cyc3.applySig (lCub a) (lCub b) (lCub x) := fun a b x ↦ by
    refine CubicRing.ext ?_ ?_ ?_ <;> simp [lCub, Cyc3.applySig]
  have hCyc_add : ∀ X Y, lCyc (Cyc3.add X Y) = Cyc3.add (lCyc X) (lCyc Y) := fun X Y ↦ by
    refine Cyc3.ext ?_ ?_ ?_ <;> simp [lCyc, Cyc3.add, hCub_add]
  have hCyc_sub : ∀ X Y, lCyc (Cyc3.sub X Y) = Cyc3.sub (lCyc X) (lCyc Y) := fun X Y ↦ by
    refine Cyc3.ext ?_ ?_ ?_ <;> simp [lCyc, Cyc3.sub, hCub_sub]
  have hCyc_smul : ∀ a X, lCyc (Cyc3.smul a X) = Cyc3.smul (f a) (lCyc X) := fun a X ↦ by
    refine Cyc3.ext ?_ ?_ ?_ <;> refine CubicRing.ext ?_ ?_ ?_ <;>
      simp [lCyc, lCub, Cyc3.smul, CubicRing.ofBase]
  have hCyc_tau1 : ∀ c1 c2 X,
      lCyc (Cyc3.tau1 c1 c2 X) = Cyc3.tau1 (lCub c1) (lCub c2) (lCyc X) := fun c1 c2 X ↦ by
    refine Cyc3.ext ?_ ?_ ?_ <;> simp [lCyc, Cyc3.tau1, hCub_mul]
  have hCyc_tau2 : ∀ a b X,
      lCyc (Cyc3.tau2 a b X) = Cyc3.tau2 (lCub a) (lCub b) (lCyc X) := fun a b X ↦ by
    refine Cyc3.ext ?_ ?_ ?_ <;> simp [lCyc, Cyc3.tau2, hCub_sig]
  have hUnp : ∀ (off : ℕ) (hoff : off + 8 < 27),
      lCyc (unpackCyc3 (c₀ := (-2 : R)) (c₁ := 0) dv off hoff false) =
        unpackCyc3 (c₀ := (-2 : S)) (c₁ := 0) (fun t ↦ f (dv t)) off hoff false := by
    intro off hoff
    refine Cyc3.ext ?_ ?_ ?_ <;> refine CubicRing.ext ?_ ?_ ?_ <;>
      simp [lCyc, lCub, unpackCyc3]
  have hFin9 : ∀ (X : Cyc3 R (-2) 0) (idx : Fin 9),
      f (cyc3ToFin9 X idx) = cyc3ToFin9 (lCyc X) idx := fun X idx ↦ by
    fin_cases idx <;> rfl
  have hlCub_ofBase : ∀ a : R, lCub (CubicRing.ofBase a) = CubicRing.ofBase (f a) := fun a ↦ by
    refine CubicRing.ext ?_ ?_ ?_ <;> simp [lCub, CubicRing.ofBase]
  have hlCub_sig1 : lCub ⟨0, ζ, 0⟩ = ⟨0, f ζ, 0⟩ := by
    refine CubicRing.ext ?_ ?_ ?_ <;> simp [lCub]
  have hlCub_sig2 : lCub ⟨0, 0, ζ ^ 2⟩ = ⟨0, 0, f ζ ^ 2⟩ := by
    refine CubicRing.ext ?_ ?_ ?_ <;> simp [lCub]
  simp only [linDeriv7, pack27]
  split_ifs
  · rw [hFin9, hCyc_sub, hCyc_tau1, hCyc_add, hCyc_add, hUnp, hUnp, hUnp,
      hlCub_ofBase, hlCub_ofBase, map_pow]
  · rw [hFin9, hCyc_sub, hCyc_add, hCyc_add, hCyc_smul, hCyc_tau2, hCyc_add, hCyc_smul,
      hUnp, hUnp, hUnp, hlCub_sig1, hlCub_sig2, map_ofNat]
  · rw [hFin9, hCyc_sub, hCyc_add, hCyc_smul, hCyc_tau1, hCyc_tau2, hCyc_add, hCyc_add,
      hCyc_smul, hUnp, hUnp, hUnp, hlCub_ofBase, hlCub_ofBase, hlCub_sig1, hlCub_sig2, map_pow,
      map_ofNat]
  · simp [map_ofNat]
  · simp [map_ofNat]
  · simp [map_ofNat]

private theorem map_linJac7 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (ζ L M : R) (i j : Fin 27) :
    f (linJac7 ζ L M i j) = linJac7 (f ζ) (f L) (f M) i j := by
  have h := map_linDeriv7 f ζ L M (fun t ↦ if t = j then 1 else 0) i
  have harg : (fun t : Fin 27 ↦ f (if t = j then (1 : R) else 0)) =
      (fun t ↦ if t = j then (1 : S) else 0) := by
    funext t; split_ifs <;> simp
  simpa only [linJac7, harg] using h

private theorem sum_mul_neg_sum {R : Type*} [CommRing R] {n : ℕ}
    (a : Fin n → R) (b : Fin n → Fin n → R) (v : Fin n → R) :
    ∑ m : Fin n, a m * -(∑ l : Fin n, b m l * v l) =
      -∑ l : Fin n, (∑ m : Fin n, a m * b m l) * v l := by
  simp only [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ (mul_assoc _ _ _).symm

private theorem sum_block_cancel {R : Type*} [CommRing R] {n : ℕ}
    (a : Fin n → R) (b : Fin n → Fin n → R) (v : Fin n → R)
    (i : Fin n) (hinv : ∀ l : Fin n, ∑ m : Fin n, a m * b m l = if i = l then 1 else 0) :
    v i + ∑ m : Fin n, a m * -(∑ l : Fin n, b m l * v l) = 0 := by
  rw [sum_mul_neg_sum]
  have h : ∑ l : Fin n, (∑ m : Fin n, a m * b m l) * v l = v i := by
    calc ∑ l : Fin n, (∑ m : Fin n, a m * b m l) * v l
        = ∑ l : Fin n, (if i = l then 1 else 0) * v l :=
          Finset.sum_congr rfl fun l _ ↦ by rw [hinv l]
      _ = v i := by simp [ite_mul]
  rw [h, add_neg_cancel]

private theorem sum_fin27_split {R : Type*} [CommRing R] (f : Fin 27 → R) :
    ∑ t : Fin 27, f t =
      (∑ b : Fin 2, f ⟨b.1, by omega⟩) + ∑ m : Fin 25, f ⟨m.1 + 2, by omega⟩ := by
  have h27 : ∑ t : Fin 27, f t =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ +
      (f ⟨2, by omega⟩ + f ⟨3, by omega⟩ + f ⟨4, by omega⟩ + f ⟨5, by omega⟩ +
       f ⟨6, by omega⟩ + f ⟨7, by omega⟩ + f ⟨8, by omega⟩ + f ⟨9, by omega⟩ +
       f ⟨10, by omega⟩ + f ⟨11, by omega⟩ + f ⟨12, by omega⟩ + f ⟨13, by omega⟩ +
       f ⟨14, by omega⟩ + f ⟨15, by omega⟩ + f ⟨16, by omega⟩ + f ⟨17, by omega⟩ +
       f ⟨18, by omega⟩ + f ⟨19, by omega⟩ + f ⟨20, by omega⟩ + f ⟨21, by omega⟩ +
       f ⟨22, by omega⟩ + f ⟨23, by omega⟩ + f ⟨24, by omega⟩ + f ⟨25, by omega⟩ +
       f ⟨26, by omega⟩) := by
    simp [Fin.sum_univ_succ]; ring
  rw [h27]; congr 1
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_succ]; ring

private theorem seven_ge2_newton_root [Fact (Nat.Prime 7)]
    (R₂ : Fin 25 → MvPolynomial (Fin 2) ℤ_[7])
    (A_mat : Fin 25 → Fin 25 → ℤ_[7])
    (hA_mod1 : ∀ i m : Fin 25,
      PadicInt.toZModPow 1 (A_mat i m) = linJac7 (4 : ZMod 7) 2 1 (indRowIdx i) (depColIdx m))
    (Qind : Fin 25 → MvPolynomial (Fin 27) ℤ_[7])
    (Q25 Q26 : MvPolynomial (Fin 27) ℤ_[7]) :
    let ι : MvPolynomial (Fin 2) ℤ_[7] →+* MvPolynomial (Fin 27) ℤ_[7] :=
      (MvPolynomial.rename (fun a : Fin 2 ↦ (⟨a.1, by omega⟩ : Fin 27))).toRingHom
    let W : Fin 25 → MvPolynomial (Fin 27) ℤ_[7] := fun m ↦ MvPolynomial.X ⟨m.1 + 2, by omega⟩
    let Φ : Fin 27 → MvPolynomial (Fin 27) ℤ_[7] := fun i ↦
      if h1 : i.1 < 25 then
        ι (R₂ ⟨i.1, h1⟩) +
          ∑ m : Fin 25, MvPolynomial.C (A_mat ⟨i.1, h1⟩ m) * W m +
          MvPolynomial.C 7 * Qind ⟨i.1, h1⟩
      else if i.1 = 25 then
        MvPolynomial.X ⟨0, by omega⟩ -
          MvPolynomial.X ⟨0, by omega⟩ ^ 4 * MvPolynomial.X ⟨1, by omega⟩ ^ 3 +
          MvPolynomial.C 7 * Q25
      else
        MvPolynomial.X ⟨0, by omega⟩ ^ 6 * MvPolynomial.X ⟨1, by omega⟩ -
          MvPolynomial.X ⟨1, by omega⟩ + MvPolynomial.C 7 * Q26
    ∃ z_star : Fin 27 → ℤ_[7],
      (∀ i : Fin 27, MvPolynomial.eval z_star (Φ i) = 0) ∧
      PadicInt.toZModPow 1 (z_star ⟨0, by omega⟩) = 1 := by
  dsimp only
  let ι : MvPolynomial (Fin 2) ℤ_[7] →+* MvPolynomial (Fin 27) ℤ_[7] :=
    (MvPolynomial.rename (fun a : Fin 2 ↦ (⟨a.1, by omega⟩ : Fin 27))).toRingHom
  let W : Fin 25 → MvPolynomial (Fin 27) ℤ_[7] := fun m ↦ MvPolynomial.X ⟨m.1 + 2, by omega⟩
  let Φ : Fin 27 → MvPolynomial (Fin 27) ℤ_[7] := fun i ↦
    if h1 : i.1 < 25 then
      ι (R₂ ⟨i.1, h1⟩) +
        ∑ m : Fin 25, MvPolynomial.C (A_mat ⟨i.1, h1⟩ m) * W m +
        MvPolynomial.C 7 * Qind ⟨i.1, h1⟩
    else if i.1 = 25 then
      MvPolynomial.X ⟨0, by omega⟩ -
        MvPolynomial.X ⟨0, by omega⟩ ^ 4 * MvPolynomial.X ⟨1, by omega⟩ ^ 3 +
        MvPolynomial.C 7 * Q25
    else
      MvPolynomial.X ⟨0, by omega⟩ ^ 6 * MvPolynomial.X ⟨1, by omega⟩ -
        MvPolynomial.X ⟨1, by omega⟩ + MvPolynomial.C 7 * Q26
  have hι_pderiv : ∀ (P : MvPolynomial (Fin 2) ℤ_[7]) (j : Fin 27),
      2 ≤ j.1 → MvPolynomial.pderiv j (ι P) = 0 :=
    fun P j hj ↦ pderiv_rename_two_eq_zero P j hj
  have h7z : PadicInt.toZModPow 1 (7 : ℤ_[7]) = 0 :=
    (toZModPow_eq_zero_iff_dvd (p := 7) 1 (7 : ℤ_[7])).mpr (by rw [pow_one, Nat.cast_ofNat])
  let F : (Fin 27 → ℤ_[7]) → (Fin 27 → ℤ_[7]) := fun z i ↦ MvPolynomial.eval z (Φ i)
  let J : (Fin 27 → ℤ_[7]) → Matrix (Fin 27) (Fin 27) ℤ_[7] :=
    fun z i j ↦ MvPolynomial.eval z (MvPolynomial.pderiv j (Φ i))
  let r_init : Fin 25 → ℤ_[7] := fun i ↦ MvPolynomial.eval (fun _ : Fin 2 ↦ (1 : ℤ_[7])) (R₂ i)
  let W₀ : Fin 25 → ℤ_[7] :=
    fun m ↦ -∑ l : Fin 25, (SevenPolyCert.BInd m l : ℤ_[7]) * r_init l
  let z₀ : Fin 27 → ℤ_[7] := fun a ↦ if h : a.1 < 2 then 1 else W₀ ⟨a.1 - 2, by omega⟩
  have hz0 : z₀ ⟨0, by omega⟩ = 1 := rfl
  have hz1 : z₀ ⟨1, by omega⟩ = 1 := rfl
  have hz0' : z₀ 0 = 1 := rfl
  have hz1' : z₀ 1 = 1 := rfl
  have heval_ιR₂ : ∀ i : Fin 25, MvPolynomial.eval z₀ (ι (R₂ i)) = r_init i := by
    intro i
    change MvPolynomial.eval z₀
      (MvPolynomial.rename (fun a : Fin 2 ↦ (⟨a.1, by omega⟩ : Fin 27)) (R₂ i)) = r_init i
    rw [MvPolynomial.eval_rename]
    refine congrArg (fun f ↦ MvPolynomial.eval f (R₂ i)) (funext fun a ↦ ?_)
    dsimp only [z₀, Function.comp]
    split_ifs with ha
    · rfl
    · exact absurd a.2 ha
  have hF₀ : ∀ i : Fin 27, (7 : ℤ_[7]) ^ 1 ∣ F z₀ i := by
    intro i
    refine (toZModPow_eq_zero_iff_dvd (p := 7) 1 _).mp ?_
    dsimp only [F, Φ, W]
    split_ifs with h1 h2
    · have hW_eval : ∀ m : Fin 25, z₀ ⟨m.1 + 2, by omega⟩ = W₀ m := fun m ↦ by
        dsimp only [z₀]
        split_ifs with hm
        · omega
        · congr 1
      simp only [map_add, map_sum, map_mul, MvPolynomial.eval_C, heval_ιR₂,
        MvPolynomial.eval_X, h7z, zero_mul, add_zero, hW_eval, hA_mod1]
      simp only [W₀, map_neg, map_sum, map_mul, map_natCast]
      exact sum_block_cancel (R := ZMod 7)
        (fun m ↦ linJac7 (4 : ZMod 7) 2 1 (indRowIdx ⟨i.1, h1⟩) (depColIdx m))
        (fun m l ↦ (SevenPolyCert.BInd m l : ZMod 7))
        (fun l ↦ PadicInt.toZModPow 1 (r_init l))
        ⟨i.1, h1⟩ (checkAIndInv_sound SevenPolyCert.hAIndInv ⟨i.1, h1⟩)
    · simp [hz0', hz1', h7z]
    · simp [hz0', hz1', h7z]
  have hJ_mod1_ind_W : ∀ (i m : Fin 25),
      PadicInt.toZModPow 1 (J z₀ ⟨i.1, by omega⟩ ⟨m.1 + 2, by omega⟩) =
        linJac7 (4 : ZMod 7) 2 1 (indRowIdx i) (depColIdx m) := by
    intro i m
    dsimp only [J, Φ]
    simp only [i.2, ↓reduceDIte]
    have hp0 : MvPolynomial.pderiv ⟨m.1 + 2, by omega⟩ (ι (R₂ i)) = 0 :=
      hι_pderiv (R₂ i) ⟨m.1 + 2, by omega⟩ (by dsimp; omega)
    have hW_pderiv : ∀ l : Fin 25,
        MvPolynomial.pderiv ⟨m.1 + 2, by omega⟩ (W l) = if l = m then 1 else 0 := fun l ↦ by
      dsimp only [W]
      rw [MvPolynomial.pderiv_X]
      by_cases hlm : l = m
      · subst hlm; simp [Pi.single_eq_same]
      · simp only [hlm, ↓reduceIte]
        rw [Pi.single_eq_of_ne]
        intro heq; apply hlm; ext; have := congrArg Fin.val heq; dsimp at this; omega
    simp only [map_add, hp0, zero_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul,
      map_sum, hW_pderiv, mul_ite, mul_one, mul_zero,
      MvPolynomial.eval_C, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, map_mul, h7z, add_zero]
    exact hA_mod1 i m
  have hne01 : (⟨0, by omega⟩ : Fin 27) ≠ ⟨1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  have hne10 : (⟨1, by omega⟩ : Fin 27) ≠ ⟨0, by omega⟩ := hne01.symm
  have hJ_mod1_25 : ∀ j : Fin 27,
      PadicInt.toZModPow 1 (J z₀ ⟨25, by omega⟩ j) =
        if j.1 = 0 then 4 else if j.1 = 1 then 4 else 0 := by
    intro j
    dsimp only [J, Φ]
    simp only [show ¬ (25 < 25) by omega, ↓reduceDIte, ↓reduceIte]
    have hQ : PadicInt.toZModPow 1
        (MvPolynomial.eval z₀ (MvPolynomial.pderiv j (MvPolynomial.C 7 * Q25))) = 0 := by
      simp [h7z]
    rw [map_add, map_add, map_add, hQ, add_zero]
    by_cases hj0 : j.1 = 0
    · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hj]
      simp only [↓reduceIte, map_sub, map_mul, map_pow, map_one, map_ofNat,
        MvPolynomial.pderiv_X, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
        Pi.single_eq_same, Pi.single_eq_of_ne hne10, MvPolynomial.eval_X, hz0, hz1,
        one_pow, mul_one, mul_zero, add_zero, Nat.cast_ofNat]
      exact mod7_LM_checks.2.2.1
    · by_cases hj1 : j.1 = 1
      · have hj : j = ⟨1, by omega⟩ := Fin.ext hj1
        rw [hj]
        simp only [show ¬ (1 = 0) by omega, ↓reduceIte, map_sub, map_mul, map_pow,
          map_neg, map_ofNat,
          MvPolynomial.pderiv_X, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
          Pi.single_eq_same, Pi.single_eq_of_ne hne01, MvPolynomial.eval_X, hz0, hz1,
          one_pow, mul_one, one_mul, mul_zero, zero_mul, zero_add, zero_sub, Nat.cast_ofNat]
        exact mod7_LM_checks.2.2.2.1
      · have hne0 : (⟨0, by omega⟩ : Fin 27) ≠ j := fun h ↦ hj0 (congrArg Fin.val h).symm
        have hne1 : (⟨1, by omega⟩ : Fin 27) ≠ j := fun h ↦ hj1 (congrArg Fin.val h).symm
        simp only [hj0, hj1, ↓reduceIte, map_sub, MvPolynomial.pderiv_X, MvPolynomial.pderiv_mul,
          MvPolynomial.pderiv_pow, Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne1,
          mul_zero, zero_mul, add_zero, sub_self, map_zero]
  have hJ_mod1_26 : ∀ j : Fin 27,
      PadicInt.toZModPow 1 (J z₀ ⟨26, by omega⟩ j) =
        if j.1 = 0 then 6 else 0 := by
    intro j
    dsimp only [J, Φ]
    simp only [show ¬ (26 < 25) by omega, ↓reduceDIte, show ¬ (26 = 25) by omega, ↓reduceIte]
    have hQ : PadicInt.toZModPow 1
        (MvPolynomial.eval z₀ (MvPolynomial.pderiv j (MvPolynomial.C 7 * Q26))) = 0 := by
      simp [h7z]
    rw [map_add, map_add, map_add, hQ, add_zero]
    by_cases hj0 : j.1 = 0
    · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hj]
      simp only [↓reduceIte, map_sub, map_mul, map_pow, map_ofNat,
        MvPolynomial.pderiv_X, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
        Pi.single_eq_same, Pi.single_eq_of_ne hne10, MvPolynomial.eval_X, hz0, hz1,
        one_pow, mul_one, mul_zero, add_zero, sub_zero, Nat.cast_ofNat]
    · by_cases hj1 : j.1 = 1
      · have hj : j = ⟨1, by omega⟩ := Fin.ext hj1
        rw [hj]
        simp only [show ¬ (1 = 0) by omega, ↓reduceIte, map_sub, map_pow, map_one,
          MvPolynomial.pderiv_X, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
          Pi.single_eq_same, Pi.single_eq_of_ne hne01, MvPolynomial.eval_X, hz0,
          one_pow, mul_one, mul_zero, zero_mul, zero_add, sub_self, map_zero]
      · have hne0 : (⟨0, by omega⟩ : Fin 27) ≠ j := fun h ↦ hj0 (congrArg Fin.val h).symm
        have hne1 : (⟨1, by omega⟩ : Fin 27) ≠ j := fun h ↦ hj1 (congrArg Fin.val h).symm
        simp only [hj0, ↓reduceIte, map_sub, MvPolynomial.pderiv_X, MvPolynomial.pderiv_mul,
          MvPolynomial.pderiv_pow, Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne1,
          mul_zero, zero_mul, add_zero, sub_self, map_zero]
  let C_blk : Fin 25 → Fin 2 → ℤ_[7] := fun i b ↦ J z₀ ⟨i.1, by omega⟩ ⟨b.1, by omega⟩
  let Minv : Fin 2 → Fin 2 → ℤ_[7] := fun a b ↦
    if a.1 = 0 then (if b.1 = 0 then 0 else 6) else (if b.1 = 0 then 2 else 1)
  let B_27 : Matrix (Fin 27) (Fin 27) ℤ_[7] := fun r_idx c_idx ↦
    if hr2 : r_idx.1 < 2 then
      if hc25 : c_idx.1 < 25 then 0
      else Minv ⟨r_idx.1, hr2⟩ ⟨c_idx.1 - 25, by omega⟩
    else
      if hc25 : c_idx.1 < 25 then
        (SevenPolyCert.BInd ⟨r_idx.1 - 2, by omega⟩ ⟨c_idx.1, hc25⟩ : ℤ_[7])
      else -∑ l : Fin 25, ∑ b : Fin 2,
        (SevenPolyCert.BInd ⟨r_idx.1 - 2, by omega⟩ l : ℤ_[7]) *
          C_blk l b * Minv b ⟨c_idx.1 - 25, by omega⟩
  have hJB : ∀ i j : Fin 27, (7 : ℤ_[7]) ^ (0 + 1) ∣
      ((∑ t : Fin 27, J z₀ i t * B_27 t j) - if i = j then (7 : ℤ_[7]) ^ 0 else 0) := by
    intro i j
    rw [zero_add, pow_zero]
    refine (toZModPow_eq_zero_iff_dvd (p := 7) 1 _).mp ?_
    rw [map_sub, map_sum]
    simp only [map_mul]
    rw [sum_fin27_split]
    by_cases hi25 : i.1 < 25
    · by_cases hj25 : j.1 < 25
      · have h1 : ∑ b : Fin 2,
            PadicInt.toZModPow 1 (J z₀ i ⟨b.1, by omega⟩) *
              PadicInt.toZModPow 1 (B_27 ⟨b.1, by omega⟩ j) = 0 := by
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          dsimp only [B_27]
          simp only [b.2, hj25, ↓reduceDIte, map_zero, mul_zero]
        rw [h1, zero_add]
        have h2 : ∑ m : Fin 25,
            PadicInt.toZModPow 1 (J z₀ i ⟨m.1 + 2, by omega⟩) *
              PadicInt.toZModPow 1 (B_27 ⟨m.1 + 2, by omega⟩ j) =
            ∑ m : Fin 25, linJac7 (4 : ZMod 7) 2 1 (indRowIdx ⟨i.1, hi25⟩) (depColIdx m) *
              (SevenPolyCert.BInd m ⟨j.1, hj25⟩ : ZMod 7) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          have hJ := hJ_mod1_ind_W ⟨i.1, hi25⟩ m
          dsimp only [B_27]
          simp only [show ¬ (m.1 + 2 < 2) by omega, hj25, ↓reduceDIte, map_natCast]
          have hm : (⟨m.1 + 2 - 2, by omega⟩ : Fin 25) = m := by ext; dsimp; omega
          rw [show (⟨i.1, by omega⟩ : Fin 27) = i from rfl] at hJ
          rw [hm, hJ]
        rw [h2, checkAIndInv_sound SevenPolyCert.hAIndInv ⟨i.1, hi25⟩ ⟨j.1, hj25⟩]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : (⟨i.1, hi25⟩ : Fin 25) ≠ ⟨j.1, hj25⟩ := fun h ↦
            hij (Fin.ext (congrArg (Fin.val : Fin 25 → ℕ) h))
          simp [hij, hne]
      · have hij : i ≠ j := fun h ↦ by subst h; omega
        simp only [hij, ↓reduceIte, map_zero, sub_zero]
        let v_blk : Fin 25 → ZMod 7 := fun l ↦
          ∑ b : Fin 2, PadicInt.toZModPow 1 (C_blk l b) *
            PadicInt.toZModPow 1 (Minv b ⟨j.1 - 25, by omega⟩)
        have h1 : ∑ b : Fin 2,
            PadicInt.toZModPow 1 (J z₀ i ⟨b.1, by omega⟩) *
              PadicInt.toZModPow 1 (B_27 ⟨b.1, by omega⟩ j) =
            v_blk ⟨i.1, hi25⟩ := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          dsimp only [B_27, C_blk]
          simp only [b.2, hj25, ↓reduceDIte]
        have h2 : ∑ m : Fin 25,
            PadicInt.toZModPow 1 (J z₀ i ⟨m.1 + 2, by omega⟩) *
              PadicInt.toZModPow 1 (B_27 ⟨m.1 + 2, by omega⟩ j) =
            ∑ m : Fin 25, linJac7 (4 : ZMod 7) 2 1 (indRowIdx ⟨i.1, hi25⟩) (depColIdx m) *
              -(∑ l : Fin 25, (SevenPolyCert.BInd m l : ZMod 7) * v_blk l) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          have hJ := hJ_mod1_ind_W ⟨i.1, hi25⟩ m
          rw [show (⟨i.1, by omega⟩ : Fin 27) = i from rfl] at hJ
          dsimp only [B_27]
          simp only [show ¬ (m.1 + 2 < 2) by omega, hj25, ↓reduceDIte]
          have hm : (⟨m.1 + 2 - 2, by omega⟩ : Fin 25) = m := by ext; dsimp; omega
          rw [hm, hJ, map_neg]
          refine congrArg
            (fun x ↦ linJac7 (4 : ZMod 7) 2 1 (indRowIdx ⟨i.1, hi25⟩) (depColIdx m) * -x) ?_
          rw [map_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          dsimp only [v_blk]
          rw [map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ by
            simp only [map_mul, map_natCast, mul_assoc]
        rw [h1, h2]
        exact sum_block_cancel (R := ZMod 7)
          (fun m ↦ linJac7 (4 : ZMod 7) 2 1 (indRowIdx ⟨i.1, hi25⟩) (depColIdx m))
          (fun m l ↦ (SevenPolyCert.BInd m l : ZMod 7))
          v_blk ⟨i.1, hi25⟩ (checkAIndInv_sound SevenPolyCert.hAIndInv ⟨i.1, hi25⟩)
    · have hi_cases : i = ⟨25, by decide⟩ ∨ i = ⟨26, by decide⟩ := by
        have hi27 : i.1 < 27 := i.2
        rcases eq_or_ne i.1 25 with h | h
        · left; exact Fin.ext (by dsimp; omega)
        · right; exact Fin.ext (by dsimp; omega)
      have hW0 : ∑ m : Fin 25,
          PadicInt.toZModPow 1 (J z₀ i ⟨m.1 + 2, by omega⟩) *
            PadicInt.toZModPow 1 (B_27 ⟨m.1 + 2, by omega⟩ j) = 0 := by
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        rcases hi_cases with hi_eq | hi_eq
        · rw [hi_eq, hJ_mod1_25]
          simp [show ¬ (m.1 + 2 = 1) by omega]
        · rw [hi_eq, hJ_mod1_26]
          simp
      rw [hW0, add_zero]
      by_cases hj25 : j.1 < 25
      · have hij : i ≠ j := fun h ↦ by subst h; omega
        simp only [hij, ↓reduceIte, map_zero, sub_zero]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        dsimp only [B_27]
        simp only [b.2, hj25, ↓reduceDIte, map_zero, mul_zero]
      · have hj_cases : j = ⟨25, by decide⟩ ∨ j = ⟨26, by decide⟩ := by
          have hj27 : j.1 < 27 := j.2
          rcases eq_or_ne j.1 25 with h | h
          · left; exact Fin.ext (by dsimp; omega)
          · right; exact Fin.ext (by dsimp; omega)
        rcases hi_cases with hi_eq | hi_eq <;> rcases hj_cases with hj_eq | hj_eq
        · rw [hi_eq, hj_eq, Fin.sum_univ_two, hJ_mod1_25, hJ_mod1_25]
          simpa [B_27, Minv, map_ofNat] using mod7_LM_checks.2.2.2.2.1
        · rw [hi_eq, hj_eq, Fin.sum_univ_two, hJ_mod1_25, hJ_mod1_25]
          simpa [B_27, Minv, map_ofNat] using mod7_LM_checks.2.2.2.2.2.1
        · rw [hi_eq, hj_eq, Fin.sum_univ_two, hJ_mod1_26, hJ_mod1_26]
          simp [B_27, Minv]
        · rw [hi_eq, hj_eq, Fin.sum_univ_two, hJ_mod1_26, hJ_mod1_26]
          simpa [B_27, Minv, map_ofNat] using mod7_LM_checks.2.2.2.2.2.2.1
  obtain ⟨z_star, hz_root, hz_mod1⟩ :=
    exists_root_of_newton_cert F J
      (fun z h d hh j ↦ mvPoly_taylor (Φ j) z h d hh)
      (fun z h d hh j t ↦ mvPoly_lip (MvPolynomial.pderiv t (Φ j)) z h d hh)
      z₀ B_27 (r := 0) (s := 1) (by omega) hF₀ hJB
  have hz_star_0_mod1 : PadicInt.toZModPow 1 (z_star ⟨0, by omega⟩) = 1 := by
    have h0 := (toZModPow_eq_zero_iff_dvd (p := 7) 1
      (z_star ⟨0, by omega⟩ - z₀ ⟨0, by omega⟩)).mpr (by simpa using hz_mod1 ⟨0, by omega⟩)
    rw [map_sub, hz0, map_one] at h0
    exact sub_eq_zero.mp h0
  exact ⟨z_star, hz_root, hz_star_0_mod1⟩

private theorem seven_ge2_diff8k [Fact (Nat.Prime 7)]
    (ζ r : ℤ_[7]) (L M k : ℕ)
    (hV₀_dvd : ∀ i : Fin 27,
      (MvPolynomial.C ((7 : ℤ_[7]) ^ k) : MvPolynomial (Fin 2) ℤ_[7]) ∣ V0Poly2 ζ r k i) :
    let S₂ := MvPolynomial (Fin 2) ℤ_[7]
    let S := MvPolynomial (Fin 27) ℤ_[7]
    let C : ℤ_[7] →+* S := MvPolynomial.C
    let ι : S₂ →+* S :=
      (MvPolynomial.rename (fun a : Fin 2 ↦ (⟨a.1, by omega⟩ : Fin 27))).toRingHom
    let V₀ : Fin 27 → S := fun i ↦ ι (V0Poly2 ζ r k i)
    let W : Fin 25 → S := fun m ↦ MvPolynomial.X ⟨m.1 + 2, by omega⟩
    let ΔV : Fin 27 → S := fun i ↦ C ((7 : ℤ_[7]) ^ (7 * k)) * depEmbed W i
    let P_S := sevenPoly27Params (C ζ) L M
    (∀ i : Fin 27, poly27Eval P_S V₀ i =
      ι (poly27Eval (sevenPoly27Params (MvPolynomial.C ζ) L M) (V0Poly2 ζ r k) i)) ∧
    (∀ i : Fin 27, C ((7 : ℤ_[7]) ^ k) ∣ V₀ i) ∧
    (∀ i : Fin 27,
      C ((7 : ℤ_[7]) ^ (8 * k)) ∣
        (poly27Eval P_S (V₀ + ΔV) i - poly27Eval P_S V₀ i - C ((7 : ℤ_[7]) ^ (7 * k)) *
          ∑ m : Fin 25, C (linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) i (depColIdx m)) * W m)) := by
  dsimp only
  let S₂ := MvPolynomial (Fin 2) ℤ_[7]
  let S := MvPolynomial (Fin 27) ℤ_[7]
  let C : ℤ_[7] →+* S := MvPolynomial.C
  let ι : S₂ →+* S :=
    (MvPolynomial.rename (fun a : Fin 2 ↦ (⟨a.1, by omega⟩ : Fin 27))).toRingHom
  have hιC : ∀ a : ℤ_[7], ι (MvPolynomial.C a) = C a := fun a ↦ MvPolynomial.rename_C _ a
  let V₀ : Fin 27 → S := fun i ↦ ι (V0Poly2 ζ r k i)
  let W : Fin 25 → S := fun m ↦ MvPolynomial.X ⟨m.1 + 2, by omega⟩
  let ΔV : Fin 27 → S := fun i ↦ C ((7 : ℤ_[7]) ^ (7 * k)) * depEmbed W i
  let P_S := sevenPoly27Params (C ζ) L M
  have hG₀_eq : ∀ i : Fin 27, poly27Eval P_S V₀ i =
      ι (poly27Eval (sevenPoly27Params (MvPolynomial.C ζ) L M) (V0Poly2 ζ r k) i) := by
    intro i
    have h := map_poly27Eval_seven ι (MvPolynomial.C ζ) L M (V0Poly2 ζ r k) i
    rw [hιC] at h
    exact h.symm
  have hΔV_dvd : ∀ i : Fin 27, C ((7 : ℤ_[7]) ^ (7 * k)) ∣ ΔV i := fun i ↦ dvd_mul_right _ _
  have hV₀_dvd_S : ∀ i : Fin 27, C ((7 : ℤ_[7]) ^ k) ∣ V₀ i := fun i ↦ by
    have h := map_dvd ι (hV₀_dvd i)
    rwa [hιC] at h
  have hTaylor_S : ∀ i : Fin 27,
      C ((7 : ℤ_[7]) ^ (7 * k)) ^ 2 ∣
        (poly27Eval P_S (V₀ + ΔV) i - poly27Eval P_S V₀ i - C ((7 : ℤ_[7]) ^ (7 * k)) *
          ∑ m : Fin 25, poly27Jac P_S V₀ i (depColIdx m) * W m) := by
    intro i
    have hT := poly27_taylor P_S V₀ ΔV (C ((7 : ℤ_[7]) ^ (7 * k))) hΔV_dvd i
    have hsum : ∑ j : Fin 27, poly27Jac P_S V₀ i j * ΔV j =
        C ((7 : ℤ_[7]) ^ (7 * k)) * ∑ m : Fin 25, poly27Jac P_S V₀ i (depColIdx m) * W m := by
      calc ∑ j : Fin 27, poly27Jac P_S V₀ i j * ΔV j
          = C ((7 : ℤ_[7]) ^ (7 * k)) *
              ∑ j : Fin 27, poly27Jac P_S V₀ i j * depEmbed W j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by dsimp [ΔV]; ring
        _ = C ((7 : ℤ_[7]) ^ (7 * k)) *
              ∑ m : Fin 25, poly27Jac P_S V₀ i (depColIdx m) * W m := by
            rw [sum_mul_depEmbed]
    simpa only [hsum] using hT
  have hLip_S : ∀ i j : Fin 27,
      C ((7 : ℤ_[7]) ^ k) ∣
        (poly27Jac P_S V₀ i j - C (linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) i j)) := by
    intro i j
    have hL := poly27_lip P_S 0 V₀ (C ((7 : ℤ_[7]) ^ k)) hV₀_dvd_S i j
    rw [zero_add] at hL
    have hJ0 : poly27Jac P_S 0 i j = C (linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) i j) := by
      have hm := map_poly27Jac_seven C ζ L M 0 i j
      have h0 : (fun t : Fin 27 ↦ C ((0 : Fin 27 → ℤ_[7]) t)) = 0 := by funext t; simp
      rw [h0] at hm
      dsimp only [sevenPoly27Params] at hm
      rw [poly27Jac_zero_eq_linJac7 ζ (7 : ℤ_[7]) L M i j] at hm
      exact hm.symm
    rwa [hJ0] at hL
  have hDiff_8k : ∀ i : Fin 27,
      C ((7 : ℤ_[7]) ^ (8 * k)) ∣
        (poly27Eval P_S (V₀ + ΔV) i - poly27Eval P_S V₀ i - C ((7 : ℤ_[7]) ^ (7 * k)) *
          ∑ m : Fin 25, C (linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) i (depColIdx m)) * W m) := by
    intro i
    have hT1 : C ((7 : ℤ_[7]) ^ (8 * k)) ∣
        (poly27Eval P_S (V₀ + ΔV) i - poly27Eval P_S V₀ i - C ((7 : ℤ_[7]) ^ (7 * k)) *
          ∑ m : Fin 25, poly27Jac P_S V₀ i (depColIdx m) * W m) := by
      have hpow : C ((7 : ℤ_[7]) ^ (8 * k)) ∣ C ((7 : ℤ_[7]) ^ (7 * k)) ^ 2 := by
        rw [← map_pow, ← pow_mul]; exact map_dvd C (pow_dvd_pow _ (by omega))
      exact dvd_trans hpow (hTaylor_S i)
    have hL1 : C ((7 : ℤ_[7]) ^ (8 * k)) ∣
        (C ((7 : ℤ_[7]) ^ (7 * k)) *
          ∑ m : Fin 25, (poly27Jac P_S V₀ i (depColIdx m) -
            C (linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) i (depColIdx m))) * W m) := by
      have hsum := Finset.dvd_sum fun m (_ : m ∈ Finset.univ) ↦
        dvd_mul_of_dvd_left (hLip_S i (depColIdx m)) (W m)
      have hm := mul_dvd_mul (dvd_refl (C ((7 : ℤ_[7]) ^ (7 * k)))) hsum
      rwa [← map_mul, ← pow_add, show 7 * k + k = 8 * k by omega] at hm
    have hdecomp :
        poly27Eval P_S (V₀ + ΔV) i - poly27Eval P_S V₀ i - C ((7 : ℤ_[7]) ^ (7 * k)) *
          ∑ m : Fin 25, C (linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) i (depColIdx m)) * W m =
        (poly27Eval P_S (V₀ + ΔV) i - poly27Eval P_S V₀ i - C ((7 : ℤ_[7]) ^ (7 * k)) *
          ∑ m : Fin 25, poly27Jac P_S V₀ i (depColIdx m) * W m) +
        C ((7 : ℤ_[7]) ^ (7 * k)) *
          ∑ m : Fin 25, (poly27Jac P_S V₀ i (depColIdx m) -
            C (linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) i (depColIdx m))) * W m := by
      simp only [sub_mul, Finset.sum_sub_distrib]; ring
    rw [hdecomp]
    exact dvd_add hT1 hL1
  exact ⟨hG₀_eq, hV₀_dvd_S, hDiff_8k⟩

/-- Non-diffuseness of `SL₁^k(𝒪_{D₃})` at `p = 7` for every `k ≥ 2`. -/
theorem sl1D3GammaK_seven_ge2_not_diffuse [Fact (Nat.Prime 7)]
    (σ : CubicPadicInt 7 (-2) 0 ≃+* CubicPadicInt 7 (-2) 0)
    (hσ : IsFrobeniusLift 7 (-2) 0 σ) (k : ℕ) (hk : 2 ≤ k) :
    ¬ Collision.Diffuse (SL1D3GammaK 7 (-2) 0 σ k) := by
  classical
  obtain ⟨ζ, hζ2, hζ3, hζmod⟩ := exists_zeta_seven
  obtain ⟨r, hr, hrmod⟩ := exists_r_seven hζmod
  obtain ⟨hζ49, hr49⟩ := zeta_r_mod49 hζ2 hr hζmod hrmod
  let u2inv : ℤ_[7] := ↑(isUnit_two_padic7.unit⁻¹)
  have hu2 : (2 : ℤ_[7]) * u2inv = 1 := by
    simp [u2inv]
  let L_inf : ℤ_[7] := u2inv * (1 - 3 * ζ + r)
  let M_inf : ℤ_[7] := u2inv * (1 - 3 * ζ - r)
  let half0 : ℤ_[7] := u2inv * (1 + ζ + r)
  have hL_inf : 2 * L_inf = 1 - 3 * ζ + r := by
    dsimp [L_inf]; linear_combination (1 - 3 * ζ + r) * hu2
  have hM_inf : 2 * M_inf = 1 - 3 * ζ - r := by
    dsimp [M_inf]; linear_combination (1 - 3 * ζ - r) * hu2
  have hhalf0 : 2 * half0 = 1 + ζ + r := by
    dsimp [half0]; linear_combination (1 + ζ + r) * hu2
  have hu2_mod1 : PadicInt.toZModPow 1 u2inv = 4 := by
    have h1 := congrArg (PadicInt.toZModPow 1) hu2
    rw [map_mul, map_ofNat, map_one] at h1
    have hmul : (2 : ZMod (7 ^ 1)) * (PadicInt.toZModPow 1 u2inv - 4) = 0 := by
      rw [mul_sub, h1, mod7_basic_checks.2.2.2.2.2.2.2.1, sub_self]
    have hinv4 := congrArg (fun x ↦ (4 : ZMod (7 ^ 1)) * x) hmul
    rw [← mul_assoc, mul_comm (4 : ZMod (7 ^ 1)) 2, mod7_basic_checks.2.2.2.2.2.2.2.1, one_mul,
      mul_zero] at hinv4
    exact sub_eq_zero.mp hinv4
  have hL_mod1 : PadicInt.toZModPow 1 L_inf = 2 := by
    simp only [L_inf, map_mul, map_add, map_sub, map_one, map_ofNat, hu2_mod1, hζmod, hrmod]
    exact mod7_LM_checks.1
  have hM_mod1 : PadicInt.toZModPow 1 M_inf = 1 := by
    simp only [M_inf, map_mul, map_sub, map_one, map_ofNat, hu2_mod1, hζmod, hrmod]
    exact mod7_LM_checks.2.1
  let L_target : ℤ_[7] := L_inf - 9 * (7 : ℤ_[7]) ^ (6 * k)
  let M_target : ℤ_[7] := M_inf + 2 * (7 : ℤ_[7]) ^ (6 * k)
  let L : ℕ := (PadicInt.toZModPow (7 * k + 2) L_target).val + 7 ^ (7 * k + 2)
  let M : ℕ := (PadicInt.toZModPow (7 * k + 2) M_target).val + 7 ^ (7 * k + 2)
  have hL_gt2 : 2 < L := by
    have : 7 ^ 1 ≤ 7 ^ (7 * k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    dsimp [L]; omega
  have hM_gt2 : 2 < M := by
    have : 7 ^ 1 ≤ 7 ^ (7 * k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    dsimp [M]; omega
  have hL_exact : (7 : ℤ_[7]) ^ (7 * k + 2) ∣ ((L : ℤ_[7]) - L_target) := by
    exact (toZModPow_eq_zero_iff_dvd (p := 7) (7 * k + 2) _).mp (by
      rw [map_sub, map_natCast]
      have hval : ((L : ℕ) : ZMod (7 ^ (7 * k + 2))) =
          PadicInt.toZModPow (7 * k + 2) L_target := by
        dsimp only [L]
        rw [Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]
      rw [hval, sub_self])
  have hM_exact : (7 : ℤ_[7]) ^ (7 * k + 2) ∣ ((M : ℤ_[7]) - M_target) := by
    exact (toZModPow_eq_zero_iff_dvd (p := 7) (7 * k + 2) _).mp (by
      rw [map_sub, map_natCast]
      have hval : ((M : ℕ) : ZMod (7 ^ (7 * k + 2))) =
          PadicInt.toZModPow (7 * k + 2) M_target := by
        dsimp only [M]
        rw [Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]
      rw [hval, sub_self])
  let dL : ℤ_[7] := (L : ℤ_[7]) - L_inf
  let dM : ℤ_[7] := (M : ℤ_[7]) - M_inf
  have hdL_shift : (7 : ℤ_[7]) ^ (7 * k + 2) ∣ (dL + 9 * (7 : ℤ_[7]) ^ (6 * k)) := by
    convert hL_exact using 1; dsimp [dL, L_target]; ring
  have hdM_shift : (7 : ℤ_[7]) ^ (7 * k + 2) ∣ (dM - 2 * (7 : ℤ_[7]) ^ (6 * k)) := by
    convert hM_exact using 1; dsimp [dM, M_target]; ring
  have hL_close : (7 : ℤ_[7]) ^ (6 * k) ∣ dL := by
    have h1 : (7 : ℤ_[7]) ^ (6 * k) ∣ (dL + 9 * (7 : ℤ_[7]) ^ (6 * k)) :=
      dvd_trans (pow_dvd_pow _ (by omega)) hdL_shift
    have h2 : (7 : ℤ_[7]) ^ (6 * k) ∣ (9 * (7 : ℤ_[7]) ^ (6 * k)) := dvd_mul_left _ _
    simpa using dvd_sub h1 h2
  have hM_close : (7 : ℤ_[7]) ^ (6 * k) ∣ dM := by
    have h1 : (7 : ℤ_[7]) ^ (6 * k) ∣ (dM - 2 * (7 : ℤ_[7]) ^ (6 * k)) :=
      dvd_trans (pow_dvd_pow _ (by omega)) hdM_shift
    have h2 : (7 : ℤ_[7]) ^ (6 * k) ∣ (2 * (7 : ℤ_[7]) ^ (6 * k)) := dvd_mul_left _ _
    simpa using dvd_add h1 h2
  have hL_mod1' : PadicInt.toZModPow 1 (L : ℤ_[7]) = 2 := by
    have h1 : (7 : ℤ_[7]) ^ 1 ∣ dL := dvd_trans (pow_dvd_pow _ (by omega)) hL_close
    have h0 := (toZModPow_eq_zero_iff_dvd 1 dL).mpr h1
    rw [map_sub, hL_mod1] at h0; exact sub_eq_zero.mp h0
  have hM_mod1' : PadicInt.toZModPow 1 (M : ℤ_[7]) = 1 := by
    have h1 : (7 : ℤ_[7]) ^ 1 ∣ dM := dvd_trans (pow_dvd_pow _ (by omega)) hM_close
    have h0 := (toZModPow_eq_zero_iff_dvd 1 dM).mpr h1
    rw [map_sub, hM_mod1] at h0; exact sub_eq_zero.mp h0
  -- Invoke the `2`-variable bifurcation reduction in `S₂ = MvPolynomial (Fin 2) ℤ_[7]`
  let S₂ := MvPolynomial (Fin 2) ℤ_[7]
  let C₂ : ℤ_[7] →+* S₂ := MvPolynomial.C
  let V₀_2 : Fin 27 → S₂ := V0Poly2 ζ r k
  let P₂ := sevenPoly27Params (C₂ ζ) L M
  obtain ⟨hV₀_dvd, hInd_div_2, hL0_2, hL1_2⟩ :=
    seven_bifurc_S2 (half0 := half0) hk hζ2 hr hζmod hrmod hζ49 hr49 hL_inf hM_inf hM_mod1
      hdL_shift hdM_shift hL_close hM_close
  let R₂ : Fin 25 → S₂ := fun i ↦ Classical.choose (hInd_div_2 i)
  have hR₂ : ∀ i : Fin 25, poly27Eval P₂ V₀_2 (indRowIdx i) = C₂ ((7 : ℤ_[7]) ^ (7 * k)) * R₂ i :=
    fun i ↦ Classical.choose_spec (hInd_div_2 i)
  -- Lift into `S = MvPolynomial (Fin 27) ℤ_[7]` and add `7^{7k} * depEmbed W`
  let S := MvPolynomial (Fin 27) ℤ_[7]
  let C : ℤ_[7] →+* S := MvPolynomial.C
  let ι : S₂ →+* S :=
    (MvPolynomial.rename (fun a : Fin 2 ↦ (⟨a.1, by omega⟩ : Fin 27))).toRingHom
  have hιC : ∀ a : ℤ_[7], ι (C₂ a) = C a := fun a ↦ MvPolynomial.rename_C _ a
  have hιX : ∀ a : Fin 2, ι (MvPolynomial.X a) = MvPolynomial.X ⟨a.1, by omega⟩ :=
    fun a ↦ MvPolynomial.rename_X _ a
  have hι_pderiv : ∀ (P : S₂) (j : Fin 27), 2 ≤ j.1 → MvPolynomial.pderiv j (ι P) = 0 :=
    fun P j hj ↦ pderiv_rename_two_eq_zero P j hj
  let V₀ : Fin 27 → S := fun i ↦ ι (V₀_2 i)
  let W : Fin 25 → S := fun m ↦ MvPolynomial.X ⟨m.1 + 2, by omega⟩
  let ΔV : Fin 27 → S := fun i ↦ C ((7 : ℤ_[7]) ^ (7 * k)) * depEmbed W i
  let V : Fin 27 → S := V₀ + ΔV
  let P_S := sevenPoly27Params (C ζ) L M
  let G : Fin 27 → S := poly27Eval P_S V
  let G₀ : Fin 27 → S := poly27Eval P_S V₀
  have hΔV_dvd : ∀ i : Fin 27, C ((7 : ℤ_[7]) ^ (7 * k)) ∣ ΔV i := fun i ↦ dvd_mul_right _ _
  obtain ⟨hG₀_eq, hV₀_dvd_S, hDiff_8k⟩ := seven_ge2_diff8k ζ r L M k hV₀_dvd
  -- Construct the rescaled 27-polynomial system `Φ : Fin 27 → MvPolynomial (Fin 27) ℤ_[7]`
  have hQ_ind : ∀ i : Fin 25, ∃ Q : S,
      G (indRowIdx i) = C ((7 : ℤ_[7]) ^ (7 * k)) *
        (ι (R₂ i) +
          ∑ m : Fin 25,
            C (linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) (indRowIdx i) (depColIdx m)) * W m +
          C 7 * Q) := by
    intro i
    have h8 := hDiff_8k (indRowIdx i)
    have h7k1 : C ((7 : ℤ_[7]) ^ (7 * k + 1)) ∣
        (G (indRowIdx i) - G₀ (indRowIdx i) - C ((7 : ℤ_[7]) ^ (7 * k)) *
          ∑ m : Fin 25,
            C (linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) (indRowIdx i) (depColIdx m)) * W m) :=
      dvd_trans (map_dvd C (pow_dvd_pow _ (by omega))) h8
    obtain ⟨Q, hQ⟩ := h7k1
    refine ⟨Q, ?_⟩
    have hG0i : G₀ (indRowIdx i) = C ((7 : ℤ_[7]) ^ (7 * k)) * ι (R₂ i) := by
      have h1 : G₀ (indRowIdx i) = ι (poly27Eval P₂ V₀_2 (indRowIdx i)) := hG₀_eq (indRowIdx i)
      rw [h1, hR₂ i, map_mul, hιC]
    have h7pow : C ((7 : ℤ_[7]) ^ (7 * k + 1)) = C ((7 : ℤ_[7]) ^ (7 * k)) * C 7 := by
      rw [pow_succ, map_mul]
    rw [h7pow] at hQ
    linear_combination hQ + hG0i
  have hQ_25 : ∃ Q : S,
      G ⟨16, by omega⟩ - G ⟨8, by omega⟩ - C half0 * G ⟨0, by omega⟩ =
        C ((7 : ℤ_[7]) ^ (7 * k + 1)) *
          (MvPolynomial.X ⟨0, by omega⟩ -
            MvPolynomial.X ⟨0, by omega⟩ ^ 4 * MvPolynomial.X ⟨1, by omega⟩ ^ 3 + C 7 * Q) := by
    have hnull0 : ∀ m : Fin 25,
        (7 : ℤ_[7]) ^ (6 * k) ∣
          (linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) ⟨16, by omega⟩ (depColIdx m) -
           linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) ⟨8, by omega⟩ (depColIdx m) -
           half0 * linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) ⟨0, by omega⟩ (depColIdx m)) := by
      intro m
      have h2c : ∀ x : ℤ_[7], 2 * x = 0 → x = 0 := fun x hx ↦
        (mul_eq_zero.mp hx).resolve_left (by norm_num)
      have hn := linDeriv7_null0 ζ r L_inf M_inf half0 (L : ℤ_[7]) (M : ℤ_[7])
        hL_inf hM_inf hhalf0 h2c (fun t ↦ if t = depColIdx m then 1 else 0)
      change linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) ⟨16, by omega⟩ (depColIdx m) -
        linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) ⟨8, by omega⟩ (depColIdx m) -
        half0 * linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) ⟨0, by omega⟩ (depColIdx m) = _ at hn
      rw [hn]
      exact dvd_sub (dvd_mul_of_dvd_left hL_close _) (dvd_mul_of_dvd_left hM_close _)
    have hW_dvd : C ((7 : ℤ_[7]) ^ (7 * k + 2)) ∣
        ((G ⟨16, by omega⟩ - G ⟨8, by omega⟩ - C half0 * G ⟨0, by omega⟩) -
         (G₀ ⟨16, by omega⟩ - G₀ ⟨8, by omega⟩ - C half0 * G₀ ⟨0, by omega⟩)) := by
      have hd16 := dvd_trans (map_dvd C (pow_dvd_pow _ (by omega : 7 * k + 2 ≤ 8 * k)))
        (hDiff_8k ⟨16, by omega⟩)
      have hd8 := dvd_trans (map_dvd C (pow_dvd_pow _ (by omega : 7 * k + 2 ≤ 8 * k)))
        (hDiff_8k ⟨8, by omega⟩)
      have hd0 := dvd_mul_of_dvd_right
        (dvd_trans (map_dvd C (pow_dvd_pow _ (by omega : 7 * k + 2 ≤ 8 * k)))
          (hDiff_8k ⟨0, by omega⟩)) (C half0)
      have hlin : C ((7 : ℤ_[7]) ^ (7 * k + 2)) ∣
          (C ((7 : ℤ_[7]) ^ (7 * k)) *
            ∑ m : Fin 25, C (linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) ⟨16, by omega⟩ (depColIdx m) -
              linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) ⟨8, by omega⟩ (depColIdx m) -
              half0 * linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) ⟨0, by omega⟩ (depColIdx m)) * W m) := by
        have hsum := Finset.dvd_sum fun m (_ : m ∈ Finset.univ) ↦
          dvd_mul_of_dvd_left (map_dvd C (hnull0 m)) (W m)
        have hm := mul_dvd_mul (dvd_refl (C ((7 : ℤ_[7]) ^ (7 * k)))) hsum
        rw [← map_mul, ← pow_add] at hm
        exact dvd_trans (map_dvd C (pow_dvd_pow _ (by omega))) hm
      have hsum_eq :
          ∑ m : Fin 25, C (linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) ⟨16, by omega⟩ (depColIdx m) -
              linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) ⟨8, by omega⟩ (depColIdx m) -
              half0 * linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) ⟨0, by omega⟩ (depColIdx m)) * W m =
          (∑ m : Fin 25,
            C (linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) ⟨16, by omega⟩ (depColIdx m)) * W m) -
          (∑ m : Fin 25,
            C (linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) ⟨8, by omega⟩ (depColIdx m)) * W m) -
          C half0 * ∑ m : Fin 25,
            C (linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) ⟨0, by omega⟩ (depColIdx m)) * W m := by
        simp only [map_sub, map_mul, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
      have hdecomp :
          (G ⟨16, by omega⟩ - G ⟨8, by omega⟩ - C half0 * G ⟨0, by omega⟩) -
          (G₀ ⟨16, by omega⟩ - G₀ ⟨8, by omega⟩ - C half0 * G₀ ⟨0, by omega⟩) =
          (G ⟨16, by omega⟩ - G₀ ⟨16, by omega⟩ - C ((7 : ℤ_[7]) ^ (7 * k)) *
            ∑ m : Fin 25,
              C (linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) ⟨16, by omega⟩ (depColIdx m)) * W m) -
          (G ⟨8, by omega⟩ - G₀ ⟨8, by omega⟩ - C ((7 : ℤ_[7]) ^ (7 * k)) *
            ∑ m : Fin 25,
              C (linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) ⟨8, by omega⟩ (depColIdx m)) * W m) -
          C half0 * (G ⟨0, by omega⟩ - G₀ ⟨0, by omega⟩ - C ((7 : ℤ_[7]) ^ (7 * k)) *
            ∑ m : Fin 25,
              C (linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) ⟨0, by omega⟩ (depColIdx m)) * W m) +
          C ((7 : ℤ_[7]) ^ (7 * k)) *
            ∑ m : Fin 25, C (linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) ⟨16, by omega⟩ (depColIdx m) -
              linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) ⟨8, by omega⟩ (depColIdx m) -
              half0 * linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) ⟨0, by omega⟩ (depColIdx m)) * W m := by
        rw [hsum_eq]; ring
      rw [hdecomp]
      exact dvd_add (dvd_sub (dvd_sub hd16 hd8) hd0) hlin
    have hG0_25 : C ((7 : ℤ_[7]) ^ (7 * k + 2)) ∣
        ((G₀ ⟨16, by omega⟩ - G₀ ⟨8, by omega⟩ - C half0 * G₀ ⟨0, by omega⟩) -
          C ((7 : ℤ_[7]) ^ (7 * k + 1)) *
            (MvPolynomial.X ⟨0, by omega⟩ -
              MvPolynomial.X ⟨0, by omega⟩ ^ 4 * MvPolynomial.X ⟨1, by omega⟩ ^ 3)) := by
      have h := map_dvd ι hL0_2
      rw [hιC] at h
      have hring :
          ι ((poly27Eval P₂ V₀_2 ⟨16, by omega⟩ - poly27Eval P₂ V₀_2 ⟨8, by omega⟩ -
              C₂ half0 * poly27Eval P₂ V₀_2 ⟨0, by omega⟩) -
            C₂ ((7 : ℤ_[7]) ^ (7 * k + 1)) *
              (MvPolynomial.X ⟨0, by omega⟩ -
                MvPolynomial.X ⟨0, by omega⟩ ^ 4 * MvPolynomial.X ⟨1, by omega⟩ ^ 3)) =
          (G₀ ⟨16, by omega⟩ - G₀ ⟨8, by omega⟩ - C half0 * G₀ ⟨0, by omega⟩) -
            C ((7 : ℤ_[7]) ^ (7 * k + 1)) *
              (MvPolynomial.X ⟨0, by omega⟩ -
                MvPolynomial.X ⟨0, by omega⟩ ^ 4 * MvPolynomial.X ⟨1, by omega⟩ ^ 3) := by
        rw [map_sub ι, map_sub ι, map_sub ι, map_mul ι, map_mul ι, map_sub ι, map_mul ι,
          map_pow ι, map_pow ι, hιC, hιC, hιX, hιX,
          ← hG₀_eq ⟨16, by omega⟩, ← hG₀_eq ⟨8, by omega⟩, ← hG₀_eq ⟨0, by omega⟩]
      rwa [hring] at h
    obtain ⟨Q, hQ⟩ := dvd_add hW_dvd hG0_25
    refine ⟨Q, ?_⟩
    have h7pow : C ((7 : ℤ_[7]) ^ (7 * k + 2)) = C ((7 : ℤ_[7]) ^ (7 * k + 1)) * C 7 := by
      rw [pow_succ, map_mul]
    rw [h7pow] at hQ
    linear_combination hQ
  have hQ_26 : ∃ Q : S,
      G ⟨18, by omega⟩ - G ⟨2, by omega⟩ + C M_inf * G ⟨10, by omega⟩ =
        C ((7 : ℤ_[7]) ^ (7 * k)) *
          (MvPolynomial.X ⟨0, by omega⟩ ^ 6 * MvPolynomial.X ⟨1, by omega⟩ -
            MvPolynomial.X ⟨1, by omega⟩ + C 7 * Q) := by
    have hnull1 : ∀ m : Fin 25,
        (7 : ℤ_[7]) ^ (6 * k) ∣
          (linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) ⟨18, by omega⟩ (depColIdx m) -
           linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) ⟨2, by omega⟩ (depColIdx m) +
           M_inf * linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) ⟨10, by omega⟩ (depColIdx m)) := by
      intro m
      have h2c : ∀ x : ℤ_[7], 2 * x = 0 → x = 0 := fun x hx ↦
        (mul_eq_zero.mp hx).resolve_left (by norm_num)
      have hn := linDeriv7_null1 ζ r L_inf M_inf (L : ℤ_[7]) (M : ℤ_[7])
        hζ2 hr hL_inf hM_inf h2c (fun t ↦ if t = depColIdx m then 1 else 0)
      change linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) ⟨18, by omega⟩ (depColIdx m) -
        linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) ⟨2, by omega⟩ (depColIdx m) +
        M_inf * linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) ⟨10, by omega⟩ (depColIdx m) = _ at hn
      rw [hn]
      refine dvd_sub ?_ (dvd_mul_of_dvd_left hM_close _)
      rw [mul_assoc, mul_left_comm]
      exact dvd_mul_of_dvd_left hL_close _
    have hW_dvd : C ((7 : ℤ_[7]) ^ (7 * k + 1)) ∣
        ((G ⟨18, by omega⟩ - G ⟨2, by omega⟩ + C M_inf * G ⟨10, by omega⟩) -
         (G₀ ⟨18, by omega⟩ - G₀ ⟨2, by omega⟩ + C M_inf * G₀ ⟨10, by omega⟩)) := by
      have hd18 := dvd_trans (map_dvd C (pow_dvd_pow _ (by omega : 7 * k + 1 ≤ 8 * k)))
        (hDiff_8k ⟨18, by omega⟩)
      have hd2 := dvd_trans (map_dvd C (pow_dvd_pow _ (by omega : 7 * k + 1 ≤ 8 * k)))
        (hDiff_8k ⟨2, by omega⟩)
      have hd10 := dvd_mul_of_dvd_right
        (dvd_trans (map_dvd C (pow_dvd_pow _ (by omega : 7 * k + 1 ≤ 8 * k)))
          (hDiff_8k ⟨10, by omega⟩)) (C M_inf)
      have hlin : C ((7 : ℤ_[7]) ^ (7 * k + 1)) ∣
          (C ((7 : ℤ_[7]) ^ (7 * k)) *
            ∑ m : Fin 25, C (linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) ⟨18, by omega⟩ (depColIdx m) -
              linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) ⟨2, by omega⟩ (depColIdx m) +
              M_inf * linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) ⟨10, by omega⟩ (depColIdx m)) * W m) := by
        have hsum := Finset.dvd_sum fun m (_ : m ∈ Finset.univ) ↦
          dvd_mul_of_dvd_left (map_dvd C (hnull1 m)) (W m)
        have hm := mul_dvd_mul (dvd_refl (C ((7 : ℤ_[7]) ^ (7 * k)))) hsum
        rw [← map_mul, ← pow_add] at hm
        exact dvd_trans (map_dvd C (pow_dvd_pow _ (by omega))) hm
      have hsum_eq :
          ∑ m : Fin 25, C (linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) ⟨18, by omega⟩ (depColIdx m) -
              linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) ⟨2, by omega⟩ (depColIdx m) +
              M_inf * linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) ⟨10, by omega⟩ (depColIdx m)) * W m =
          (∑ m : Fin 25,
            C (linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) ⟨18, by omega⟩ (depColIdx m)) * W m) -
          (∑ m : Fin 25,
            C (linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) ⟨2, by omega⟩ (depColIdx m)) * W m) +
          C M_inf * ∑ m : Fin 25,
            C (linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) ⟨10, by omega⟩ (depColIdx m)) * W m := by
        simp only [map_add, map_sub, map_mul, add_mul, sub_mul, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
      have hdecomp :
          (G ⟨18, by omega⟩ - G ⟨2, by omega⟩ + C M_inf * G ⟨10, by omega⟩) -
          (G₀ ⟨18, by omega⟩ - G₀ ⟨2, by omega⟩ + C M_inf * G₀ ⟨10, by omega⟩) =
          (G ⟨18, by omega⟩ - G₀ ⟨18, by omega⟩ - C ((7 : ℤ_[7]) ^ (7 * k)) *
            ∑ m : Fin 25,
              C (linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) ⟨18, by omega⟩ (depColIdx m)) * W m) -
          (G ⟨2, by omega⟩ - G₀ ⟨2, by omega⟩ - C ((7 : ℤ_[7]) ^ (7 * k)) *
            ∑ m : Fin 25,
              C (linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) ⟨2, by omega⟩ (depColIdx m)) * W m) +
          C M_inf * (G ⟨10, by omega⟩ - G₀ ⟨10, by omega⟩ - C ((7 : ℤ_[7]) ^ (7 * k)) *
            ∑ m : Fin 25,
              C (linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) ⟨10, by omega⟩ (depColIdx m)) * W m) +
          C ((7 : ℤ_[7]) ^ (7 * k)) *
            ∑ m : Fin 25, C (linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) ⟨18, by omega⟩ (depColIdx m) -
              linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) ⟨2, by omega⟩ (depColIdx m) +
              M_inf * linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) ⟨10, by omega⟩ (depColIdx m)) * W m := by
        rw [hsum_eq]; ring
      rw [hdecomp]
      exact dvd_add (dvd_add (dvd_sub hd18 hd2) hd10) hlin
    have hG0_26 : C ((7 : ℤ_[7]) ^ (7 * k + 1)) ∣
        ((G₀ ⟨18, by omega⟩ - G₀ ⟨2, by omega⟩ + C M_inf * G₀ ⟨10, by omega⟩) -
          C ((7 : ℤ_[7]) ^ (7 * k)) *
            (MvPolynomial.X ⟨0, by omega⟩ ^ 6 * MvPolynomial.X ⟨1, by omega⟩ -
              MvPolynomial.X ⟨1, by omega⟩)) := by
      have h := map_dvd ι hL1_2
      rw [hιC] at h
      have hring :
          ι ((poly27Eval P₂ V₀_2 ⟨18, by omega⟩ - poly27Eval P₂ V₀_2 ⟨2, by omega⟩ +
              C₂ M_inf * poly27Eval P₂ V₀_2 ⟨10, by omega⟩) -
            C₂ ((7 : ℤ_[7]) ^ (7 * k)) *
              (MvPolynomial.X ⟨0, by omega⟩ ^ 6 * MvPolynomial.X ⟨1, by omega⟩ -
                MvPolynomial.X ⟨1, by omega⟩)) =
          (G₀ ⟨18, by omega⟩ - G₀ ⟨2, by omega⟩ + C M_inf * G₀ ⟨10, by omega⟩) -
            C ((7 : ℤ_[7]) ^ (7 * k)) *
              (MvPolynomial.X ⟨0, by omega⟩ ^ 6 * MvPolynomial.X ⟨1, by omega⟩ -
                MvPolynomial.X ⟨1, by omega⟩) := by
        rw [map_sub ι, map_add ι, map_sub ι, map_mul ι, map_mul ι, map_sub ι, map_mul ι,
          map_pow ι, hιC, hιC, hιX, hιX,
          ← hG₀_eq ⟨18, by omega⟩, ← hG₀_eq ⟨2, by omega⟩, ← hG₀_eq ⟨10, by omega⟩]
      rwa [hring] at h
    obtain ⟨Q, hQ⟩ := dvd_add hW_dvd hG0_26
    refine ⟨Q, ?_⟩
    have h7pow : C ((7 : ℤ_[7]) ^ (7 * k + 1)) = C ((7 : ℤ_[7]) ^ (7 * k)) * C 7 := by
      rw [pow_succ, map_mul]
    rw [h7pow] at hQ
    linear_combination hQ
  -- Assemble `Φ : Fin 27 → MvPolynomial (Fin 27) ℤ_[7]`
  let Qind : Fin 25 → S := fun i ↦ Classical.choose (hQ_ind i)
  have hQind_spec : ∀ i : Fin 25,
      G (indRowIdx i) = C ((7 : ℤ_[7]) ^ (7 * k)) *
        (ι (R₂ i) +
          ∑ m : Fin 25,
            C (linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) (indRowIdx i) (depColIdx m)) * W m +
          C 7 * Qind i) := fun i ↦ Classical.choose_spec (hQ_ind i)
  obtain ⟨Q25, hQ25_spec⟩ := hQ_25
  obtain ⟨Q26, hQ26_spec⟩ := hQ_26
  let Φ : Fin 27 → S := fun i ↦
    if h1 : i.1 < 25 then
      ι (R₂ ⟨i.1, h1⟩) +
        ∑ m : Fin 25,
          C (linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) (indRowIdx ⟨i.1, h1⟩) (depColIdx m)) * W m +
        C 7 * Qind ⟨i.1, h1⟩
    else if i.1 = 25 then
      MvPolynomial.X ⟨0, by omega⟩ -
        MvPolynomial.X ⟨0, by omega⟩ ^ 4 * MvPolynomial.X ⟨1, by omega⟩ ^ 3 + C 7 * Q25
    else
      MvPolynomial.X ⟨0, by omega⟩ ^ 6 * MvPolynomial.X ⟨1, by omega⟩ -
        MvPolynomial.X ⟨1, by omega⟩ + C 7 * Q26
  -- Mod-7 identification of `linJac7 ζ L M` with `linJac7 4 2 1`
  have hlinJac_mod1 : ∀ i m : Fin 25,
      PadicInt.toZModPow 1 (linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) (indRowIdx i) (depColIdx m)) =
        linJac7 (4 : ZMod 7) 2 1 (indRowIdx i) (depColIdx m) := by
    intro i m
    have h := map_linJac7 (PadicInt.toZModPow 1) ζ (L : ℤ_[7]) (M : ℤ_[7])
      (indRowIdx i) (depColIdx m)
    rw [hζmod, hL_mod1', hM_mod1'] at h
    exact h
  obtain ⟨z_star, hz_root, hz_star_0_mod1⟩ :=
    seven_ge2_newton_root R₂
      (fun i m ↦ linJac7 ζ (L : ℤ_[7]) (M : ℤ_[7]) (indRowIdx i) (depColIdx m))
      hlinJac_mod1 Qind Q25 Q26
  let v_star : Fin 27 → ℤ_[7] := fun i ↦ MvPolynomial.eval z_star (V i)
  have hv_root : ∀ i : Fin 27,
      poly27Eval (poly27ParamsOf σ omegaSeven L M 1 2 1 2 ⟨0, by omega⟩) v_star i = 0 := by
    have hP_eq : poly27ParamsOf σ omegaSeven L M 1 2 1 2 ⟨0, by omega⟩ =
        sevenPoly27Params ζ L M := by
      obtain ⟨hcw1, hcw2⟩ := seven_cw1_cw2 σ hσ hζ3 hζmod
      simp only [poly27ParamsOf, sevenPoly27Params, hcw1, hcw2]
      congr 1
      · rw [frobeniusLift_seven_apply σ hσ hζ3 hζmod]; simp [CubicRing.gen]
      · rw [frobeniusLift_seven_apply σ hσ hζ3 hζmod]; simp [CubicRing.gen, pow_two]
    rw [hP_eq]
    have hG_eval : ∀ i : Fin 27,
        MvPolynomial.eval z_star (G i) = poly27Eval (sevenPoly27Params ζ L M) v_star i := by
      intro i
      dsimp only [G, P_S, v_star, C]
      rw [map_poly27Eval_seven (MvPolynomial.eval z_star) (MvPolynomial.C ζ) L M V i,
        MvPolynomial.eval_C]
    have hInd_zero : ∀ l : Fin 25,
        poly27Eval (sevenPoly27Params ζ L M) v_star (indRowIdx l) = 0 := by
      intro l
      rw [← hG_eval, hQind_spec l, map_mul, MvPolynomial.eval_C]
      have hΦl : MvPolynomial.eval z_star (Φ ⟨l.1, by omega⟩) = 0 := hz_root ⟨l.1, by omega⟩
      dsimp only [Φ] at hΦl; simp only [l.2, ↓reduceDIte] at hΦl
      rw [hΦl, mul_zero]
    intro i
    by_cases h16 : i.1 = 16
    · have hi : i = ⟨16, by omega⟩ := Fin.ext h16
      rw [hi]
      have h25 := congrArg (MvPolynomial.eval z_star) hQ25_spec
      have hΦ25 : MvPolynomial.eval z_star (Φ ⟨25, by omega⟩) = 0 := hz_root ⟨25, by omega⟩
      dsimp only [Φ] at hΦ25
      simp only [show ¬ (25 < 25) by omega, ↓reduceDIte, ↓reduceIte] at hΦ25
      simp only [map_sub, map_mul, hG_eval, hΦ25, mul_zero] at h25
      have h0 : poly27Eval (sevenPoly27Params ζ L M) v_star ⟨0, by omega⟩ = 0 :=
        hInd_zero ⟨0, by omega⟩
      have h8 : poly27Eval (sevenPoly27Params ζ L M) v_star ⟨8, by omega⟩ = 0 :=
        hInd_zero ⟨8, by omega⟩
      rw [h0, h8, mul_zero, sub_zero, sub_zero] at h25
      exact h25
    · by_cases h18 : i.1 = 18
      · have hi : i = ⟨18, by omega⟩ := Fin.ext h18
        rw [hi]
        have h26 := congrArg (MvPolynomial.eval z_star) hQ26_spec
        have hΦ26 : MvPolynomial.eval z_star (Φ ⟨26, by omega⟩) = 0 := hz_root ⟨26, by omega⟩
        dsimp only [Φ] at hΦ26
        simp only [show ¬ (26 < 25) by omega, ↓reduceDIte, show ¬ (26 = 25) by omega,
          ↓reduceIte] at hΦ26
        simp only [map_add, map_sub, map_mul, hG_eval, hΦ26, mul_zero] at h26
        have h2 : poly27Eval (sevenPoly27Params ζ L M) v_star ⟨2, by omega⟩ = 0 :=
          hInd_zero ⟨2, by omega⟩
        have h10 : poly27Eval (sevenPoly27Params ζ L M) v_star ⟨10, by omega⟩ = 0 :=
          hInd_zero ⟨10, by omega⟩
        rw [h2, h10, mul_zero, add_zero, sub_zero] at h26
        exact h26
      · by_cases hlt : i.1 < 16
        · have hl : indRowIdx ⟨i.1, by omega⟩ = i := by
            ext; dsimp only [indRowIdx]; simp only [hlt, ↓reduceDIte]
          rw [← hl]; exact hInd_zero ⟨i.1, by omega⟩
        · by_cases h17 : i.1 = 17
          · have hl : indRowIdx ⟨16, by omega⟩ = i := by
              ext; dsimp only [indRowIdx]
              simp only [show ¬ (16 < 16) by omega, ↓reduceDIte]
              omega
            rw [← hl]; exact hInd_zero ⟨16, by omega⟩
          · have hl : indRowIdx ⟨i.1 - 2, by omega⟩ = i := by
              ext; dsimp only [indRowIdx]
              simp only [show ¬ (i.1 - 2 < 16) by omega, show ¬ (i.1 - 2 = 16) by omega,
                ↓reduceDIte]
              omega
            rw [← hl]; exact hInd_zero ⟨i.1 - 2, by omega⟩
  have hv_cong : ∀ i : Fin 27, (7 : ℤ_[7]) ^ k ∣ v_star i := by
    intro i
    dsimp only [v_star, V, Pi.add_apply]
    rw [map_add]
    refine dvd_add ?_ ?_
    · have h := map_dvd (MvPolynomial.eval z_star) (hV₀_dvd_S i)
      rwa [MvPolynomial.eval_C] at h
    · have h := map_dvd (MvPolynomial.eval z_star) (hΔV_dvd i)
      rw [show C ((7 : ℤ_[7]) ^ (7 * k)) = MvPolynomial.C ((7 : ℤ_[7]) ^ (7 * k)) from rfl,
        MvPolynomial.eval_C] at h
      exact dvd_trans (pow_dvd_pow _ (by omega : k ≤ 7 * k)) h
  have hh_ne : ∃ i : Fin 9, v_star ⟨18 + i.1, by omega⟩ ≠ 0 := by
    refine ⟨⟨1, by omega⟩, ?_⟩
    have h19 : v_star ⟨19, by omega⟩ = (7 : ℤ_[7]) ^ k * z_star ⟨0, by omega⟩ := by
      change MvPolynomial.eval z_star (ι (V0Poly2 ζ r k ⟨19, by omega⟩) + ΔV ⟨19, by omega⟩) = _
      rw [V0Poly2_19, map_add, map_mul ι, hιC, hιX, map_mul]
      dsimp only [C, ΔV, depEmbed]
      rw [MvPolynomial.eval_C, MvPolynomial.eval_X]
      simp
    change v_star ⟨19, by omega⟩ ≠ 0
    rw [h19]
    refine mul_ne_zero (pow_ne_zero k (by norm_num)) ?_
    intro h0
    have := congrArg (PadicInt.toZModPow 1) h0
    rw [hz_star_0_mod1, map_zero] at this
    exact mod7_LM_checks.2.2.2.2.2.2.2 this
  have hg_ne : ∃ i : Fin 9, v_star ⟨9 + i.1, by omega⟩ ≠ 0 := by
    refine ⟨⟨1, by omega⟩, ?_⟩
    have h10_dvd : (7 : ℤ_[7]) ^ (k + 1) ∣
        (v_star ⟨10, by omega⟩ + (7 : ℤ_[7]) ^ k * z_star ⟨0, by omega⟩) := by
      have h1 : (7 : ℤ_[7]) ^ (4 * k) ∣
          (MvPolynomial.eval z_star (V₀ ⟨10, by omega⟩) +
            (7 : ℤ_[7]) ^ k * z_star ⟨0, by omega⟩) := by
        have h := map_dvd (MvPolynomial.eval z_star) (map_dvd ι (V0Poly2_10_approx ζ r k))
        rw [map_pow ι, hιC, map_add ι, map_mul ι, hιC, hιX] at h
        dsimp only [C] at h
        rw [map_pow, MvPolynomial.eval_C, map_add, map_mul, MvPolynomial.eval_C,
          MvPolynomial.eval_X, ← pow_mul, mul_comm k 4] at h
        exact h
      have h2 : (7 : ℤ_[7]) ^ (7 * k) ∣ MvPolynomial.eval z_star (ΔV ⟨10, by omega⟩) := by
        have h := map_dvd (MvPolynomial.eval z_star) (hΔV_dvd ⟨10, by omega⟩)
        rwa [show C ((7 : ℤ_[7]) ^ (7 * k)) = MvPolynomial.C ((7 : ℤ_[7]) ^ (7 * k)) from rfl,
          MvPolynomial.eval_C] at h
      have hdecomp : v_star ⟨10, by omega⟩ + (7 : ℤ_[7]) ^ k * z_star ⟨0, by omega⟩ =
          (MvPolynomial.eval z_star (V₀ ⟨10, by omega⟩) +
            (7 : ℤ_[7]) ^ k * z_star ⟨0, by omega⟩) +
          MvPolynomial.eval z_star (ΔV ⟨10, by omega⟩) := by
        dsimp only [v_star, V, Pi.add_apply]; rw [map_add]; ring
      rw [hdecomp]
      exact dvd_add (dvd_trans (pow_dvd_pow _ (by omega)) h1)
        (dvd_trans (pow_dvd_pow _ (by omega)) h2)
    intro h0
    change v_star ⟨10, by omega⟩ = 0 at h0
    rw [h0, zero_add] at h10_dvd
    obtain ⟨q, hq⟩ := h10_dvd
    rw [pow_succ, mul_assoc] at hq
    have h7k_nz : (7 : ℤ_[7]) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have hq' := mul_left_cancel₀ h7k_nz hq
    have hmod := congrArg (PadicInt.toZModPow 1) hq'
    rw [hz_star_0_mod1, map_mul] at hmod
    have h7z : PadicInt.toZModPow 1 (7 : ℤ_[7]) = 0 :=
      (toZModPow_eq_zero_iff_dvd (p := 7) 1 (7 : ℤ_[7])).mpr (by rw [pow_one, Nat.cast_ofNat])
    rw [h7z, zero_mul] at hmod
    exact mod7_LM_checks.2.2.2.2.2.2.2 hmod
  exact not_diffuse_of_poly27_root σ hσ (seven_hfix σ hσ hζ3 hζmod) omegaSeven k (by omega)
    (seven_hfinH σ hσ hζ3 hζmod k) L M 1 2 1 2
    le_rfl (by omega) (by omega) hL_gt2 le_rfl (by omega) (by omega) hM_gt2
    ⟨0, by omega⟩ (by dsimp; omega) 1 3 (seven_htr σ) isUnit_three_padic7 drop_zero_spec
    v_star hv_cong hg_ne hh_ne hv_root

/-! ### Part 4: Theorem 4 and Corollary 8 (`p = 7`, All `k ≥ 1`) -/

/-- **Theorem 4 (Non-diffuseness of `SL₁^k(𝒪_{D₃})` at `p = 7` for all `k ≥ 1`).** -/
theorem sl1D3GammaK_seven_not_diffuse [Fact (Nat.Prime 7)]
    (σ : CubicPadicInt 7 (-2) 0 ≃+* CubicPadicInt 7 (-2) 0)
    (hσ : IsFrobeniusLift 7 (-2) 0 σ) (k : ℕ) (hk : 1 ≤ k) :
    ¬ Collision.Diffuse (SL1D3GammaK 7 (-2) 0 σ k) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · exact sl1D3GammaK_seven_k1_not_diffuse σ hσ
  · exact sl1D3GammaK_seven_ge2_not_diffuse σ hσ k hk2

/-- **Corollary 8 (Non-left-orderability of `SL₁^k(𝒪_{D₃})` at `p = 7` for all `k ≥ 1`).** -/
theorem sl1D3GammaK_seven_not_isLeftOrderable [Fact (Nat.Prime 7)]
    (σ : CubicPadicInt 7 (-2) 0 ≃+* CubicPadicInt 7 (-2) 0)
    (hσ : IsFrobeniusLift 7 (-2) 0 σ) (k : ℕ) (hk : 1 ≤ k) :
    ¬ Collision.IsLeftOrderable (SL1D3GammaK 7 (-2) 0 σ k) :=
  fun h ↦ sl1D3GammaK_seven_not_diffuse σ hσ k hk h.diffuse

end Collision.D3.Proof
