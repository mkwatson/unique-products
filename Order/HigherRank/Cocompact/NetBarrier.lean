module

public import Order.HigherRank.Cocompact.Statement
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# The netness barrier for Klein-bottle relations

Proves the two netness-barrier theorems:
* `klein_relation_opp_eigenvalues`
* `net_no_semisimple_klein_relation`
-/

@[expose] public section

namespace Collision.Cocompact.Proof

open Matrix

/-- Eigenvalue pairing under a Klein-bottle relation: over an algebraically closed field `K` of
characteristic `≠ 2`, if `g * h * g⁻¹ = h⁻¹` in `GLₙ(K)` and `h` has an eigenvalue `λ` with
`λ² ≠ 1`, then `g` has two opposite nonzero eigenvalues `μ` and `-μ`. -/
theorem klein_relation_opp_eigenvalues {K : Type*} [Field K] [IsAlgClosed K]
    (_hchar : (2 : K) ≠ 0) {n : ℕ} (g h : GeneralLinearGroup (Fin n) K)
    (hrel : g * h * g⁻¹ = h⁻¹) {lam : K} (hlam2 : lam ^ 2 ≠ 1)
    (heig : ∃ v : Fin n → K, v ≠ 0 ∧ h.1.mulVec v = lam • v) :
    ∃ μ : K, μ ≠ 0 ∧
      (∃ u₁ : Fin n → K, u₁ ≠ 0 ∧ g.1.mulVec u₁ = μ • u₁) ∧
      (∃ u₂ : Fin n → K, u₂ ≠ 0 ∧ g.1.mulVec u₂ = (-μ) • u₂) := by
  obtain ⟨v₀, hv₀_ne, hv₀_eig⟩ := heig
  have hlam0 : lam ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hv₀_eig
    apply hv₀_ne
    calc v₀ = (1 : Matrix (Fin n) (Fin n) K) *ᵥ v₀ := (one_mulVec v₀).symm
      _ = ((h⁻¹ : GeneralLinearGroup (Fin n) K).1 * h.1) *ᵥ v₀ := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      _ = (h⁻¹ : GeneralLinearGroup (Fin n) K).1 *ᵥ (h.1 *ᵥ v₀) := (mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hv₀_eig, mulVec_zero]
  have hlam_ne_inv : lam ≠ lam⁻¹ := by
    intro heq
    apply hlam2
    calc lam ^ 2 = lam * lam := sq lam
      _ = lam * lam⁻¹ := by nth_rw 2 [heq]
      _ = 1 := mul_inv_cancel₀ hlam0
  -- From `g * h * g⁻¹ = h⁻¹`, deduce `h * g = g * h⁻¹`.
  have hhg : h.1 * g.1 = g.1 * (h⁻¹ : GeneralLinearGroup (Fin n) K).1 := by
    have hinv : g * h⁻¹ * g⁻¹ = h := by
      have := congrArg Inv.inv hrel
      simpa [mul_assoc] using this
    have hmul : h * g = g * h⁻¹ := by
      calc h * g = (g * h⁻¹ * g⁻¹) * g := by rw [hinv]
        _ = g * h⁻¹ := by simp [mul_assoc]
    exact congrArg Units.val hmul
  let fG : Module.End K (Fin n → K) := Matrix.toLin' g.1
  let fH : Module.End K (Fin n → K) := Matrix.toLin' h.1
  let Wpos : Submodule K (Fin n → K) := LinearMap.ker (fH - lam • LinearMap.id)
  let Wneg : Submodule K (Fin n → K) := LinearMap.ker (fH - lam⁻¹ • LinearMap.id)
  let W : Submodule K (Fin n → K) := Wpos ⊔ Wneg
  have mem_Wpos : ∀ u, u ∈ Wpos ↔ h.1 *ᵥ u = lam • u := fun u => by
    simp [Wpos, fH, LinearMap.mem_ker, sub_eq_zero, Matrix.toLin'_apply]
  have mem_Wneg : ∀ u, u ∈ Wneg ↔ h.1 *ᵥ u = lam⁻¹ • u := fun u => by
    simp [Wneg, fH, LinearMap.mem_ker, sub_eq_zero, Matrix.toLin'_apply]
  have hdisj : ∀ u, u ∈ Wpos → u ∈ Wneg → u = 0 := by
    intro u h1 h2
    rw [mem_Wpos] at h1
    rw [mem_Wneg] at h2
    have hsub : (lam - lam⁻¹) • u = 0 := by
      rw [sub_smul, ← h1, ← h2, sub_self]
    exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hlam_ne_inv)
  have hG_pos : ∀ u ∈ Wpos, g.1 *ᵥ u ∈ Wneg := by
    intro u hu
    rw [mem_Wpos] at hu
    rw [mem_Wneg]
    have hinv_u : (h⁻¹ : GeneralLinearGroup (Fin n) K).1 *ᵥ u = lam⁻¹ • u := by
      have h1 : lam • ((h⁻¹ : GeneralLinearGroup (Fin n) K).1 *ᵥ u) = u := by
        calc lam • ((h⁻¹ : GeneralLinearGroup (Fin n) K).1 *ᵥ u)
            = (h⁻¹ : GeneralLinearGroup (Fin n) K).1 *ᵥ (lam • u) := (mulVec_smul _ _ _).symm
          _ = (h⁻¹ : GeneralLinearGroup (Fin n) K).1 *ᵥ (h.1 *ᵥ u) := by rw [hu]
          _ = ((h⁻¹ : GeneralLinearGroup (Fin n) K).1 * h.1) *ᵥ u := mulVec_mulVec _ _ _
          _ = u := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
      calc (h⁻¹ : GeneralLinearGroup (Fin n) K).1 *ᵥ u
          = lam⁻¹ • (lam • ((h⁻¹ : GeneralLinearGroup (Fin n) K).1 *ᵥ u)) := by
            rw [smul_smul, inv_mul_cancel₀ hlam0, one_smul]
        _ = lam⁻¹ • u := by rw [h1]
    calc h.1 *ᵥ (g.1 *ᵥ u) = (h.1 * g.1) *ᵥ u := mulVec_mulVec _ _ _
      _ = (g.1 * (h⁻¹ : GeneralLinearGroup (Fin n) K).1) *ᵥ u := by rw [hhg]
      _ = g.1 *ᵥ ((h⁻¹ : GeneralLinearGroup (Fin n) K).1 *ᵥ u) := (mulVec_mulVec _ _ _).symm
      _ = g.1 *ᵥ (lam⁻¹ • u) := by rw [hinv_u]
      _ = lam⁻¹ • (g.1 *ᵥ u) := mulVec_smul _ _ _
  have hG_neg : ∀ u ∈ Wneg, g.1 *ᵥ u ∈ Wpos := by
    intro u hu
    rw [mem_Wneg] at hu
    rw [mem_Wpos]
    have hinv_u : (h⁻¹ : GeneralLinearGroup (Fin n) K).1 *ᵥ u = lam • u := by
      have h1 : lam⁻¹ • ((h⁻¹ : GeneralLinearGroup (Fin n) K).1 *ᵥ u) = u := by
        calc lam⁻¹ • ((h⁻¹ : GeneralLinearGroup (Fin n) K).1 *ᵥ u)
            = (h⁻¹ : GeneralLinearGroup (Fin n) K).1 *ᵥ (lam⁻¹ • u) := (mulVec_smul _ _ _).symm
          _ = (h⁻¹ : GeneralLinearGroup (Fin n) K).1 *ᵥ (h.1 *ᵥ u) := by rw [hu]
          _ = ((h⁻¹ : GeneralLinearGroup (Fin n) K).1 * h.1) *ᵥ u := mulVec_mulVec _ _ _
          _ = u := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
      calc (h⁻¹ : GeneralLinearGroup (Fin n) K).1 *ᵥ u
          = lam • (lam⁻¹ • ((h⁻¹ : GeneralLinearGroup (Fin n) K).1 *ᵥ u)) := by
            rw [smul_smul, mul_inv_cancel₀ hlam0, one_smul]
        _ = lam • u := by rw [h1]
    calc h.1 *ᵥ (g.1 *ᵥ u) = (h.1 * g.1) *ᵥ u := mulVec_mulVec _ _ _
      _ = (g.1 * (h⁻¹ : GeneralLinearGroup (Fin n) K).1) *ᵥ u := by rw [hhg]
      _ = g.1 *ᵥ ((h⁻¹ : GeneralLinearGroup (Fin n) K).1 *ᵥ u) := (mulVec_mulVec _ _ _).symm
      _ = g.1 *ᵥ (lam • u) := by rw [hinv_u]
      _ = lam • (g.1 *ᵥ u) := mulVec_smul _ _ _
  have hWinv : ∀ u ∈ W, fG u ∈ W := by
    intro u hu
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp hu
    change g.1 *ᵥ (v₁ + v₂) ∈ Wpos ⊔ Wneg
    rw [mulVec_add, add_comm]
    exact Submodule.add_mem_sup (hG_neg v₂ hv₂) (hG_pos v₁ hv₁)
  have : Nontrivial W := ⟨⟨⟨v₀, Submodule.mem_sup_left ((mem_Wpos v₀).mpr hv₀_eig)⟩, 0,
    fun h => hv₀_ne (congrArg Subtype.val h)⟩⟩
  let T : Module.End K W := fG.restrict hWinv
  obtain ⟨μ, hμ_ev⟩ := Module.End.exists_eigenvalue T
  obtain ⟨w, hw⟩ := hμ_ev.exists_hasEigenvector
  have hw_ne : (w : Fin n → K) ≠ 0 := fun h => hw.2 (Subtype.ext h)
  have hw_eig : g.1 *ᵥ (w : Fin n → K) = μ • (w : Fin n → K) :=
    congrArg Subtype.val hw.apply_eq_smul
  have hμ0 : μ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hw_eig
    apply hw_ne
    calc (w : Fin n → K) = (1 : Matrix (Fin n) (Fin n) K) *ᵥ (w : Fin n → K) :=
          (one_mulVec _).symm
      _ = ((g⁻¹ : GeneralLinearGroup (Fin n) K).1 * g.1) *ᵥ (w : Fin n → K) := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      _ = (g⁻¹ : GeneralLinearGroup (Fin n) K).1 *ᵥ (g.1 *ᵥ (w : Fin n → K)) :=
          (mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hw_eig, mulVec_zero]
  obtain ⟨v₁, hv₁, v₂, hv₂, hsum⟩ := Submodule.mem_sup.mp w.2
  have heq : g.1 *ᵥ v₂ - μ • v₁ = μ • v₂ - g.1 *ᵥ v₁ := by
    have h1 : g.1 *ᵥ v₁ + g.1 *ᵥ v₂ = μ • v₁ + μ • v₂ := by
      rw [← mulVec_add, ← smul_add, hsum, hw_eig]
    exact eq_sub_of_add_eq (by
      calc g.1 *ᵥ v₂ - μ • v₁ + g.1 *ᵥ v₁ = (g.1 *ᵥ v₁ + g.1 *ᵥ v₂) - μ • v₁ := by abel
        _ = (μ • v₁ + μ • v₂) - μ • v₁ := by rw [h1]
        _ = μ • v₂ := by abel)
  have hpos_mem : g.1 *ᵥ v₂ - μ • v₁ ∈ Wpos :=
    Wpos.sub_mem (hG_neg v₂ hv₂) (Wpos.smul_mem μ hv₁)
  have hneg_mem : g.1 *ᵥ v₂ - μ • v₁ ∈ Wneg := by
    rw [heq]
    exact Wneg.sub_mem (Wneg.smul_mem μ hv₂) (hG_pos v₁ hv₁)
  have hzero : g.1 *ᵥ v₂ - μ • v₁ = 0 := hdisj _ hpos_mem hneg_mem
  have hgv₂ : g.1 *ᵥ v₂ = μ • v₁ := sub_eq_zero.mp hzero
  have hgv₁ : g.1 *ᵥ v₁ = μ • v₂ := sub_eq_zero.mp (heq.symm.trans hzero) |>.symm
  refine ⟨μ, hμ0, ⟨w, hw_ne, hw_eig⟩, ⟨v₁ - v₂, ?_, ?_⟩⟩
  · intro hsub
    have hv12 : v₁ = v₂ := sub_eq_zero.mp hsub
    have hv10 : v₁ = 0 := hdisj v₁ hv₁ (hv12 ▸ hv₂)
    have hv20 : v₂ = 0 := hv12 ▸ hv10
    apply hw_ne
    rw [← hsum, hv10, hv20, add_zero]
  · rw [mulVec_sub, hgv₁, hgv₂, neg_smul, smul_sub, neg_sub]

/-- Netness barrier: in any net subgroup `H ≤ GLₙ(ℂ)`, if `g, h ∈ H` satisfy the Klein-bottle
relation `g * h * g⁻¹ = h⁻¹`, then every eigenvalue of `h` equals `1`. -/
theorem net_no_semisimple_klein_relation {n : ℕ}
    {H : Subgroup (GeneralLinearGroup (Fin n) ℂ)} (hnet : IsNetMatrixGroup H)
    {g h : GeneralLinearGroup (Fin n) ℂ} (hg : g ∈ H) (hh : h ∈ H)
    (hrel : g * h * g⁻¹ = h⁻¹) {lam : ℂ}
    (heig : ∃ v : Fin n → ℂ, v ≠ 0 ∧ h.1.mulVec v = lam • v) :
    lam = 1 := by
  obtain ⟨v, hv_ne, hv_eig⟩ := heig
  have hlam0 : lam ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hv_eig
    apply hv_ne
    calc v = (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ v := (one_mulVec v).symm
      _ = ((h⁻¹ : GeneralLinearGroup (Fin n) ℂ).1 * h.1) *ᵥ v := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      _ = (h⁻¹ : GeneralLinearGroup (Fin n) ℂ).1 *ᵥ (h.1 *ᵥ v) := (mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hv_eig, mulVec_zero]
  by_cases hlam2 : lam ^ 2 = 1
  · let lamU : ℂˣ := Units.mk0 lam hlam0
    have hmem : lamU ∈ Subgroup.closure
        {μ : ℂˣ | ∃ u : Fin n → ℂ, u ≠ 0 ∧ h.1.mulVec u = (μ : ℂ) • u} :=
      Subgroup.subset_closure ⟨v, hv_ne, hv_eig⟩
    have htf := hnet h hh
    have hpow : (⟨lamU, hmem⟩ : Subgroup.closure
        {μ : ℂˣ | ∃ u : Fin n → ℂ, u ≠ 0 ∧ h.1.mulVec u = (μ : ℂ) • u}) ^ 2 = 1 := by
      apply Subtype.ext
      apply Units.ext
      simpa [lamU] using hlam2
    have h1 := htf.eq_of_pow_eq_pow_of_commute (n := 2) (by decide)
      (Commute.one_right _) (hpow.trans (one_pow 2).symm)
    exact congrArg (fun x => (x.1 : ℂ)) h1
  · obtain ⟨μ, hμ0, ⟨u₁, hu₁_ne, hu₁_eig⟩, ⟨u₂, hu₂_ne, hu₂_eig⟩⟩ :=
      klein_relation_opp_eigenvalues (by norm_num) g h hrel hlam2 ⟨v, hv_ne, hv_eig⟩
    let S := Subgroup.closure
      {ν : ℂˣ | ∃ u : Fin n → ℂ, u ≠ 0 ∧ g.1.mulVec u = (ν : ℂ) • u}
    let μU : ℂˣ := Units.mk0 μ hμ0
    let negμU : ℂˣ := Units.mk0 (-μ) (neg_ne_zero.mpr hμ0)
    have hμ_mem : μU ∈ S := Subgroup.subset_closure ⟨u₁, hu₁_ne, hu₁_eig⟩
    have hnegμ_mem : negμU ∈ S := Subgroup.subset_closure ⟨u₂, hu₂_ne, hu₂_eig⟩
    have hratio_mem : negμU * μU⁻¹ ∈ S := S.mul_mem hnegμ_mem (S.inv_mem hμ_mem)
    have hratio_val : ((negμU * μU⁻¹ : ℂˣ) : ℂ) = -1 := by
      simp [negμU, μU, mul_inv_cancel₀ hμ0]
    have hpow : (⟨negμU * μU⁻¹, hratio_mem⟩ : S) ^ 2 = 1 := by
      apply Subtype.ext
      apply Units.ext
      simp [hratio_val]
    have htf := hnet g hg
    have h1 := htf.eq_of_pow_eq_pow_of_commute (n := 2) (by decide)
      (Commute.one_right _) (hpow.trans (one_pow 2).symm)
    have hcontra : (-1 : ℂ) = 1 := by
      rw [← hratio_val]
      exact congrArg (fun x => (x.1 : ℂ)) h1
    norm_num at hcontra

end Collision.Cocompact.Proof
