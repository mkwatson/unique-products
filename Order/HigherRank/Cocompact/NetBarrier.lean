module

public import Order.HigherRank.Cocompact.Statement
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# The netness barrier for Klein-bottle relations

Proves that in any net subgroup of `GLₙ(ℂ)` (in Borel's sense), every element `h` inverted by a
conjugation `g * h * g⁻¹ = h⁻¹` has all eigenvalues equal to `1`
(`net_no_semisimple_klein_relation`). The key step (`klein_relation_opp_eigenvalues`) observes that
`g` swaps the `λ`- and `λ⁻¹`-eigenspaces of `h` whenever `λ² ≠ 1`, so any eigenvector `v₁ + v₂` of
`g` on their direct sum produces an opposite eigenvector `v₁ - v₂`, yielding `-1` in the
eigenvalue subgroup of `g`.
-/

@[expose] public section

namespace Collision.Cocompact.Proof

open Matrix

/-- Any eigenvalue of an invertible matrix in `GLₙ(K)` is nonzero. -/
private lemma eigenvalue_ne_zero_of_gl {K : Type*} [Field K] {n : ℕ}
    (g : GeneralLinearGroup (Fin n) K) {lam : K} {v : Fin n → K}
    (hv : v ≠ 0) (heig : g.1 *ᵥ v = lam • v) : lam ≠ 0 := by
  rintro rfl
  rw [zero_smul] at heig
  apply hv
  calc v = ((g⁻¹ : GeneralLinearGroup (Fin n) K).1 * g.1) *ᵥ v := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
    _ = (g⁻¹ : GeneralLinearGroup (Fin n) K).1 *ᵥ (g.1 *ᵥ v) := (mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [heig, mulVec_zero]

/-- If `h * g = g * h⁻¹`, then `g` sends every `μ`-eigenvector of `h` (with `μ ≠ 0`) to a
`μ⁻¹`-eigenvector of `h`. -/
private lemma mulVec_eigenvector_inv {K : Type*} [Field K] {n : ℕ}
    {g h : GeneralLinearGroup (Fin n) K}
    (hhg : h.1 * g.1 = g.1 * (h⁻¹ : GeneralLinearGroup (Fin n) K).1)
    {μ : K} (hμ : μ ≠ 0) {u : Fin n → K} (hu : h.1 *ᵥ u = μ • u) :
    h.1 *ᵥ (g.1 *ᵥ u) = μ⁻¹ • (g.1 *ᵥ u) := by
  have hinv_u : (h⁻¹ : GeneralLinearGroup (Fin n) K).1 *ᵥ u = μ⁻¹ • u := by
    have h1 : μ • ((h⁻¹ : GeneralLinearGroup (Fin n) K).1 *ᵥ u) = u := by
      rw [← mulVec_smul, ← hu, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, one_mulVec]
    calc (h⁻¹ : GeneralLinearGroup (Fin n) K).1 *ᵥ u
        = μ⁻¹ • (μ • ((h⁻¹ : GeneralLinearGroup (Fin n) K).1 *ᵥ u)) := by
          rw [smul_smul, inv_mul_cancel₀ hμ, one_smul]
      _ = μ⁻¹ • u := by rw [h1]
  rw [mulVec_mulVec, hhg, ← mulVec_mulVec, hinv_u, mulVec_smul]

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
  have hlam0 : lam ≠ 0 := eigenvalue_ne_zero_of_gl h hv₀_ne hv₀_eig
  have hlam_ne_inv : lam ≠ lam⁻¹ := fun heq =>
    hlam2 (by rw [sq]; nth_rw 2 [heq]; exact mul_inv_cancel₀ hlam0)
  have hhg : h.1 * g.1 = g.1 * (h⁻¹ : GeneralLinearGroup (Fin n) K).1 := by
    have hinv : g * h⁻¹ * g⁻¹ = h := by simpa [mul_assoc] using congrArg Inv.inv hrel
    exact congrArg Units.val (by calc h * g = g * h⁻¹ * g⁻¹ * g := by rw [hinv]
      _ = g * h⁻¹ := by simp [mul_assoc])
  let fG : Module.End K (Fin n → K) := Matrix.toLin' g.1
  let fH : Module.End K (Fin n → K) := Matrix.toLin' h.1
  let Wpos : Submodule K (Fin n → K) := LinearMap.ker (fH - lam • LinearMap.id)
  let Wneg : Submodule K (Fin n → K) := LinearMap.ker (fH - lam⁻¹ • LinearMap.id)
  let W : Submodule K (Fin n → K) := Wpos ⊔ Wneg
  have mem_Wpos : ∀ u, u ∈ Wpos ↔ h.1 *ᵥ u = lam • u := fun u => by
    simp [Wpos, fH, LinearMap.mem_ker, sub_eq_zero, Matrix.toLin'_apply]
  have mem_Wneg : ∀ u, u ∈ Wneg ↔ h.1 *ᵥ u = lam⁻¹ • u := fun u => by
    simp [Wneg, fH, LinearMap.mem_ker, sub_eq_zero, Matrix.toLin'_apply]
  have hdisj : ∀ u, u ∈ Wpos → u ∈ Wneg → u = 0 := fun u h1 h2 => by
    rw [mem_Wpos] at h1; rw [mem_Wneg] at h2
    have hsub : (lam - lam⁻¹) • u = 0 := by rw [sub_smul, ← h1, ← h2, sub_self]
    exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hlam_ne_inv)
  have hG_pos : ∀ u ∈ Wpos, g.1 *ᵥ u ∈ Wneg := fun u hu =>
    (mem_Wneg _).mpr (mulVec_eigenvector_inv hhg hlam0 ((mem_Wpos u).mp hu))
  have hG_neg : ∀ u ∈ Wneg, g.1 *ᵥ u ∈ Wpos := fun u hu =>
    (mem_Wpos _).mpr (by
      simpa [inv_inv] using mulVec_eigenvector_inv hhg (inv_ne_zero hlam0) ((mem_Wneg u).mp hu))
  have hWinv : ∀ u ∈ W, fG u ∈ W := by
    intro u hu
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp hu
    change g.1 *ᵥ (v₁ + v₂) ∈ Wpos ⊔ Wneg
    rw [mulVec_add, add_comm]
    exact Submodule.add_mem_sup (hG_neg v₂ hv₂) (hG_pos v₁ hv₁)
  have : Nontrivial W := ⟨⟨⟨v₀, Submodule.mem_sup_left ((mem_Wpos v₀).mpr hv₀_eig)⟩, 0,
    fun h => hv₀_ne (congrArg Subtype.val h)⟩⟩
  obtain ⟨μ, hμ_ev⟩ := Module.End.exists_eigenvalue (fG.restrict hWinv)
  obtain ⟨w, hw⟩ := hμ_ev.exists_hasEigenvector
  have hw_ne : (w : Fin n → K) ≠ 0 := fun h => hw.2 (Subtype.ext h)
  have hw_eig : g.1 *ᵥ (w : Fin n → K) = μ • (w : Fin n → K) :=
    congrArg Subtype.val hw.apply_eq_smul
  have hμ0 : μ ≠ 0 := eigenvalue_ne_zero_of_gl g hw_ne hw_eig
  obtain ⟨v₁, hv₁, v₂, hv₂, hsum⟩ := Submodule.mem_sup.mp w.2
  have heq : g.1 *ᵥ v₂ - μ • v₁ = μ • v₂ - g.1 *ᵥ v₁ := by
    have h1 : g.1 *ᵥ v₁ + g.1 *ᵥ v₂ = μ • v₁ + μ • v₂ := by
      rw [← mulVec_add, ← smul_add, hsum, hw_eig]
    exact eq_sub_of_add_eq (by
      calc g.1 *ᵥ v₂ - μ • v₁ + g.1 *ᵥ v₁ = (g.1 *ᵥ v₁ + g.1 *ᵥ v₂) - μ • v₁ := by abel
        _ = (μ • v₁ + μ • v₂) - μ • v₁ := by rw [h1]
        _ = μ • v₂ := by abel)
  have hzero : g.1 *ᵥ v₂ - μ • v₁ = 0 := hdisj _
    (Wpos.sub_mem (hG_neg v₂ hv₂) (Wpos.smul_mem μ hv₁))
    (heq ▸ Wneg.sub_mem (Wneg.smul_mem μ hv₂) (hG_pos v₁ hv₁))
  have hgv₂ : g.1 *ᵥ v₂ = μ • v₁ := sub_eq_zero.mp hzero
  have hgv₁ : g.1 *ᵥ v₁ = μ • v₂ := (sub_eq_zero.mp (heq.symm.trans hzero)).symm
  refine ⟨μ, hμ0, ⟨w, hw_ne, hw_eig⟩, ⟨v₁ - v₂, ?_, ?_⟩⟩
  · intro hsub
    have hv12 : v₁ = v₂ := sub_eq_zero.mp hsub
    have hv10 : v₁ = 0 := hdisj v₁ hv₁ (hv12 ▸ hv₂)
    exact hw_ne (by rw [← hsum, ← hv12, hv10, add_zero])
  · rw [mulVec_sub, hgv₁, hgv₂, neg_smul, smul_sub, neg_sub]

/-- In a torsion-free subgroup `S ≤ ℂˣ`, any element with square `1` equals `1`. -/
private lemma eq_one_of_sq_eq_one_of_isMulTorsionFree {S : Subgroup ℂˣ}
    (htf : IsMulTorsionFree S) {u : ℂˣ} (hu : u ∈ S) (hsq : (u : ℂ) ^ 2 = 1) : (u : ℂ) = 1 := by
  have hpow : (⟨u, hu⟩ : S) ^ 2 = 1 := Subtype.ext (Units.ext (by simpa using hsq))
  exact congrArg (fun x : S => (x.1 : ℂ))
    (htf.eq_of_pow_eq_pow_of_commute (n := 2) (by decide) (Commute.one_right _)
      (hpow.trans (one_pow 2).symm))

/-- Netness barrier: in any net subgroup `H ≤ GLₙ(ℂ)`, if `g, h ∈ H` satisfy the Klein-bottle
relation `g * h * g⁻¹ = h⁻¹`, then every eigenvalue of `h` equals `1`. -/
theorem net_no_semisimple_klein_relation {n : ℕ}
    {H : Subgroup (GeneralLinearGroup (Fin n) ℂ)} (hnet : IsNetMatrixGroup H)
    {g h : GeneralLinearGroup (Fin n) ℂ} (hg : g ∈ H) (hh : h ∈ H)
    (hrel : g * h * g⁻¹ = h⁻¹) {lam : ℂ}
    (heig : ∃ v : Fin n → ℂ, v ≠ 0 ∧ h.1.mulVec v = lam • v) :
    lam = 1 := by
  obtain ⟨v, hv_ne, hv_eig⟩ := heig
  have hlam0 : lam ≠ 0 := eigenvalue_ne_zero_of_gl h hv_ne hv_eig
  by_cases hlam2 : lam ^ 2 = 1
  · exact eq_one_of_sq_eq_one_of_isMulTorsionFree (hnet h hh) (u := Units.mk0 lam hlam0)
      (Subgroup.subset_closure ⟨v, hv_ne, hv_eig⟩) hlam2
  · obtain ⟨μ, hμ0, ⟨u₁, hu₁_ne, hu₁_eig⟩, ⟨u₂, hu₂_ne, hu₂_eig⟩⟩ :=
      klein_relation_opp_eigenvalues (by norm_num) g h hrel hlam2 ⟨v, hv_ne, hv_eig⟩
    let S := Subgroup.closure
      {ν : ℂˣ | ∃ u : Fin n → ℂ, u ≠ 0 ∧ g.1.mulVec u = (ν : ℂ) • u}
    let μU : ℂˣ := Units.mk0 μ hμ0
    let negμU : ℂˣ := Units.mk0 (-μ) (neg_ne_zero.mpr hμ0)
    have hratio_mem : negμU * μU⁻¹ ∈ S := S.mul_mem
      (Subgroup.subset_closure ⟨u₂, hu₂_ne, hu₂_eig⟩)
      (S.inv_mem (Subgroup.subset_closure ⟨u₁, hu₁_ne, hu₁_eig⟩))
    have hratio_val : ((negμU * μU⁻¹ : ℂˣ) : ℂ) = -1 := by
      simp [negμU, μU, mul_inv_cancel₀ hμ0]
    have h1 := eq_one_of_sq_eq_one_of_isMulTorsionFree (hnet g hg) hratio_mem (by simp [hratio_val])
    rw [hratio_val] at h1
    norm_num at h1

end Collision.Cocompact.Proof
