module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Solvable
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Elementary Malcev triangularization and virtual eigenlines for arbitrary solvable groups

This file proves the finite-index common-eigenvector theorem (`virtual_eigen_solvable`), the real
2-dimensional invariant-plane theorem (`exists_plane_solvable`), and Malcev's triangularization
flag theorem (`malcev_flag`) for arbitrary (not necessarily finitely generated) solvable groups
acting linearly on finite-dimensional complex or real vector spaces.

The key elementary ingredient is that if a subgroup `B ≤ GL(V)` has scalar commutators
(`[B, B] ⊆ ℂˣ · I`), then coset representatives of its projective center `Z = {b ∈ B | ∀ b' ∈ B,
ρ b * ρ b' = ρ b' * ρ b}` are `ℂ`-linearly independent in `End_ℂ(V)`, whence `[B : Z] ≤ (dim V)²`.
Combined with strong irreducibility on a minimal finite-index invariant subspace, this yields
`strong_scalar_solvable` by backward induction along the derived series with no Zariski topology
and no finite-generation assumption.
-/

@[expose] public section

namespace AmenUP.SolvableLinear

open Subgroup
open scoped commutatorElement

/-- Finite index of a subgroup of a finite-index subgroup pushed into the ambient group. -/
lemma finiteIndex_map_subtype {G : Type*} [Group G] (K : Subgroup G) [K.FiniteIndex]
    (J : Subgroup K) [J.FiniteIndex] : (J.map K.subtype).FiniteIndex := by
  haveI : Finite (G ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
  haveI : Finite (K ⧸ J) := Subgroup.finite_quotient_of_finiteIndex
  let f : (G ⧸ K) × (K ⧸ J) → G ⧸ (J.map K.subtype) :=
    fun p => QuotientGroup.mk (p.1.out * p.2.out.1)
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    let qG : G ⧸ K := QuotientGroup.mk g
    have hk : qG.out⁻¹ * g ∈ K := QuotientGroup.eq.mp (Quotient.out_eq qG)
    let k : K := ⟨qG.out⁻¹ * g, hk⟩
    let qK : K ⧸ J := QuotientGroup.mk k
    have hj : qK.out⁻¹ * k ∈ J := QuotientGroup.eq.mp (Quotient.out_eq qK)
    refine ⟨(qG, qK), ?_⟩
    change QuotientGroup.mk (s := J.map K.subtype) (qG.out * qK.out.1) = QuotientGroup.mk g
    rw [QuotientGroup.eq]
    refine ⟨qK.out⁻¹ * k, hj, ?_⟩
    change qK.out.1⁻¹ * (qG.out⁻¹ * g) = (qG.out * qK.out.1)⁻¹ * g
    group
  haveI : Finite (G ⧸ (J.map K.subtype)) := Finite.of_surjective f hsurj
  exact ⟨by rw [Subgroup.index_eq_card]; exact Nat.card_pos.ne'⟩

/-- A complex linear representation of a group `G`. -/
abbrev Rep (G V : Type*) [Group G] [AddCommGroup V] [Module ℂ V] :=
  G →* Module.End ℂ V

section Basic

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Rep G V)

lemma rep_mul (g h : G) (v : V) : ρ (g * h) v = ρ g (ρ h v) := by
  rw [map_mul]; rfl

lemma rep_one (v : V) : ρ 1 v = v := by
  rw [map_one]; rfl

lemma rep_injective (g : G) : Function.Injective (ρ g) := by
  intro v w e
  simpa only [← rep_mul, inv_mul_cancel, rep_one] using congrArg (ρ g⁻¹) e

/-- `W` is `H`-invariant under `ρ`. -/
def Stable (H : Subgroup G) (W : Submodule ℂ V) : Prop :=
  ∀ g ∈ H, ∀ w ∈ W, ρ g w ∈ W

/-- Every finite-index subgroup of `G` acts irreducibly on `V`. -/
def Strong : Prop :=
  ∀ K : Subgroup G, K.FiniteIndex → ∀ W : Submodule ℂ V,
    W ≠ ⊥ → Stable ρ K W → W = ⊤

/-- `ρ g` acts as a scalar multiple of the identity. -/
def Scalar (g : G) : Prop :=
  ∃ c : ℂ, ρ g = c • (1 : Module.End ℂ V)

lemma character_of_line {v : V} (nv : v ≠ 0) (line : ∀ x : G, ∃ a : ℂ, ρ x v = a • v) :
    ∃ χ : G →* ℂ, ∀ x : G, ρ x v = χ x • v := by
  choose c hc using line
  refine ⟨⟨⟨c, ?_⟩, ?_⟩, hc⟩
  · apply smul_left_injective ℂ nv
    change c 1 • v = (1 : ℂ) • v
    rw [← hc, rep_one, one_smul]
  · intro x y
    apply smul_left_injective ℂ nv
    change c (x * y) • v = (c x * c y) • v
    rw [← hc, rep_mul, hc, map_smul, hc, mul_comm, mul_smul]

/-- Restriction of `ρ` to an `H`-invariant subspace `W`. -/
def restrict {H : Subgroup G} {W : Submodule ℂ V} (hw : Stable ρ H W) : Rep H W where
  toFun k := (ρ k.1).restrict (hw k.1 k.2)
  map_one' := by ext v; exact rep_one ρ _
  map_mul' x y := by ext v; exact rep_mul ρ _ _ _

end Basic

/-! ### Linear independence of simultaneous eigenvectors and projective coset reps -/

section LinearIndep

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

/-- Nonzero simultaneous eigenvectors for distinct characters `χ : ι → (D →* ℂ)` are `ℂ`-linearly
independent. -/
lemma linearIndependent_simultaneous_eigenvectors {D ι : Type*} [Group D]
    (ρ : Rep D V) (χ : ι → (D →* ℂ)) (hχ : Function.Injective χ)
    (v : ι → V) (hv0 : ∀ i, v i ≠ 0) (heig : ∀ i d, ρ d (v i) = χ i d • v i) :
    LinearIndependent ℂ v := by
  classical
  rw [linearIndependent_iff']
  intro s c hsum
  -- Strong induction on `s.card`
  induction hn : s.card using Nat.strong_induction_on generalizing s c with
  | h n ih =>
    by_cases hne : s.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hne
      by_cases hsub : (s.erase i₀).Nonempty
      · -- Pick `i₁ ∈ s.erase i₀`, find `d ∈ D` separating `χ i₀` and `χ i₁`
        obtain ⟨i₁, hi₁⟩ := hsub
        have hne_i : i₀ ≠ i₁ := (Finset.mem_erase.mp hi₁).1.symm
        have hne_χ : χ i₀ ≠ χ i₁ := fun h => hne_i (hχ h)
        have hex : ∃ d : D, χ i₀ d ≠ χ i₁ d := by
          by_contra hall
          push_neg at hall
          exact hne_χ (MonoidHom.ext hall)
        obtain ⟨d, hd⟩ := hex
        -- Apply `ρ d - χ i₀ d • 1` to `∑ i ∈ s, c i • v i = 0`
        have hzero : ∑ i ∈ s.erase i₀, ((χ i d - χ i₀ d) * c i) • v i = 0 := by
          have h1 : ρ d (∑ i ∈ s, c i • v i) - χ i₀ d • (∑ i ∈ s, c i • v i) = 0 := by
            rw [hsum, map_zero, smul_zero, sub_self]
          rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib] at h1
          have h2 : ∑ i ∈ s, (ρ d (c i • v i) - χ i₀ d • (c i • v i)) =
              ∑ i ∈ s, ((χ i d - χ i₀ d) * c i) • v i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_smul, heig i d, smul_smul, smul_smul, ← sub_smul]
            congr 1; ring
          rw [h2, ← Finset.add_sum_erase _ _ hi₀] at h1
          simpa using h1
        have hcard : (s.erase i₀).card < n := by
          rw [← hn]; exact Finset.card_erase_lt_of_mem hi₀
        have hc_er := ih (s.erase i₀).card hcard (s.erase i₀)
          (fun i => (χ i d - χ i₀ d) * c i) hzero rfl
        have hci1 : c i₁ = 0 := by
          have := hc_er i₁ hi₁
          exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hd.symm)
        have hi₁_mem : i₁ ∈ s := Finset.mem_of_mem_erase hi₁
        have hsum' : ∑ i ∈ s.erase i₁, c i • v i = 0 := by
          rw [← Finset.add_sum_erase s (fun i => c i • v i) hi₁_mem, hci1, zero_smul, zero_add]
            at hsum
          exact hsum
        have hcard' : (s.erase i₁).card < n := by
          rw [← hn]; exact Finset.card_erase_lt_of_mem hi₁_mem
        have hc' := ih (s.erase i₁).card hcard' (s.erase i₁) c hsum' rfl
        intro i hi
        by_cases hii : i = i₁
        · exact hii ▸ hci1
        · exact hc' i (Finset.mem_erase.mpr ⟨hii, hi⟩)
      · -- `s = {i₀}`
        rw [Finset.not_nonempty_iff_eq_empty] at hsub
        have hs : s = {i₀} := by
          ext i
          simp only [Finset.mem_singleton]
          constructor
          · intro hi
            by_contra hne'
            have : i ∈ s.erase i₀ := Finset.mem_erase.mpr ⟨hne', hi⟩
            rw [hsub] at this; exact Finset.notMem_empty i this
          · rintro rfl; exact hi₀
        rw [hs, Finset.sum_singleton] at hsum
        have hci0 : c i₀ = 0 := (smul_eq_zero.mp hsum).resolve_right (hv0 i₀)
        intro i hi
        rw [hs, Finset.mem_singleton] at hi
        exact hi ▸ hci0
    · intro i hi; exact False.elim (hne ⟨i, hi⟩)

/-- **Projective center index lemma.** If `B` acts on `V` via `ρ : Rep B V` with scalar
commutators (`∀ x y : B, ∃ c : ℂ, ρ ⁅x, y⁆ = c • 1`), then coset representatives of
`Z = {b : B | ∀ b' : B, ρ b * ρ b' = ρ b' * ρ b}` are `ℂ`-linearly independent in `End_ℂ(V)`. -/
lemma linearIndependent_coset_reps_of_scalar_comm [Nontrivial V] {B ι : Type*} [Group B]
    (ρ : Rep B V)
    (hcomm : ∀ x y : B, ∃ c : ℂ, ρ ⁅x, y⁆ = c • (1 : Module.End ℂ V))
    (rep : ι → B)
    (hdist : ∀ i j : ι, i ≠ j → ∃ h : B, ρ h * ρ (rep i * (rep j)⁻¹) ≠ ρ (rep i * (rep j)⁻¹) * ρ h) :
    LinearIndependent ℂ (fun i => ρ (rep i)) := by
  classical
  -- For every `h, b : B`, `ρ h * ρ b * (ρ h)⁻¹ = c(h, b) • ρ b`
  have hconj : ∀ h b : B, ∃ c : ℂ, ρ h * ρ b * ρ h⁻¹ = c • ρ b := by
    intro h b
    obtain ⟨c, hc⟩ := hcomm h b
    refine ⟨c, ?_⟩
    have h1 : h * b * h⁻¹ = ⁅h, b⁆ * b := by simp [commutatorElement_def, mul_assoc]
    rw [← map_mul, ← map_mul, h1, map_mul, hc, smul_mul_assoc, one_mul]
  rw [linearIndependent_iff']
  intro s c hsum
  induction hn : s.card using Nat.strong_induction_on generalizing s c with
  | h n ih =>
    by_cases hne : s.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hne
      by_cases hsub : (s.erase i₀).Nonempty
      · obtain ⟨i₁, hi₁⟩ := hsub
        have hne_i : i₀ ≠ i₁ := (Finset.mem_erase.mp hi₁).1.symm
        obtain ⟨h, hh⟩ := hdist i₀ i₁ hne_i
        choose lam hlam using fun i => hconj h (rep i)
        have hlam_ne : lam i₀ ≠ lam i₁ := by
          intro heq
          apply hh
          have h0 := hlam i₀
          have h1 := hlam i₁
          have ha0 : ρ h * ρ (rep i₀) = lam i₀ • (ρ (rep i₀) * ρ h) := by
            calc ρ h * ρ (rep i₀) = (ρ h * ρ (rep i₀) * ρ h⁻¹) * ρ h := by
                  simp only [← map_mul]; congr 1; group
              _ = (lam i₀ • ρ (rep i₀)) * ρ h := by rw [h0]
              _ = lam i₀ • (ρ (rep i₀) * ρ h) := smul_mul_assoc _ _ _
          have ha1 : ρ h * ρ (rep i₁) = lam i₁ • (ρ (rep i₁) * ρ h) := by
            calc ρ h * ρ (rep i₁) = (ρ h * ρ (rep i₁) * ρ h⁻¹) * ρ h := by
                  simp only [← map_mul]; congr 1; group
              _ = (lam i₁ • ρ (rep i₁)) * ρ h := by rw [h1]
              _ = lam i₁ • (ρ (rep i₁) * ρ h) := smul_mul_assoc _ _ _
          have h1inv : ρ (rep i₁)⁻¹ * ρ h = lam i₁ • (ρ h * ρ (rep i₁)⁻¹) := by
            have hstep := congrArg (fun T => ρ (rep i₁)⁻¹ * T * ρ (rep i₁)⁻¹) ha1
            have hL : ρ (rep i₁)⁻¹ * (ρ h * ρ (rep i₁)) * ρ (rep i₁)⁻¹ = ρ (rep i₁)⁻¹ * ρ h := by
              simp only [← map_mul]; congr 1; group
            have hR : ρ (rep i₁)⁻¹ * (lam i₁ • (ρ (rep i₁) * ρ h)) * ρ (rep i₁)⁻¹ =
                lam i₁ • (ρ h * ρ (rep i₁)⁻¹) := by
              rw [mul_smul_comm, smul_mul_assoc]
              congr 1
              simp only [← map_mul]; congr 1; group
            rw [hL, hR] at hstep
            exact hstep
          have hlam1_ne : lam i₁ ≠ 0 := by
            intro hz
            rw [hz, zero_smul] at h1
            have h2 : ρ (rep i₁) = 0 := by
              calc ρ (rep i₁) = ρ (h⁻¹ * (h * rep i₁ * h⁻¹) * h) := by congr 1; group
                _ = ρ h⁻¹ * (ρ h * ρ (rep i₁) * ρ h⁻¹) * ρ h := by simp only [map_mul]
                _ = 0 := by rw [h1, mul_zero, zero_mul]
            obtain ⟨v, hv⟩ := exists_ne (0 : V)
            have hv0 : ρ (rep i₁) v = 0 := by rw [h2]; rfl
            exact hv (rep_injective ρ (rep i₁) (hv0.trans (map_zero _).symm))
          calc ρ h * ρ (rep i₀ * (rep i₁)⁻¹)
              = (ρ h * ρ (rep i₀)) * ρ (rep i₁)⁻¹ := by rw [map_mul, mul_assoc]
            _ = (lam i₀ • (ρ (rep i₀) * ρ h)) * ρ (rep i₁)⁻¹ := by rw [ha0]
            _ = lam i₁ • (ρ (rep i₀) * (ρ h * ρ (rep i₁)⁻¹)) := by rw [heq, smul_mul_assoc, mul_assoc]
            _ = ρ (rep i₀) * (lam i₁ • (ρ h * ρ (rep i₁)⁻¹)) := by rw [mul_smul_comm]
            _ = ρ (rep i₀) * (ρ (rep i₁)⁻¹ * ρ h) := by rw [← h1inv]
            _ = ρ (rep i₀ * (rep i₁)⁻¹) * ρ h := by rw [map_mul, mul_assoc]
        have hzero : ∑ i ∈ s.erase i₀, ((lam i - lam i₀) * c i) • ρ (rep i) = 0 := by
          have h1 : ρ h * (∑ i ∈ s, c i • ρ (rep i)) * ρ h⁻¹ -
              lam i₀ • (∑ i ∈ s, c i • ρ (rep i)) = 0 := by
            rw [hsum, mul_zero, zero_mul, smul_zero, sub_self]
          rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, ← Finset.sum_sub_distrib] at h1
          have h2 : ∑ i ∈ s, (ρ h * (c i • ρ (rep i)) * ρ h⁻¹ - lam i₀ • (c i • ρ (rep i))) =
              ∑ i ∈ s, ((lam i - lam i₀) * c i) • ρ (rep i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [mul_smul_comm, smul_mul_assoc, hlam i, smul_smul, smul_smul, ← sub_smul]
            congr 1; ring
          rw [h2, ← Finset.add_sum_erase _ _ hi₀] at h1
          simpa using h1
        have hcard : (s.erase i₀).card < n := by
          rw [← hn]; exact Finset.card_erase_lt_of_mem hi₀
        have hc_er := ih (s.erase i₀).card hcard (s.erase i₀)
          (fun i => (lam i - lam i₀) * c i) hzero rfl
        have hci1 : c i₁ = 0 :=
          (mul_eq_zero.mp (hc_er i₁ hi₁)).resolve_left (sub_ne_zero.mpr hlam_ne.symm)
        have hi₁_mem : i₁ ∈ s := Finset.mem_of_mem_erase hi₁
        have hsum' : ∑ i ∈ s.erase i₁, c i • ρ (rep i) = 0 := by
          rw [← Finset.add_sum_erase s (fun i => c i • ρ (rep i)) hi₁_mem, hci1, zero_smul, zero_add]
            at hsum
          exact hsum
        have hcard' : (s.erase i₁).card < n := by
          rw [← hn]; exact Finset.card_erase_lt_of_mem hi₁_mem
        have hc' := ih (s.erase i₁).card hcard' (s.erase i₁) c hsum' rfl
        intro i hi
        by_cases hii : i = i₁
        · exact hii ▸ hci1
        · exact hc' i (Finset.mem_erase.mpr ⟨hii, hi⟩)
      · rw [Finset.not_nonempty_iff_eq_empty] at hsub
        have hs : s = {i₀} := by
          ext i; simp only [Finset.mem_singleton]
          constructor
          · intro hi; by_contra hne'
            have : i ∈ s.erase i₀ := Finset.mem_erase.mpr ⟨hne', hi⟩
            rw [hsub] at this; exact Finset.notMem_empty i this
          · rintro rfl; exact hi₀
        rw [hs, Finset.sum_singleton] at hsum
        have hci0 : c i₀ = 0 := by
          by_contra hc0
          have hzero : ρ (rep i₀) = 0 := (smul_eq_zero.mp hsum).resolve_left hc0
          obtain ⟨v, hv⟩ := exists_ne (0 : V)
          have h1 : ρ (rep i₀) v = 0 := by rw [hzero]; rfl
          exact hv (rep_injective ρ (rep i₀) (h1.trans (map_zero _).symm))
        intro i hi
        rw [hs, Finset.mem_singleton] at hi
        exact hi ▸ hci0
    · intro i hi; exact False.elim (hne ⟨i, hi⟩)

end LinearIndep

/-! ### Strong irreducibility forces scalars on arbitrary solvable groups -/

section SolvableScalar

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] [Nontrivial V]

lemma minimal_subspace (ρ : Rep G V) (P : Subgroup G → Prop) (pt : P ⊤) :
    ∃ (H : Subgroup G) (W : Submodule ℂ V), P H ∧ W ≠ ⊥ ∧ Stable ρ H W ∧
      ∀ (K : Subgroup G) (U : Submodule ℂ V), P K → U ≠ ⊥ → Stable ρ K U → U ≤ W → U = W := by
  classical
  let good := fun n => ∃ (H : Subgroup G) (W : Submodule ℂ V), P H ∧ W ≠ ⊥ ∧ Stable ρ H W ∧
    Module.finrank ℂ W = n
  have ex : ∃ n, good n := ⟨_, ⊤, ⊤, pt, top_ne_bot, fun _ _ _ _ => Submodule.mem_top, rfl⟩
  obtain ⟨H, W, p, nw, h, e⟩ := Nat.find_spec ex
  refine ⟨H, W, p, nw, h, fun K U pk nu hu le => ?_⟩
  by_contra ne
  have small := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le ne)
  rw [e] at small
  exact Nat.find_min ex small ⟨K, U, pk, nu, hu, rfl⟩

lemma commuting_common_eigenvector (ρ : Rep G V) (co : ∀ x y : G, ρ x * ρ y = ρ y * ρ x) :
    ∃ (v : V), v ≠ 0 ∧ ∃ χ : G →* ℂ, ∀ x : G, ρ x v = χ x • v := by
  obtain ⟨_, W, rfl, nw, hw, m⟩ := minimal_subspace ρ (fun K => K = ⊤) rfl
  haveI := Submodule.nontrivial_iff_ne_bot.mpr nw
  obtain ⟨v, nv⟩ := exists_ne (0 : W)
  have ne : v.1 ≠ 0 := fun e => nv (Subtype.ext e)
  refine ⟨v.1, ne, character_of_line ρ ne (fun x => ?_)⟩
  let f : Module.End ℂ W := (ρ x).restrict (hw x (mem_top _))
  obtain ⟨c, hc⟩ := f.exists_eigenvalue
  obtain ⟨a, ha⟩ := hc.exists_hasEigenvector
  let U := W ⊓ (ρ x).eigenspace c
  have au : a.1 ∈ U := ⟨a.2, Module.End.mem_eigenspace_iff.mpr
    (congrArg Subtype.val ha.apply_eq_smul)⟩
  have un : U ≠ ⊥ := by
    intro eq
    rw [eq] at au
    exact ha.2 (Subtype.ext (by simpa using au))
  have stable : Stable ρ ⊤ U := by
    intro g hg w h
    refine ⟨hw _ hg _ h.1, Module.End.mem_eigenspace_iff.mpr ?_⟩
    have e : ρ x (ρ g w) = ρ g (ρ x w) := LinearMap.congr_fun (co x g) w
    rw [e, Module.End.mem_eigenspace_iff.mp h.2, map_smul]
  have uv : v.1 ∈ U := by rw [m _ _ rfl un stable inf_le_left]; exact v.2
  exact ⟨c, Module.End.mem_eigenspace_iff.mp uv.2⟩

lemma central_scalar {ρ : Rep G V} (strong : Strong ρ) (x : G) (K : Subgroup G)
    (fk : K.FiniteIndex) (key : ∀ k ∈ K, ρ (k * x * k⁻¹) = ρ x) : Scalar ρ x := by
  obtain ⟨c, hc⟩ := (ρ x).exists_eigenvalue
  have top : (ρ x).eigenspace c = ⊤ := by
    apply strong K fk _ hc
    intro k hk w hw
    have e : ρ x (ρ k w) = ρ k (ρ x w) := by
      calc ρ x (ρ k w) = ρ (k * x * k⁻¹) (ρ k w) := by rw [key _ hk]
        _ = ρ k (ρ x w) := by rw [← rep_mul, inv_mul_cancel_right, rep_mul]
    rw [Module.End.mem_eigenspace_iff, e, Module.End.mem_eigenspace_iff.mp hw, map_smul]
  refine ⟨c, ?_⟩
  ext v
  exact Module.End.mem_eigenspace_iff.mp (show v ∈ (ρ x).eigenspace c by simp [top])

/-- Any normal subgroup `D ◁ G` (not necessarily finitely generated!) whose image under a strongly
irreducible representation `ρ` is commutative must act by scalars. -/
lemma normal_comm_scalar {ρ : Rep G V} (strong : Strong ρ) (D : Subgroup G) [D.Normal]
    (co : ∀ x y : D, ρ x.1 * ρ y.1 = ρ y.1 * ρ x.1) : ∀ x ∈ D, Scalar ρ x := by
  obtain ⟨v, nv, χ, eig⟩ := commuting_common_eigenvector (ρ.comp D.subtype) co
  change ∀ x : D, ρ x.1 v = χ x • v at eig
  -- Action of `G` on characters `D →* ℂ`: `(conjChar g) a = χ (g⁻¹ * a * g)`
  let conjChar : G → (D →* ℂ) := fun g =>
    χ.comp (MulAut.conjNormal g⁻¹).toMonoidHom
  let stab : Subgroup G :=
    { carrier := {g | conjChar g = χ}
      one_mem' := by ext a; simp [conjChar]
      mul_mem' := by
        intro g₁ g₂ hg₁ hg₂
        ext a
        have h1 := DFunLike.congr_fun hg₁ a
        have h2 := DFunLike.congr_fun hg₂ (MulAut.conjNormal g₁⁻¹ a)
        simpa [conjChar, mul_inv_rev, mul_assoc] using h2.trans h1
      inv_mem' := by
        intro g hg
        ext a
        have h := DFunLike.congr_fun hg (MulAut.conjNormal g a)
        simpa [conjChar, mul_assoc] using h.symm }
  -- The orbit `Set.range conjChar` is finite (linearly independent eigenvectors in `V`!)
  have hfin_orbit : (Set.range conjChar).Finite := by
    classical
    by_contra hinf
    -- Wait: simply show `Finite (Set.range conjChar)` via `LinearIndependent`!
    let ι := Set.range conjChar
    choose rep hrep using fun i : ι => i.2
    have hli : LinearIndependent ℂ (fun i : ι => ρ (rep i) v) := by
      refine linearIndependent_simultaneous_eigenvectors (ρ.comp D.subtype)
        (fun i => i.1) Subtype.val_injective (fun i => ρ (rep i) v)
        (fun i h => nv (rep_injective ρ (rep i) (h.trans (map_zero _).symm))) ?_
      intro i d
      have hcd : conjChar (rep i) d = i.1 d := congrArg (fun f => f d) (hrep i)
      rw [← hcd]
      change ρ d.1 (ρ (rep i) v) = χ (MulAut.conjNormal (rep i)⁻¹ d) • ρ (rep i) v
      have hcomm : d.1 * rep i = rep i * (MulAut.conjNormal (rep i)⁻¹ d).1 := by
        change d.1 * rep i = rep i * ((rep i)⁻¹ * d.1 * ((rep i)⁻¹)⁻¹)
        group
      rw [← rep_mul, hcomm, rep_mul, eig, map_smul]
    exact hinf (Set.finite_coe_iff.mp hli.finite)
  have hfin_stab : stab.FiniteIndex := by
    have : Finite (Set.range conjChar) := hfin_orbit.to_subtype
    let f : G ⧸ stab → Set.range conjChar :=
      Quotient.lift (fun g => ⟨conjChar g, ⟨g, rfl⟩⟩) (by
        intro g₁ g₂ h
        apply Subtype.ext
        have hmem : g₁⁻¹ * g₂ ∈ stab := QuotientGroup.leftRel_apply.mp h
        ext a
        have h1 : χ (MulAut.conjNormal (g₁⁻¹ * g₂)⁻¹ (MulAut.conjNormal g₁⁻¹ a)) =
            χ (MulAut.conjNormal g₁⁻¹ a) := DFunLike.congr_fun hmem (MulAut.conjNormal g₁⁻¹ a)
        have h2 : MulAut.conjNormal (g₁⁻¹ * g₂)⁻¹ (MulAut.conjNormal g₁⁻¹ a) =
            MulAut.conjNormal g₂⁻¹ a := by
          ext; change ((g₁⁻¹ * g₂)⁻¹ * (g₁⁻¹ * a.1 * (g₁⁻¹)⁻¹) * ((g₁⁻¹ * g₂)⁻¹)⁻¹) =
            g₂⁻¹ * a.1 * (g₂⁻¹)⁻¹
          group
        rw [h2] at h1
        exact h1.symm)
    have hfinj : Function.Injective f := by
      intro q₁ q₂ hq
      obtain ⟨g₁, rfl⟩ := Quotient.exists_rep q₁
      obtain ⟨g₂, rfl⟩ := Quotient.exists_rep q₂
      change QuotientGroup.mk (s := stab) g₁ = QuotientGroup.mk (s := stab) g₂
      rw [QuotientGroup.eq]
      have heq : conjChar g₁ = conjChar g₂ := congrArg Subtype.val hq
      ext a
      have h1 : χ (MulAut.conjNormal g₁⁻¹ (MulAut.conjNormal g₁ a)) =
          χ (MulAut.conjNormal g₂⁻¹ (MulAut.conjNormal g₁ a)) :=
        DFunLike.congr_fun heq (MulAut.conjNormal g₁ a)
      have h2 : MulAut.conjNormal g₁⁻¹ (MulAut.conjNormal g₁ a) = a := by
        ext; change g₁⁻¹ * (g₁ * a.1 * g₁⁻¹) * (g₁⁻¹)⁻¹ = a.1; group
      have h3 : MulAut.conjNormal g₂⁻¹ (MulAut.conjNormal g₁ a) =
          MulAut.conjNormal (g₁⁻¹ * g₂)⁻¹ a := by
        ext; change g₂⁻¹ * (g₁ * a.1 * g₁⁻¹) * (g₂⁻¹)⁻¹ =
          (g₁⁻¹ * g₂)⁻¹ * a.1 * ((g₁⁻¹ * g₂)⁻¹)⁻¹; group
      rw [h2, h3] at h1
      exact h1.symm
    have : Finite (G ⧸ stab) := Finite.of_injective f hfinj
    exact ⟨by rw [Subgroup.index_eq_card]; exact Nat.card_pos.ne'⟩
  let U : Submodule ℂ V := ⨅ a : D, (ρ a.1).eigenspace (χ a)
  have hmemU (w : V) : w ∈ U ↔ ∀ a : D, ρ a.1 w = χ a • w := by
    simp [U, Submodule.mem_iInf]
  have hUne : U ≠ ⊥ := fun e => nv (by simpa [e] using (hmemU v).mpr eig)
  have hUtop : U = ⊤ := by
    apply strong stab hfin_stab U hUne
    intro g hg w hw
    rw [hmemU] at hw ⊢
    intro a
    have hga : χ (MulAut.conjNormal g⁻¹ a) = χ a := DFunLike.congr_fun hg a
    have hcomm : a.1 * g = g * (MulAut.conjNormal g⁻¹ a).1 := by
      change a.1 * g = g * (g⁻¹ * a.1 * (g⁻¹)⁻¹); group
    rw [← rep_mul, hcomm, rep_mul, hw, map_smul, hga]
  intro x hx
  refine ⟨χ ⟨x, hx⟩, ?_⟩
  ext w
  exact (hmemU w).mp (by simp [hUtop]) ⟨x, hx⟩

/-- Backward induction step: if `B ◁ G` has scalar commutators under a strongly irreducible
representation `ρ`, then every element of `B` acts as a scalar. -/
lemma normal_scalar_of_commutator_scalar {ρ : Rep G V} (strong : Strong ρ)
    (B : Subgroup G) [B.Normal]
    (hcomm : ∀ x y : B, Scalar ρ ⁅x.1, y.1⁆) :
    ∀ b ∈ B, Scalar ρ b := by
  classical
  -- Projective center `Z = {b ∈ B | ∀ b' ∈ B, ρ b * ρ b' = ρ b' * ρ b}`
  let Z : Subgroup G :=
    { carrier := {b | b ∈ B ∧ ∀ b' ∈ B, ρ b * ρ b' = ρ b' * ρ b}
      one_mem' := ⟨B.one_mem, fun b' _ => by simp⟩
      mul_mem' := by
        rintro a b ⟨ha, hca⟩ ⟨hb, hcb⟩
        refine ⟨B.mul_mem ha hb, fun b' hb' => ?_⟩
        rw [map_mul, mul_assoc, hcb b' hb', ← mul_assoc, hca b' hb', mul_assoc]
      inv_mem' := by
        rintro a ⟨ha, hca⟩
        refine ⟨B.inv_mem ha, fun b' hb' => ?_⟩
        calc ρ a⁻¹ * ρ b' = ρ (a⁻¹ * b') := (map_mul ρ a⁻¹ b').symm
          _ = ρ (a⁻¹ * (b' * a) * a⁻¹) := by congr 1; group
          _ = ρ a⁻¹ * (ρ b' * ρ a) * ρ a⁻¹ := by simp only [map_mul]
          _ = ρ a⁻¹ * (ρ a * ρ b') * ρ a⁻¹ := by rw [← hca b' hb']
          _ = ρ (a⁻¹ * (a * b') * a⁻¹) := by simp only [map_mul]
          _ = ρ (b' * a⁻¹) := by congr 1; group
          _ = ρ b' * ρ a⁻¹ := map_mul ρ b' a⁻¹ }
  have hZnorm : Z.Normal := ⟨fun z hz g => by
    refine ⟨Subgroup.Normal.conj_mem inferInstance z hz.1 g, fun b' hb' => ?_⟩
    have hb'' : g⁻¹ * b' * g ∈ B := by simpa using Subgroup.Normal.conj_mem inferInstance b' hb' g⁻¹
    have h1 := congrArg (fun T => ρ g * T * ρ g⁻¹) (hz.2 _ hb'')
    have hL : ρ g * (ρ z * ρ (g⁻¹ * b' * g)) * ρ g⁻¹ = ρ (g * z * g⁻¹) * ρ b' := by
      simp only [← map_mul]; congr 1; group
    have hR : ρ g * (ρ (g⁻¹ * b' * g) * ρ z) * ρ g⁻¹ = ρ b' * ρ (g * z * g⁻¹) := by
      simp only [← map_mul]; congr 1; group
    rw [hL, hR] at h1
    exact h1⟩
  have hZscalar : ∀ z ∈ Z, Scalar ρ z :=
    normal_comm_scalar strong Z (fun x y => x.2.2 y.1 y.2.1)
  let ZB : Subgroup B := Z.subgroupOf B
  have hfin_BZ : Finite (B ⧸ ZB) := by
    let rep : (B ⧸ ZB) → B := Quotient.out
    have hli : LinearIndependent ℂ (fun q : B ⧸ ZB => ρ (rep q).1) := by
      refine linearIndependent_coset_reps_of_scalar_comm (ρ.comp B.subtype) hcomm rep ?_
      intro q₁ q₂ hne
      by_contra hall
      push_neg at hall
      apply hne
      have hmem : (rep q₁ * (rep q₂)⁻¹).1 ∈ Z :=
        ⟨(rep q₁ * (rep q₂)⁻¹).2, fun b' hb' => (hall ⟨b', hb'⟩).symm⟩
      have hrel : (rep q₁)⁻¹ * rep q₂ ∈ ZB := by
        have hinv : (rep q₂ * (rep q₁)⁻¹).1 ∈ Z := by
          have := Z.inv_mem hmem
          simpa using this
        have hconj := Subgroup.Normal.conj_mem hZnorm _ hinv (rep q₁)⁻¹.1
        change ((rep q₁)⁻¹ * rep q₂).1 ∈ Z
        simpa [mul_assoc] using hconj
      have hq : QuotientGroup.mk (s := ZB) (rep q₁) = QuotientGroup.mk (s := ZB) (rep q₂) :=
        QuotientGroup.eq.mpr hrel
      simpa [rep] using hq
    exact hli.finite
  haveI : ZB.Normal := ⟨fun z hz b => by
    change (b * z * b⁻¹).1 ∈ Z
    exact Subgroup.Normal.conj_mem hZnorm z.1 hz b.1⟩
  let conjAct : G →* Equiv.Perm (B ⧸ ZB) :=
    { toFun := fun g =>
        { toFun := QuotientGroup.map ZB ZB (MulAut.conjNormal g).toMonoidHom (by
            rintro ⟨z, hzB⟩ hz
            exact Subgroup.Normal.conj_mem hZnorm z hz g)
          invFun := QuotientGroup.map ZB ZB (MulAut.conjNormal g⁻¹).toMonoidHom (by
            rintro ⟨z, hzB⟩ hz
            exact Subgroup.Normal.conj_mem hZnorm z hz g⁻¹)
          left_inv := fun q => by
            obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
            change QuotientGroup.mk (MulAut.conjNormal g⁻¹ (MulAut.conjNormal g b)) = _
            congr 1; ext; simp
          right_inv := fun q => by
            obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
            change QuotientGroup.mk (MulAut.conjNormal g (MulAut.conjNormal g⁻¹ b)) = _
            congr 1; ext; simp }
      map_one' := by
        ext q; obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
        change QuotientGroup.mk (MulAut.conjNormal (1 : G) b) = _; congr 1; ext; simp
      map_mul' := fun g₁ g₂ => by
        ext q; obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
        change QuotientGroup.mk (MulAut.conjNormal (g₁ * g₂) b) =
          QuotientGroup.mk (MulAut.conjNormal g₁ (MulAut.conjNormal g₂ b))
        congr 1; ext; simp [mul_assoc] }
  let K₁ : Subgroup G := conjAct.ker
  have hfin_K₁ : K₁.FiniteIndex := by
    haveI : Finite (Equiv.Perm (B ⧸ ZB)) := inferInstance
    haveI : Finite (G ⧸ K₁) :=
      Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange conjAct).symm.toEquiv
    exact ⟨by rw [Subgroup.index_eq_card]; exact Nat.card_pos.ne'⟩
  -- For `k ∈ K₁` and `b ∈ B`, `k * b * k⁻¹ * b⁻¹ ∈ Z`, hence `ρ (k * b * k⁻¹) = c • ρ b`
  -- with `c ^ (finrank ℂ V) = 1`!
  have hK₁_scalar : ∀ (k : K₁) (b : B), ∃ c : ℂ,
      c ^ (Module.finrank ℂ V) = 1 ∧ ρ (k.1 * b.1 * k.1⁻¹) = c • ρ b.1 := by
    intro k b
    have hfix : conjAct k.1 (QuotientGroup.mk b) = QuotientGroup.mk b := by
      have hk : conjAct k.1 = 1 := k.2
      rw [hk]; rfl
    have hrel : (MulAut.conjNormal k.1 b)⁻¹ * b ∈ ZB := QuotientGroup.eq.mp hfix
    have hmemZ : k.1 * b.1 * k.1⁻¹ * b.1⁻¹ ∈ Z := by
      have h1 : b⁻¹ * MulAut.conjNormal k.1 b ∈ ZB := by simpa using ZB.inv_mem hrel
      have h1' : (b⁻¹ * MulAut.conjNormal k.1 b).1 ∈ Z := h1
      have h2 := Subgroup.Normal.conj_mem hZnorm _ h1' b.1
      simpa [mul_assoc] using h2
    obtain ⟨c, hc⟩ := hZscalar _ hmemZ
    refine ⟨c, ?_, ?_⟩
    · have hmul : ρ (k.1 * b.1 * k.1⁻¹) = c • ρ b.1 := by
        have h1 : k.1 * b.1 * k.1⁻¹ = (k.1 * b.1 * k.1⁻¹ * b.1⁻¹) * b.1 := by group
        rw [h1, map_mul, hc, smul_mul_assoc, one_mul]
      have hdet1 : LinearMap.det (ρ (k.1 * b.1 * k.1⁻¹)) = LinearMap.det (ρ b.1) := by
        have h1 : LinearMap.det (ρ k.1 * ρ k.1⁻¹) = 1 := by
          rw [← map_mul, mul_inv_cancel, map_one, map_one]
        rw [map_mul, map_mul, map_mul, map_mul, mul_comm (LinearMap.det (ρ k.1)), mul_assoc,
          ← map_mul LinearMap.det, h1, mul_one]
      have hdet2 : LinearMap.det (c • ρ b.1) = c ^ Module.finrank ℂ V * LinearMap.det (ρ b.1) :=
        LinearMap.det_smul c (ρ b.1)
      have hdet_ne : LinearMap.det (ρ b.1) ≠ 0 := by
        intro hz
        have h1 : LinearMap.det (ρ b.1 * ρ b.1⁻¹) = 1 := by
          rw [← map_mul, mul_inv_cancel, map_one, map_one]
        rw [map_mul, hz, zero_mul] at h1
        exact zero_ne_one h1
      rw [hmul, hdet2] at hdet1
      exact mul_right_cancel₀ hdet_ne (by simpa using hdet1)
    · have h1 : k.1 * b.1 * k.1⁻¹ = (k.1 * b.1 * k.1⁻¹ * b.1⁻¹) * b.1 := by group
      rw [h1, map_mul, hc, smul_mul_assoc, one_mul]
  let r : ℕ := Module.finrank ℂ V
  have hr : 0 < r := Module.finrank_pos
  have hscalar_unique : ∀ (b : B) (c₁ c₂ : ℂ), c₁ • ρ b.1 = c₂ • ρ b.1 → c₁ = c₂ := by
    intro b c₁ c₂ h
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hbv : ρ b.1 v ≠ 0 := fun h0 => hv (rep_injective ρ b.1 (h0.trans (map_zero _).symm))
    exact smul_left_injective ℂ hbv (LinearMap.congr_fun h v)
  let rootType := {c : ℂ // c ^ r = 1}
  have : Finite rootType := by
    have hfin : ({c : ℂ | c ^ r = 1}).Finite := by
      have hsub : {c : ℂ | c ^ r = 1} ⊆ (Polynomial.X ^ r - 1 : Polynomial ℂ).roots.toFinset := by
        intro c hc
        have hpne : (Polynomial.X ^ r - 1 : Polynomial ℂ) ≠ 0 := by
          intro h0
          have h1 := congrArg (Polynomial.eval 0) h0
          simp [zero_pow hr.ne'] at h1
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpne]
        simp [Polynomial.IsRoot, show c ^ r = 1 from hc]
      exact (Finset.finite_toSet _).subset hsub
    exact hfin.to_subtype
  choose cFun hcFun using hK₁_scalar
  have hcFun_one : ∀ q : B ⧸ ZB, cFun 1 q.out = 1 := fun q =>
    hscalar_unique q.out (cFun 1 q.out) 1 (by have := (hcFun 1 q.out).2; simpa using this.symm)
  have hcFun_mul : ∀ (k₁ k₂ : K₁) (q : B ⧸ ZB),
      cFun (k₁ * k₂) q.out = cFun k₁ q.out * cFun k₂ q.out := fun k₁ k₂ q => by
    apply hscalar_unique q.out
    have h1 := (hcFun k₁ q.out).2
    have h2 := (hcFun k₂ q.out).2
    have h12 := (hcFun (k₁ * k₂) q.out).2
    have hconj : ρ ((k₁ * k₂).1 * q.out.1 * (k₁ * k₂).1⁻¹) =
        ρ k₁.1 * ρ (k₂.1 * q.out.1 * k₂.1⁻¹) * ρ k₁.1⁻¹ := by
      simp only [← map_mul, Subgroup.coe_mul, mul_inv_rev, mul_assoc]
    rw [← h12, hconj, h2, mul_smul_comm, smul_mul_assoc, ← map_mul, ← map_mul, h1,
      smul_smul, mul_comm]
  let K₂_in : Subgroup K₁ :=
    { carrier := {k | ∀ q : B ⧸ ZB, cFun k q.out = 1}
      one_mem' := hcFun_one
      mul_mem' := fun {a b} ha hb q => by rw [hcFun_mul, ha q, hb q, mul_one]
      inv_mem' := fun {a} ha q => by
        have h := hcFun_mul a⁻¹ a q
        rw [inv_mul_cancel, hcFun_one, ha q, mul_one] at h
        exact h.symm }
  have hfin_K₂_in : K₂_in.FiniteIndex := by
    let emb : (K₁ ⧸ K₂_in) → ((B ⧸ ZB) → rootType) :=
      Quotient.lift (fun k q => ⟨cFun k q.out, (hcFun k q.out).1⟩) (by
        intro k₁ k₂ hrel
        ext q
        have h1 : cFun (k₁⁻¹ * k₂) q.out = 1 := (QuotientGroup.leftRel_apply.mp hrel) q
        have h2 := hcFun_mul k₁ (k₁⁻¹ * k₂) q
        rw [mul_inv_cancel_left, h1, mul_one] at h2
        exact h2.symm)
    have hinj : Function.Injective emb := by
      intro x₁ x₂ hx
      obtain ⟨k₁, rfl⟩ := QuotientGroup.mk_surjective x₁
      obtain ⟨k₂, rfl⟩ := QuotientGroup.mk_surjective x₂
      apply QuotientGroup.eq.mpr
      intro q
      have h1 : cFun k₁ q.out = cFun k₂ q.out := congrArg Subtype.val (congrFun hx q)
      have h2 := hcFun_mul k₁ (k₁⁻¹ * k₂) q
      rw [mul_inv_cancel_left, h1] at h2
      have hne0 : cFun k₂ q.out ≠ 0 := by
        intro h0
        have hp := (hcFun k₂ q.out).1
        rw [h0, zero_pow hr.ne'] at hp
        exact zero_ne_one hp
      exact mul_left_cancel₀ hne0 (by simpa using h2.symm)
    have : Finite ((B ⧸ ZB) → rootType) := inferInstance
    have : Finite (K₁ ⧸ K₂_in) := Finite.of_injective emb hinj
    exact ⟨by rw [Subgroup.index_eq_card]; exact Nat.card_pos.ne'⟩
  let K₂ : Subgroup G := K₂_in.map K₁.subtype
  have hfin_K₂ : K₂.FiniteIndex := by
    haveI := hfin_K₁
    haveI := hfin_K₂_in
    exact finiteIndex_map_subtype K₁ K₂_in
  have hcent : ∀ b ∈ B, ∀ k ∈ K₂, ρ (k * b * k⁻¹) = ρ b := by
    intro b hb k hk
    obtain ⟨k₁, hk₁, rfl⟩ := hk
    let q : B ⧸ ZB := QuotientGroup.mk ⟨b, hb⟩
    have hq_eq : (q.out⁻¹ * ⟨b, hb⟩ : B) ∈ ZB := QuotientGroup.eq.mp (Quotient.out_eq q)
    have hz : q.out.1⁻¹ * b ∈ Z := hq_eq
    obtain ⟨cz, hcz⟩ := hZscalar _ hz
    have hkc : cFun k₁ q.out = 1 := hk₁ q
    have hqout : ρ (k₁.1 * q.out.1 * k₁.1⁻¹) = ρ q.out.1 := by
      have := (hcFun k₁ q.out).2
      rw [hkc, one_smul] at this
      exact this
    have hb_eq : b = q.out.1 * (q.out.1⁻¹ * b) := by group
    have hconj_b : k₁.1 * b * k₁.1⁻¹ =
        (k₁.1 * q.out.1 * k₁.1⁻¹) * (k₁.1 * (q.out.1⁻¹ * b) * k₁.1⁻¹) := by group
    change ρ (k₁.1 * b * k₁.1⁻¹) = ρ b
    rw [hconj_b, map_mul, hqout]
    -- `k₁ * z * k₁⁻¹` has the same `ρ`-image as `z` because `ρ z = cz • 1` commutes with `ρ k₁`!
    have hz_conj : ρ (k₁.1 * (q.out.1⁻¹ * b) * k₁.1⁻¹) = ρ (q.out.1⁻¹ * b) := by
      rw [map_mul, map_mul, hcz, mul_smul_comm, smul_mul_assoc, mul_one, ← map_mul,
        mul_inv_cancel, map_one]
    rw [hz_conj, ← map_mul, ← hb_eq]
  intro b hb
  exact central_scalar strong b K₂ hfin_K₂ (hcent b hb)

/-- Every element of an arbitrary solvable group acts as a scalar in any strongly irreducible
finite-dimensional complex representation. -/
theorem strong_scalar_solvable [Group.IsSolvable G] {ρ : Rep G V} (strong : Strong ρ) :
    ∀ g : G, Scalar ρ g := by
  obtain ⟨d, hd⟩ := Group.IsSolvable.solvable (G := G)
  have hstep : ∀ k : ℕ, (∀ g ∈ derivedSeries G (d - k), Scalar ρ g) := by
    intro k
    induction k with
    | zero =>
      intro g hg
      rw [Nat.sub_zero, hd, Subgroup.mem_bot] at hg
      exact ⟨1, by rw [hg, map_one, one_smul]⟩
    | succ k ih =>
      by_cases hk : k < d
      · have hsub : d - (k + 1) + 1 = d - k := by omega
        refine normal_scalar_of_commutator_scalar strong (derivedSeries G (d - (k + 1))) ?_
        intro x y
        have hmem : ⁅x.1, y.1⁆ ∈ derivedSeries G (d - k) := by
          rw [← hsub, derivedSeries_succ]
          exact Subgroup.commutator_mem_commutator x.2 y.2
        exact ih _ hmem
      · have heq : d - (k + 1) = d - k := by omega
        rw [heq]; exact ih
  intro g
  exact hstep d g (by simp)

/-- **Virtual common eigenvector for arbitrary solvable groups.** Every finite-dimensional
nontrivial complex representation of a solvable group has a finite-index subgroup admitting a
common eigenvector. -/
theorem virtual_eigen_solvable [Group.IsSolvable G] (ρ : Rep G V) :
    ∃ K : Subgroup G, K.FiniteIndex ∧ ∃ v : V, v ≠ 0 ∧ ∃ χ : K →* ℂ,
      ∀ k : K, ρ k.1 v = χ k • v := by
  obtain ⟨K, W, fk, nw, hw, m⟩ := minimal_subspace ρ (fun U => U.FiniteIndex) inferInstance
  haveI := Submodule.nontrivial_iff_ne_bot.mpr nw
  have str : Strong (restrict ρ hw) := by
    intro J fj U ne su
    have hfin_map : (J.map K.subtype).FiniteIndex := by
      haveI := fk; haveI := fj
      exact finiteIndex_map_subtype K J
    have eq : U.map W.subtype = W := by
      apply m _ _ hfin_map _ _ (Submodule.map_subtype_le _ _)
      · haveI := Submodule.nontrivial_iff_ne_bot.mpr ne
        obtain ⟨v, nv⟩ := exists_ne (0 : U)
        intro e
        have mem : v.1.1 ∈ U.map W.subtype := ⟨_, v.2, rfl⟩
        rw [e, Submodule.mem_bot] at mem
        exact nv (Subtype.ext (Subtype.ext mem))
      · rintro _ ⟨k, hk, rfl⟩ _ ⟨v, hv, rfl⟩
        exact ⟨_, su _ hk _ hv, rfl⟩
    apply Submodule.eq_top_iff'.mpr
    intro v
    have h : v.1 ∈ U.map W.subtype := by rw [eq]; exact v.2
    obtain ⟨w, hw', e⟩ := h
    exact (show w = v from Subtype.ext e) ▸ hw'
  obtain ⟨v, nv⟩ := exists_ne (0 : W)
  have line (k : K) : ∃ c : ℂ, ρ k.1 v.1 = c • v.1 := by
    obtain ⟨c, hc⟩ := strong_scalar_solvable str k
    exact ⟨c, congrArg Subtype.val (LinearMap.congr_fun hc v)⟩
  have ne : v.1 ≠ 0 := fun e => nv (Subtype.ext e)
  exact ⟨K, fk, v.1, ne, character_of_line (ρ.comp K.subtype) ne line⟩

end SolvableScalar

/-! ### Malcev triangularization flag for arbitrary solvable groups -/

section MalcevFlag

/-- **Malcev's triangularization theorem.** Every finite-dimensional complex representation of an
arbitrary solvable group `G` admits a normal finite-index subgroup `H ◁ G` stabilizing a complete
flag `F 0 = ⊥ ≤ F 1 ≤ … ≤ F (finrank ℂ V) = ⊤` on which `commutator H` acts unitriangularly
(`ρ g v - v ∈ F i` for all `g ∈ commutator H` and `v ∈ F (i + 1)`). -/
theorem malcev_flag {G V : Type*} [Group G] [Group.IsSolvable G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Rep G V) :
    ∃ (H : Subgroup G) (F : ℕ → Submodule ℂ V),
      H.Normal ∧ H.FiniteIndex ∧
      F 0 = ⊥ ∧ F (Module.finrank ℂ V) = ⊤ ∧
      (∀ i, Stable ρ H (F i)) ∧
      (∀ i, ∀ g : H, g ∈ commutator H → ∀ v ∈ F (i + 1), ρ g.1 v - v ∈ F i) := by
  induction hn : Module.finrank ℂ V generalizing G V with
  | zero =>
    haveI : Subsingleton V := (Module.finrank_zero_iff.mp hn)
    refine ⟨⊤, fun _ => ⊥, inferInstance, inferInstance, rfl, Subsingleton.elim _ _,
      fun _ _ _ _ _ => by rw [Submodule.mem_bot]; exact Subsingleton.elim _ _,
      fun _ _ _ _ _ => by rw [Submodule.mem_bot]; exact Subsingleton.elim _ _⟩
  | succ n ih =>
    haveI : Nontrivial V := Module.nontrivial_of_finrank_pos (by rw [hn]; exact Nat.succ_pos n)
    obtain ⟨K₁, hK₁_fin, v, hv0, χ, hχ⟩ := virtual_eigen_solvable ρ
    let L : Submodule ℂ V := Submodule.span ℂ {v}
    have hL_stable : Stable ρ K₁ L := by
      intro k hk w hw
      rw [Submodule.mem_span_singleton] at hw ⊢
      obtain ⟨c, rfl⟩ := hw
      exact ⟨c * χ ⟨k, hk⟩, by rw [map_smul, hχ ⟨k, hk⟩, smul_smul, mul_comm]⟩
    -- Induced representation of `K₁` on `V ⧸ L`
    let ρQ : Rep K₁ (V ⧸ L) :=
      { toFun := fun k => L.mapQ L (ρ k.1) (fun w hw => hL_stable k.1 k.2 w hw)
        map_one' := LinearMap.ext fun q => by
          obtain ⟨w, rfl⟩ := L.mkQ_surjective q
          change L.mkQ (ρ 1 w) = L.mkQ w; rw [rep_one]
        map_mul' := fun k₁ k₂ => LinearMap.ext fun q => by
          obtain ⟨w, rfl⟩ := L.mkQ_surjective q
          change L.mkQ (ρ (k₁ * k₂).1 w) = L.mkQ (ρ k₁.1 (ρ k₂.1 w)); rw [Subgroup.coe_mul, rep_mul] }
    have hdimQ : Module.finrank ℂ (V ⧸ L) = n := by
      have h1 := Submodule.finrank_quotient_add_finrank L
      have hL1 : Module.finrank ℂ L = 1 := finrank_span_singleton hv0
      omega
    obtain ⟨K₂, F', _, hK₂_fin, hF'0, hF'n, hF'st, hF'uni⟩ := ih ρQ hdimQ
    have hfin_map : (K₂.map K₁.subtype).FiniteIndex := by
      have := hK₁_fin; have := hK₂_fin
      exact finiteIndex_map_subtype K₁ K₂
    let H : Subgroup G := (K₂.map K₁.subtype).normalCore
    have hH_le_map : H ≤ K₂.map K₁.subtype := Subgroup.normalCore_le _
    have hH_le_K₁ : H ≤ K₁ := hH_le_map.trans (Subgroup.map_subtype_le K₂)
    have hH_to_K₂ : ∀ (h : G) (hh : h ∈ H), (⟨h, hH_le_K₁ hh⟩ : K₁) ∈ K₂ := by
      intro h hh
      obtain ⟨k, hk, heq⟩ := hH_le_map hh
      exact (show k = ⟨h, hH_le_K₁ hh⟩ from Subtype.ext heq) ▸ hk
    let F : ℕ → Submodule ℂ V := fun i =>
      match i with
      | 0 => ⊥
      | i + 1 => (F' i).comap L.mkQ
    refine ⟨H, F, inferInstance, inferInstance, rfl, ?_, ?_, ?_⟩
    · simp only [F, hF'n, Submodule.comap_top]
    · intro i
      cases i with
      | zero => intro _ _ _ hw; simp only [F, Submodule.mem_bot] at hw ⊢; rw [hw, map_zero]
      | succ i =>
        intro h hh w hw
        exact hF'st i ⟨h, hH_le_K₁ hh⟩ (hH_to_K₂ h hh) (L.mkQ w) hw
    · intro i g hg w hw
      let jK₂ : H →* K₂ :=
        { toFun := fun h => ⟨⟨h.1, hH_le_K₁ h.2⟩, hH_to_K₂ h.1 h.2⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      have hg_commK₂ : jK₂ g ∈ commutator K₂ := by
        have hmap : (commutator H).map jK₂ ≤ commutator K₂ := by
          rw [commutator_eq_closure, MonoidHom.map_closure]
          refine (Subgroup.closure_le _).mpr ?_
          rintro _ ⟨_, ⟨a, b, rfl⟩, rfl⟩
          rw [map_commutatorElement]
          exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
        exact hmap ⟨g, hg, rfl⟩
      cases i with
      | zero =>
        simp only [F, hF'0, Submodule.comap_bot, Submodule.ker_mkQ] at hw
        rw [Submodule.mem_span_singleton] at hw
        obtain ⟨c, rfl⟩ := hw
        have hχ1 : χ ⟨g.1, hH_le_K₁ g.2⟩ = 1 := by
          let jK₁ : H →* K₁ := Subgroup.inclusion hH_le_K₁
          let φ : H →* ℂ := χ.comp jK₁
          change φ g = 1
          rw [commutator_eq_closure] at hg
          refine Subgroup.closure_induction
            (p := fun z _ => φ z = 1) ?_ (map_one φ)
            (fun a b _ _ ha hb => by rw [map_mul, ha, hb, mul_one])
            (fun a _ ha => by
              have hmul : φ a⁻¹ * φ a = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
              rw [ha, mul_one] at hmul; exact hmul) hg
          rintro _ ⟨a, b, rfl⟩
          have h1 : φ a * φ b * φ a⁻¹ * φ b⁻¹ = (φ a * φ a⁻¹) * (φ b * φ b⁻¹) := by ring
          have h2 : φ a * φ a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
          have h3 : φ b * φ b⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
          change φ (a * b * a⁻¹ * b⁻¹) = 1
          rw [map_mul, map_mul, map_mul, h1, h2, h3, one_mul]
        simp only [F, Submodule.mem_bot, map_smul, hχ ⟨g.1, hH_le_K₁ g.2⟩, hχ1, one_smul, sub_self]
      | succ i =>
        exact hF'uni i (jK₂ g) hg_commK₂ (L.mkQ w) hw

end MalcevFlag

/-! ### Virtual real invariant plane for arbitrary solvable groups -/

section RealPlane

noncomputable section

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℝ V]

private local instance : SMul ℂ (ℂ →ₗ[ℝ] V) :=
  ⟨fun c f => f.comp (LinearMap.mul ℝ ℂ c)⟩

private lemma plane_smul_apply (c : ℂ) (f : ℂ →ₗ[ℝ] V) (z : ℂ) : (c • f) z = f (c * z) := rfl

private local instance : Module ℂ (ℂ →ₗ[ℝ] V) := Module.ofMinimalAxioms
  (fun _ _ _ => rfl)
  (fun c d f => by ext z; simp only [plane_smul_apply, LinearMap.add_apply, add_mul, map_add])
  (fun c d f => by ext z; simp only [plane_smul_apply, mul_comm c d, mul_assoc])
  (fun f => by ext z; simp only [plane_smul_apply, one_mul])

private local instance : IsScalarTower ℝ ℂ (ℂ →ₗ[ℝ] V) where
  smul_assoc r c f := by
    ext z
    rw [plane_smul_apply, LinearMap.smul_apply, plane_smul_apply, smul_mul_assoc, map_smul]

private def planeRep (a : G →* Module.End ℝ V) : Rep G (ℂ →ₗ[ℝ] V) where
  toFun g :=
    { toFun := fun f => (a g).comp f
      map_add' := fun f h => by ext z; exact map_add (a g) (f z) (h z)
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext f z; change a 1 (f z) = f z; rw [map_one]; rfl
  map_mul' g h := by
    ext f z; change a (g * h) (f z) = a g (a h (f z)); rw [map_mul]; rfl

/-- **Virtual real invariant plane for arbitrary solvable groups.** Every finite-dimensional
nontrivial real representation of a solvable group has a finite-index subgroup admitting a nonzero
`ℝ`-linear map `f : ℂ →ₗ[ℝ] V` intertwining multiplication by a complex character `χ`. -/
theorem exists_plane_solvable [Group.IsSolvable G] [FiniteDimensional ℝ V] [Nontrivial V]
    (a : G →* Module.End ℝ V) :
    ∃ K : Subgroup G, K.FiniteIndex ∧ ∃ f : ℂ →ₗ[ℝ] V, f ≠ 0 ∧ ∃ χ : K →* ℂ,
      ∀ k : K, ∀ z : ℂ, a k.1 (f z) = f (χ k * z) := by
  haveI : FiniteDimensional ℂ (ℂ →ₗ[ℝ] V) :=
    Module.Finite.of_restrictScalars_finite ℝ ℂ (ℂ →ₗ[ℝ] V)
  obtain ⟨K, fk, f, nf, χ, e⟩ := virtual_eigen_solvable (planeRep a)
  exact ⟨K, fk, f, nf, χ, fun k z => LinearMap.congr_fun (e k) z⟩

end

end RealPlane

end AmenUP.SolvableLinear
