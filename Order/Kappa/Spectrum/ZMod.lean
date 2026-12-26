module

public import Order.Kappa.Spectrum.Statement
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Sharp `Θ(log p)` Collision Spectrum on `ℤ/pℤ`

This module proves the four prime-cyclic collision spectrum theorems from `Order.Kappa.Spectrum.Statement`:
`prime_le_two_pow_of_unitSupport_zmod`, `clog_two_add_two_le_mUnit_zmod`,
`m1_zmod_two_le_log`, and `m2_zmod_two_le_log`.
-/

@[expose] public section

namespace Spectrum.Proof

open Collision Finset Matrix
open scoped Pointwise

/-! ### Rational Gram-Schmidt, orthogonal complement, and Hadamard's inequality -/

section RationalGramSchmidt

private lemma dotProduct_self_nonneg {ι : Type*} [Fintype ι] (v : ι → ℚ) :
    0 ≤ dotProduct v v :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

private lemma dotProduct_self_eq_zero {ι : Type*} [Fintype ι] {v : ι → ℚ}
    (h : dotProduct v v = 0) : v = 0 := by
  have hzero : ∀ i ∈ (univ : Finset ι), v i * v i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (v i)).mp h
  ext i
  exact mul_self_eq_zero.mp (hzero i (mem_univ i))

/-- Gram-Schmidt orthogonalization over `ℚ` for an arbitrary finite list of vectors
`f : Fin m → (ι → ℚ)`. -/
private def gsVec {ι : Type*} [Fintype ι] {m : ℕ} (f : Fin m → (ι → ℚ)) : ℕ → (ι → ℚ)
  | k =>
    if hk : k < m then
      f ⟨k, hk⟩ - ∑ j : Fin k,
        (dotProduct (f ⟨k, hk⟩) (gsVec f j.1) / dotProduct (gsVec f j.1) (gsVec f j.1)) •
          gsVec f j.1
    else 0

private lemma gsVec_eq {ι : Type*} [Fintype ι] {m : ℕ} (f : Fin m → (ι → ℚ))
    {k : ℕ} (hk : k < m) :
    gsVec f k = f ⟨k, hk⟩ - ∑ j : Fin k,
      (dotProduct (f ⟨k, hk⟩) (gsVec f j.1) / dotProduct (gsVec f j.1) (gsVec f j.1)) •
        gsVec f j.1 := by
  rw [gsVec]
  simp [hk]

private lemma gsVec_orthogonal {ι : Type*} [Fintype ι] {m : ℕ} (f : Fin m → (ι → ℚ)) :
    ∀ {i j : ℕ}, j < i → i < m → dotProduct (gsVec f i) (gsVec f j) = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro j hji hi
    rw [gsVec_eq f hi, sub_dotProduct, sum_dotProduct]
    have hsum : ∑ l : Fin i,
        dotProduct
          ((dotProduct (f ⟨i, hi⟩) (gsVec f l.1) / dotProduct (gsVec f l.1) (gsVec f l.1)) •
            gsVec f l.1)
          (gsVec f j) =
        dotProduct (f ⟨i, hi⟩) (gsVec f j) := by
      rw [Finset.sum_eq_single ⟨j, hji⟩]
      · rw [smul_dotProduct, smul_eq_mul]
        by_cases h0 : dotProduct (gsVec f j) (gsVec f j) = 0
        · have hj0 : gsVec f j = 0 := dotProduct_self_eq_zero h0
          simp [hj0]
        · exact div_mul_cancel₀ _ h0
      · intro l _ hlne
        rw [smul_dotProduct, smul_eq_mul]
        have hlj : l.1 ≠ j := fun h ↦ hlne (Fin.ext h)
        have horth : dotProduct (gsVec f l.1) (gsVec f j) = 0 := by
          rcases lt_or_gt_of_ne hlj with hlt | hgt
          · rw [dotProduct_comm]
            exact ih j hji hlt (lt_trans hji hi)
          · exact ih l.1 l.2 hgt (lt_trans l.2 hi)
        rw [horth, mul_zero]
      · intro hnot
        exact (hnot (mem_univ _)).elim
    rw [hsum, sub_self]

private lemma gsVec_mem_span {ι : Type*} [Fintype ι] {m : ℕ} (f : Fin m → (ι → ℚ)) :
    ∀ {k : ℕ}, k < m → gsVec f k ∈ Submodule.span ℚ (Set.range f) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    rw [gsVec_eq f hk]
    refine Submodule.sub_mem _ (Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩) ?_
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
    exact ih j.1 j.2 (lt_trans j.2 hk)

private lemma mem_span_gsVec {ι : Type*} [Fintype ι] {m : ℕ} (f : Fin m → (ι → ℚ))
    (i : Fin m) : f i ∈ Submodule.span ℚ (Set.range fun j : Fin m ↦ gsVec f j.1) := by
  have heq : f i = gsVec f i.1 + ∑ j : Fin i.1,
      (dotProduct (f i) (gsVec f j.1) / dotProduct (gsVec f j.1) (gsVec f j.1)) •
        gsVec f j.1 := by
    rw [gsVec_eq f i.2, sub_add_cancel]
  rw [heq]
  refine Submodule.add_mem _ (Submodule.subset_span ⟨i, rfl⟩) ?_
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨⟨j.1, lt_trans j.2 i.2⟩, rfl⟩

/-- Orthogonal complement characterization over `ℚ`: a vector annihilating every vector orthogonal
to a finite family `f` lies in `span ℚ (range f)`. -/
private lemma mem_span_of_forall_dotProduct_eq_zero {ι : Type*} [Fintype ι] {m : ℕ}
    (f : Fin m → (ι → ℚ)) (δ : ι → ℚ)
    (h : ∀ x : ι → ℚ, (∀ i : Fin m, dotProduct (f i) x = 0) → dotProduct δ x = 0) :
    δ ∈ Submodule.span ℚ (Set.range f) := by
  let w : ι → ℚ := ∑ j : Fin m,
    (dotProduct δ (gsVec f j.1) / dotProduct (gsVec f j.1) (gsVec f j.1)) • gsVec f j.1
  let x : ι → ℚ := δ - w
  have hw : w ∈ Submodule.span ℚ (Set.range f) :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (gsVec_mem_span f j.2)
  have hx_gs : ∀ j : Fin m, dotProduct (gsVec f j.1) x = 0 := by
    intro j
    rw [dotProduct_comm, sub_dotProduct, sum_dotProduct]
    have hsum : ∑ l : Fin m,
        dotProduct
          ((dotProduct δ (gsVec f l.1) / dotProduct (gsVec f l.1) (gsVec f l.1)) • gsVec f l.1)
          (gsVec f j.1) =
        dotProduct δ (gsVec f j.1) := by
      rw [Finset.sum_eq_single j]
      · rw [smul_dotProduct, smul_eq_mul]
        by_cases h0 : dotProduct (gsVec f j.1) (gsVec f j.1) = 0
        · have hj0 : gsVec f j.1 = 0 := dotProduct_self_eq_zero h0
          simp [hj0]
        · exact div_mul_cancel₀ _ h0
      · intro l _ hlj
        rw [smul_dotProduct, smul_eq_mul]
        have hne : l.1 ≠ j.1 := fun heq ↦ hlj (Fin.ext heq)
        have horth : dotProduct (gsVec f l.1) (gsVec f j.1) = 0 := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · rw [dotProduct_comm]
            exact gsVec_orthogonal f hlt j.2
          · exact gsVec_orthogonal f hgt l.2
        rw [horth, mul_zero]
      · intro hnot
        exact (hnot (mem_univ _)).elim
    rw [hsum, sub_self]
  have hx_f : ∀ i : Fin m, dotProduct (f i) x = 0 := by
    intro i
    have hmem := mem_span_gsVec f i
    refine Submodule.span_induction (p := fun v _ ↦ dotProduct v x = 0) ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨j, rfl⟩
      exact hx_gs j
    · simp
    · intro u v _ _ hu hv
      rw [add_dotProduct, hu, hv, add_zero]
    · intro c u _ hu
      rw [smul_dotProduct, hu, smul_zero]
  have hwx : dotProduct w x = 0 := by
    rw [sum_dotProduct]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [smul_dotProduct, hx_gs j, smul_zero]
  have hxx : dotProduct x x = 0 := by
    change dotProduct (δ - w) x = 0
    rw [sub_dotProduct, h x hx_f, hwx, sub_self]
  have hx0 : x = 0 := dotProduct_self_eq_zero hxx
  have hδw : δ = w := sub_eq_zero.mp hx0
  rwa [hδw]

/-- **Hadamard's inequality over `ℚ`**: for every `n × n` rational matrix `B`,
`(det B)^2 ≤ ∏ i, (B i ⬝ᵥ B i)`. -/
private theorem sq_det_le_prod_row_dot {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) :
    B.det ^ 2 ≤ ∏ i : Fin n, dotProduct (B i) (B i) := by
  let Q : Matrix (Fin n) (Fin n) ℚ := fun i ↦ gsVec B i.1
  let L : Matrix (Fin n) (Fin n) ℚ := fun i j ↦
    if i = j then 1
    else if j < i then
      dotProduct (B i) (gsVec B j.1) / dotProduct (gsVec B j.1) (gsVec B j.1)
    else 0
  have hLQ : L * Q = B := by
    ext i k
    rw [Matrix.mul_apply]
    have hdecomp : B i = Q i + ∑ j : Fin i.1,
        (dotProduct (B i) (gsVec B j.1) / dotProduct (gsVec B j.1) (gsVec B j.1)) •
          gsVec B j.1 := by
      change B i = gsVec B i.1 + _
      rw [gsVec_eq B i.2, sub_add_cancel]
    have hBi : B i k = Q i k + ∑ j : Fin i.1,
        (dotProduct (B i) (gsVec B j.1) / dotProduct (gsVec B j.1) (gsVec B j.1)) *
          gsVec B j.1 k := by
      have := congrFun hdecomp k
      simpa [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    rw [hBi]
    have hsplit : ∑ j : Fin n, L i j * Q j k =
        L i i * Q i k + ∑ j ∈ univ.erase i, L i j * Q j k :=
      (Finset.add_sum_erase univ (fun j ↦ L i j * Q j k) (mem_univ i)).symm
    rw [hsplit]
    have hdiag : L i i * Q i k = Q i k := by simp [L]
    rw [hdiag]
    congr 1
    have hfilt : ∑ j ∈ univ.erase i, L i j * Q j k =
        ∑ j ∈ univ.filter (fun j : Fin n ↦ j < i), L i j * Q j k := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro j hj
        exact mem_erase.mpr ⟨ne_of_lt (mem_filter.mp hj).2, mem_univ j⟩
      · intro j hj hnot
        have hjne : j ≠ i := (mem_erase.mp hj).1
        have hnotlt : ¬ j < i := fun hlt ↦ hnot (mem_filter.mpr ⟨mem_univ j, hlt⟩)
        simp [L, hjne.symm, hnotlt]
    rw [hfilt]
    symm
    refine Finset.sum_bij (fun (j : Fin i.1) _ ↦ (⟨j.1, lt_trans j.2 i.2⟩ : Fin n)) ?_ ?_ ?_ ?_
    · intro j _
      exact mem_filter.mpr ⟨mem_univ _, j.2⟩
    · intro j₁ _ j₂ _ heq
      exact Fin.ext (congrArg (Fin.val (n := n)) heq)
    · intro j hj
      have hjlt : j.1 < i.1 := (mem_filter.mp hj).2
      exact ⟨⟨j.1, hjlt⟩, mem_univ _, Fin.ext rfl⟩
    · intro j _
      have hjlt : (⟨j.1, lt_trans j.2 i.2⟩ : Fin n) < i := j.2
      have hne : i ≠ ⟨j.1, lt_trans j.2 i.2⟩ := ne_of_gt hjlt
      simp only [L, Q, hne, hjlt, ↓reduceIte]
  have hLdet : L.det = 1 := by
    rw [← Matrix.det_transpose]
    have htri : Matrix.BlockTriangular Lᵀ id := by
      rintro i j hij
      change L j i = 0
      have hne : j ≠ i := ne_of_lt hij
      have hnotlt : ¬ i < j := not_lt_of_gt hij
      simp [L, hne, hnotlt]
    rw [Matrix.det_of_isUpperTriangular htri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    change L i i = 1
    simp [L]
  have hBdet : B.det = Q.det := by
    rw [← hLQ, Matrix.det_mul, hLdet, one_mul]
  have hQQt : Q * Qᵀ = Matrix.diagonal fun i ↦ dotProduct (Q i) (Q i) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    change dotProduct (Q i) (Q j) = _
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte]
      have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [dotProduct_comm]
        exact gsVec_orthogonal B hlt j.2
      · exact gsVec_orthogonal B hgt i.2
  have hsq : B.det ^ 2 = ∏ i : Fin n, dotProduct (Q i) (Q i) := by
    calc
      B.det ^ 2 = Q.det * Q.det := by rw [hBdet, sq]
      _ = Q.det * Qᵀ.det := by rw [Matrix.det_transpose]
      _ = (Q * Qᵀ).det := (Matrix.det_mul Q Qᵀ).symm
      _ = ∏ i : Fin n, dotProduct (Q i) (Q i) := by rw [hQQt, Matrix.det_diagonal]
  rw [hsq]
  gcongr with i _
  · intro i _
    exact dotProduct_self_nonneg (Q i)
  · let v : Fin n → ℚ := ∑ j : Fin i.1,
      (dotProduct (B i) (gsVec B j.1) / dotProduct (gsVec B j.1) (gsVec B j.1)) • gsVec B j.1
    have hBi : B i = Q i + v := by
      change B i = gsVec B i.1 + v
      rw [gsVec_eq B i.2, sub_add_cancel]
    have hQv : dotProduct (Q i) v = 0 := by
      rw [dotProduct_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [dotProduct_smul, gsVec_orthogonal B j.2 i.2, smul_zero]
    rw [hBi, add_dotProduct, dotProduct_add, dotProduct_add, hQv, dotProduct_comm v (Q i), hQv]
    linarith [dotProduct_self_nonneg v]

end RationalGramSchmidt

/-! ### Finite union avoidance over `ℚ` -/

section SubspaceAvoidance

/-- A `ℚ`-vector space cannot be covered by finitely many proper subspaces. -/
private lemma exists_notMem_finset_submodules {V : Type*} [AddCommGroup V] [Module ℚ V]
    (S : Finset (Submodule ℚ V)) (hS : ∀ W ∈ S, W ≠ ⊤) :
    ∃ x : V, ∀ W ∈ S, x ∉ W := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | @insert W S' hWnot ih =>
    have hS' : ∀ U ∈ S', U ≠ ⊤ := fun U hU ↦ hS U (mem_insert_of_mem hU)
    obtain ⟨x, hx⟩ := ih hS'
    by_cases hxW : x ∈ W
    · have hWtop : W ≠ ⊤ := hS W (mem_insert_self W S')
      obtain ⟨y, hyW⟩ : ∃ y : V, y ∉ W := by
        by_contra hall
        push Not at hall
        exact hWtop (Submodule.eq_top_iff'.mpr hall)
      -- Each `U ∈ S'` contains `x + (k : ℚ) • y` for at most one `k : ℕ`.
      let bad (k : ℕ) : Prop := ∃ U ∈ S', x + (k : ℚ) • y ∈ U
      have huniq : ∀ U ∈ S', ∀ k₁ k₂ : ℕ,
          x + (k₁ : ℚ) • y ∈ U → x + (k₂ : ℚ) • y ∈ U → k₁ = k₂ := by
        intro U hU k₁ k₂ h1 h2
        by_contra hne
        have hdiff : ((k₁ : ℚ) - (k₂ : ℚ)) • y ∈ U := by
          have := U.sub_mem h1 h2
          rwa [add_sub_add_left_eq_sub, ← sub_smul] at this
        have hqne : ((k₁ : ℚ) - (k₂ : ℚ)) ≠ 0 := by
          intro h0
          exact hne (Nat.cast_injective (sub_eq_zero.mp h0))
        have hyU : y ∈ U := by
          have := U.smul_mem ((k₁ : ℚ) - (k₂ : ℚ))⁻¹ hdiff
          rwa [inv_smul_smul₀ hqne] at this
        have hxU : x ∈ U := by
          have := U.sub_mem h1 (U.smul_mem (k₁ : ℚ) hyU)
          rwa [add_sub_cancel_right] at this
        exact hx U hU hxU
      let T : Finset ℕ := Finset.Icc 1 (S'.card + 1)
      have hTcard : T.card = S'.card + 1 := by simp [T]
      have hgood : ∃ k ∈ T, ¬ bad k := by
        by_contra hall
        push Not at hall
        -- Map each `k ∈ T` to a subspace `U ∈ S'` containing `x + k • y`; this map is injective.
        choose f hfS hfx using fun k (hk : k ∈ T) ↦ hall k hk
        have hle : T.card ≤ S'.card := by
          refine Finset.card_le_card_of_injOn (fun k ↦ if hk : k ∈ T then f k hk else ⊥)
            (fun k hk ↦ ?_) ?_
          · have hk' : k ∈ T := Finset.mem_coe.mp hk
            rw [Finset.mem_coe]
            dsimp only
            simp only [hk', ↓reduceDIte]
            exact hfS k hk'
          · intro k₁ hk₁ k₂ hk₂ heq
            have hk₁' : k₁ ∈ T := Finset.mem_coe.mp hk₁
            have hk₂' : k₂ ∈ T := Finset.mem_coe.mp hk₂
            dsimp only at heq
            simp only [hk₁', hk₂', ↓reduceDIte] at heq
            exact huniq (f k₁ hk₁') (hfS k₁ hk₁') k₁ k₂ (hfx k₁ hk₁') (heq ▸ hfx k₂ hk₂')
        omega
      obtain ⟨k, hkT, hknot⟩ := hgood
      have hkpos : 1 ≤ k := (Finset.mem_Icc.mp hkT).1
      refine ⟨x + (k : ℚ) • y, fun U hU ↦ ?_⟩
      rcases mem_insert.mp hU with hUW | hUS'
      · subst hUW
        intro hmem
        have hky : (k : ℚ) • y ∈ U := by
          have := U.sub_mem hmem hxW
          rwa [add_sub_cancel_left] at this
        have hqne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hyW' : y ∈ U := by
          have := U.smul_mem (k : ℚ)⁻¹ hky
          rwa [inv_smul_smul₀ hqne] at this
        exact hyW hyW'
      · intro hmem
        exact hknot ⟨U, hUS', hmem⟩
    · refine ⟨x, fun U hU ↦ ?_⟩
      rcases mem_insert.mp hU with rfl | hUS'
      · exact hxW
      · exact hx U hUS'

end SubspaceAvoidance

/-! ### Hadamard determinant bound on `ℤ/pℤ` -/

section HadamardZMod

/-- Extract a linearly independent subset of rows spanning `δ` and a square nonsingular submatrix
whose determinant gives an integer linear combination for `det • δ`. -/
private lemma exists_square_submatrix_cramer {ι : Type*} [Fintype ι]
    {m : ℕ} (rows : Fin m → (ι → ℤ)) (δ : ι → ℤ)
    (hspan : (fun i ↦ (δ i : ℚ)) ∈
      Submodule.span ℚ (Set.range fun r : Fin m ↦ fun i ↦ (rows r i : ℚ))) :
    ∃ (ρ : ℕ) (ridx : Fin ρ → Fin m) (cidx : Fin ρ → ι) (u : Fin ρ → ℤ),
      ρ ≤ Fintype.card ι ∧
      Function.Injective cidx ∧
      let B : Matrix (Fin ρ) (Fin ρ) ℤ := fun a b ↦ rows (ridx a) (cidx b)
      B.det ≠ 0 ∧
      ∀ i : ι, B.det * δ i = ∑ a : Fin ρ, u a * rows (ridx a) i := by
  classical
  let qrow : Fin m → (ι → ℚ) := fun r i ↦ (rows r i : ℚ)
  let qδ : ι → ℚ := fun i ↦ (δ i : ℚ)
  -- Pick a minimal finset `S ⊆ Fin m` whose rows span `qδ`.
  have hex : ∃ n : ℕ, ∃ S : Finset (Fin m), S.card = n ∧
      qδ ∈ Submodule.span ℚ (qrow '' (S : Set (Fin m))) := by
    refine ⟨(univ : Finset (Fin m)).card, univ, rfl, ?_⟩
    simpa [Set.image_univ] using hspan
  let ρ := Nat.find hex
  obtain ⟨S, hScard, hSspan⟩ := Nat.find_spec hex
  have hSmin : ∀ S' : Finset (Fin m),
      qδ ∈ Submodule.span ℚ (qrow '' (S' : Set (Fin m))) → ρ ≤ S'.card :=
    fun S' h' ↦ Nat.find_min' hex ⟨S', rfl, h'⟩
  -- Enumerate `S` via `e : Fin ρ ≃ S`.
  have hScard' : Fintype.card S = ρ := by rw [Fintype.card_coe, hScard]
  let e : Fin ρ ≃ S := (Fintype.equivFinOfCardEq hScard').symm
  let ridx : Fin ρ → Fin m := fun a ↦ (e a).1
  have hridx_inj : Function.Injective ridx :=
    Subtype.val_injective.comp e.injective
  let M : Matrix (Fin ρ) ι ℚ := fun a i ↦ qrow (ridx a) i
  have hrangeM : Set.range M = qrow '' (S : Set (Fin m)) := by
    ext v
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨ridx a, (e a).2, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨e.symm ⟨r, hr⟩, by simp [M, ridx]⟩
  -- Minimality of `S` forces the rows of `M` to be linearly independent.
  have hM_li : LinearIndependent ℚ M := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    push Not at hne
    obtain ⟨a₀, ha₀⟩ := hne
    have hdep : M a₀ = - ∑ a ∈ univ.erase a₀, (c a / c a₀) • M a := by
      have h1 : c a₀ • M a₀ + ∑ a ∈ univ.erase a₀, c a • M a = 0 := by
        rwa [Finset.add_sum_erase univ (fun a ↦ c a • M a) (mem_univ a₀)]
      have h2 : c a₀ • M a₀ = - ∑ a ∈ univ.erase a₀, c a • M a := eq_neg_of_add_eq_zero_left h1
      have h3 := congrArg ((c a₀)⁻¹ • ·) h2
      rw [inv_smul_smul₀ ha₀, smul_neg, Finset.smul_sum] at h3
      rw [h3]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [smul_smul, div_eq_inv_mul]
    let S' : Finset (Fin m) := S.erase (ridx a₀)
    have hsub : Submodule.span ℚ (Set.range M) ≤
        Submodule.span ℚ (qrow '' (S' : Set (Fin m))) := by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      by_cases ha : a = a₀
      · subst ha
        rw [hdep]
        refine Submodule.neg_mem _ (Submodule.sum_mem _ fun b hb ↦ Submodule.smul_mem _ _ ?_)
        have hbne : b ≠ a := (mem_erase.mp hb).1
        refine Submodule.subset_span ⟨ridx b, ?_, rfl⟩
        exact mem_erase.mpr ⟨fun h ↦ hbne (hridx_inj h), (e b).2⟩
      · refine Submodule.subset_span ⟨ridx a, ?_, rfl⟩
        exact mem_erase.mpr ⟨fun h ↦ ha (hridx_inj h), (e a).2⟩
    have hδS' : qδ ∈ Submodule.span ℚ (qrow '' (S' : Set (Fin m))) :=
      hsub (hrangeM ▸ hSspan)
    have hcardS' : S'.card < ρ := by
      change S'.card < Nat.find hex
      rw [← hScard]
      exact Finset.card_erase_lt_of_mem (e a₀).2
    have hle := hSmin S' hδS'
    omega
  have hρ_le : ρ ≤ Fintype.card ι := by
    have h := LinearIndependent.fintype_card_le_finrank hM_li
    simpa [Module.finrank_pi_fintype] using h
  -- The columns of `M` span `Fin ρ → ℚ` (since `M` has linearly independent rows).
  let cols : ι → (Fin ρ → ℚ) := fun i a ↦ M a i
  have hcols_span : Submodule.span ℚ (Set.range cols) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro v
    -- Enumerate `ι` to apply `mem_span_of_forall_dotProduct_eq_zero`.
    let eι : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    have hv : v ∈ Submodule.span ℚ (Set.range (cols ∘ eι)) := by
      refine mem_span_of_forall_dotProduct_eq_zero (cols ∘ eι) v fun x hx ↦ ?_
      have hx0 : x = 0 := by
        have hlin : ∑ a : Fin ρ, x a • M a = 0 := by
          ext i
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          have hxi := hx (eι.symm i)
          simp only [Function.comp_apply, Equiv.apply_symm_apply, dotProduct, cols] at hxi
          simpa [mul_comm] using hxi
        have := Fintype.linearIndependent_iff.mp hM_li x hlin
        exact funext this
      rw [hx0, dotProduct_zero]
    have hrange_eq : Set.range (cols ∘ eι) = Set.range cols := by
      rw [Set.range_comp, eι.range_eq_univ, Set.image_univ]
    rwa [hrange_eq] at hv
  -- Extract a `ρ`-element linearly independent subset of columns forming a basis of `Fin ρ → ℚ`.
  obtain ⟨J, hJsub, hJspan, hJli⟩ := exists_linearIndependent ℚ (Set.range cols)
  rw [hcols_span] at hJspan
  have hJfin : J.Finite := (Set.finite_range cols).subset hJsub
  have : Fintype J := hJfin.fintype
  let bJ : Module.Basis J ℚ (Fin ρ → ℚ) :=
    Module.Basis.mk hJli (by simpa [Subtype.range_coe] using hJspan.ge)
  have hJcard : Fintype.card J = ρ := by
    have h := Module.finrank_eq_card_basis bJ
    simpa [Module.finrank_fin_fun] using h.symm
  let eJ : Fin ρ ≃ J := (Fintype.equivFinOfCardEq hJcard).symm
  -- Lift each basis column back to an index in `ι`.
  have hJmem : ∀ b : Fin ρ, ∃ i : ι, cols i = (eJ b).1 := fun b ↦ hJsub (eJ b).2
  choose cidx hcidx using hJmem
  have hcidx_inj : Function.Injective cidx := by
    intro b₁ b₂ heq
    have h1 : (eJ b₁ : Fin ρ → ℚ) = (eJ b₂ : Fin ρ → ℚ) := by
      rw [← hcidx b₁, ← hcidx b₂, heq]
    exact eJ.injective (Subtype.ext h1)
  -- Form the `ρ × ρ` integer submatrix `B` and check `B.det ≠ 0`.
  let B : Matrix (Fin ρ) (Fin ρ) ℤ := fun a b ↦ rows (ridx a) (cidx b)
  let Bq : Matrix (Fin ρ) (Fin ρ) ℚ := B.map (Int.cast : ℤ → ℚ)
  have hBq_col : ∀ b : Fin ρ, (fun a ↦ Bq a b) = (eJ b).1 := fun b ↦ by
    ext a
    exact congrFun (hcidx b) a
  have hBq_li : LinearIndependent ℚ (fun b : Fin ρ ↦ fun a ↦ Bq a b) := by
    have hli : LinearIndependent ℚ (fun b : Fin ρ ↦ (eJ b).1) := hJli.comp eJ eJ.injective
    have hfun : (fun b : Fin ρ ↦ fun a ↦ Bq a b) = fun b : Fin ρ ↦ (eJ b).1 := funext hBq_col
    rw [hfun]
    exact hli
  have hBq_det : Bq.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hlin : ∑ b : Fin ρ, v b • (fun a ↦ Bq a b) = 0 := by
      ext a
      have ha := congrFun hmul a
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at ha
      simpa [Finset.sum_apply, mul_comm] using ha
    have hv_zero : ∀ b, v b = 0 := Fintype.linearIndependent_iff.mp hBq_li v hlin
    exact hv0 (funext hv_zero)
  have hBdet_cast : (B.det : ℚ) = Bq.det := by
    simpa [Bq] using (Int.castRingHom ℚ).map_det B
  have hBdet : B.det ≠ 0 := by
    intro h0
    apply hBq_det
    rw [← hBdet_cast, h0, Int.cast_zero]
  -- Write `qδ = w ᵥ* M`, then clear denominators using `B.adjugate`.
  have hδM : qδ ∈ Submodule.span ℚ (Set.range M) := hrangeM.symm ▸ hSspan
  rw [Submodule.mem_span_range_iff_exists_fun] at hδM
  obtain ⟨w, hw⟩ := hδM
  have hw_eval : ∀ i : ι, ∑ a : Fin ρ, w a * M a i = qδ i := fun i ↦ by
    have := congrFun hw i
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  -- Define integer weights `u = (δ ∘ cidx) ᵥ* B.adjugate`.
  let u : Fin ρ → ℤ := fun a ↦ ∑ b : Fin ρ, δ (cidx b) * B.adjugate b a
  have hu_cast : ∀ a : Fin ρ, (u a : ℚ) = (B.det : ℚ) * w a := by
    intro a
    have h1 : (u a : ℚ) = ∑ b : Fin ρ, qδ (cidx b) * Bq.adjugate b a := by
      simp only [u, Int.cast_sum, Int.cast_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hadj : (B.adjugate b a : ℚ) = Bq.adjugate b a := by
        have h := RingHom.map_adjugate (Int.castRingHom ℚ) B
        exact congrFun (congrFun h b) a
      rw [hadj]
    rw [h1]
    have h2 : ∑ b : Fin ρ, qδ (cidx b) * Bq.adjugate b a =
        ∑ b : Fin ρ, (∑ t : Fin ρ, w t * Bq t b) * Bq.adjugate b a := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← hw_eval (cidx b)]
      rfl
    rw [h2]
    calc
      ∑ b : Fin ρ, (∑ t : Fin ρ, w t * Bq t b) * Bq.adjugate b a
          = ∑ t : Fin ρ, w t * (∑ b : Fin ρ, Bq t b * Bq.adjugate b a) := by
            simp_rw [Finset.sum_mul, mul_assoc]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ ↦ by rw [Finset.mul_sum]
      _ = ∑ t : Fin ρ, w t * (Bq * Bq.adjugate) t a := by rfl
      _ = ∑ t : Fin ρ, w t * (Bq.det • (1 : Matrix (Fin ρ) (Fin ρ) ℚ)) t a := by
            rw [Matrix.mul_adjugate]
      _ = w a * Bq.det := by
            rw [Finset.sum_eq_single a]
            · simp
            · intro t _ hta
              simp [hta]
            · intro hnot; exact (hnot (mem_univ a)).elim
      _ = (B.det : ℚ) * w a := by rw [hBdet_cast, mul_comm]
  refine ⟨ρ, ridx, cidx, u, hρ_le, hcidx_inj, hBdet, fun i ↦ ?_⟩
  apply Int.cast_injective (α := ℚ)
  push_cast
  calc
    (B.det : ℚ) * (δ i : ℚ) = (B.det : ℚ) * ∑ a : Fin ρ, w a * M a i := by
      rw [hw_eval i]
    _ = ∑ a : Fin ρ, ((B.det : ℚ) * w a) * M a i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ by ring
    _ = ∑ a : Fin ρ, (u a : ℚ) * (rows (ridx a) i : ℚ) := by
      refine Finset.sum_congr rfl fun a _ ↦ by rw [hu_cast a]

/-- **Hadamard determinant bound on `ℤ/pℤ`**: for every prime `p` and finite subsets
`A, B ⊆ Multiplicative (ZMod p)` with `|A| ≥ 2`, `|B| ≥ 2`, and at most one unique product in
`A * B`, we have `p ≤ 2 ^ (|A| + |B| - 2)`. -/
theorem prime_le_two_pow_of_unitSupport_zmod {p : ℕ} [Fact p.Prime]
    {A B : Finset (Multiplicative (ZMod p))}
    (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) (hu : Collision.uniqueProdCount A B ≤ 1) :
    p ≤ 2 ^ (A.card + B.card - 2) := by
  classical
  -- Translate `A` and `B` so that `1 ∈ A` and `1 ∈ B`, then pass to additive `ZMod p`.
  obtain ⟨a₀, ha₀⟩ := card_pos.mp (by omega : 0 < A.card)
  obtain ⟨b₀, hb₀⟩ := card_pos.mp (by omega : 0 < B.card)
  let A₀ : Finset (ZMod p) := A.image fun a ↦ Multiplicative.toAdd (a₀⁻¹ * a)
  let B₀ : Finset (ZMod p) := B.image fun b ↦ Multiplicative.toAdd (b * b₀⁻¹)
  have hA₀_card : A₀.card = A.card := by
    refine card_image_of_injective A fun x y hxy ↦ ?_
    exact mul_left_cancel (Multiplicative.toAdd.injective hxy)
  have hB₀_card : B₀.card = B.card := by
    refine card_image_of_injective B fun x y hxy ↦ ?_
    exact mul_right_cancel (Multiplicative.toAdd.injective hxy)
  have h0A₀ : (0 : ZMod p) ∈ A₀ :=
    mem_image.mpr ⟨a₀, ha₀, by simp⟩
  have h0B₀ : (0 : ZMod p) ∈ B₀ :=
    mem_image.mpr ⟨b₀, hb₀, by simp⟩
  -- Count uniquely represented sums in `A₀ + B₀`: at most `1`.
  have huniq_add : ((A₀ ×ˢ B₀).filter fun q ↦
      ∀ x ∈ A₀, ∀ y ∈ B₀, x + y = q.1 + q.2 → x = q.1 ∧ y = q.2).card ≤ 1 := by
    -- Inject unique sum pairs into unique products of `A * B`.
    let S := (A₀ ×ˢ B₀).filter fun q ↦
      ∀ x ∈ A₀, ∀ y ∈ B₀, x + y = q.1 + q.2 → x = q.1 ∧ y = q.2
    let T := (A * B).filter fun g ↦ repCount A B g = 1
    have hTle : T.card ≤ 1 := by
      have : T.card = uniqueProdCount A B := by
        unfold uniqueProdCount
        convert rfl
      omega
    suffices hle : S.card ≤ T.card from hle.trans hTle
    refine Finset.card_le_card_of_injOn
      (fun q ↦ a₀ * Multiplicative.ofAdd (q.1 + q.2) * b₀) ?_ ?_
    · rintro ⟨x, y⟩ hq
      rw [Finset.mem_coe, mem_filter, mem_product] at hq
      obtain ⟨a, haA, rfl⟩ := mem_image.mp hq.1.1
      obtain ⟨b, hbB, rfl⟩ := mem_image.mp hq.1.2
      have hprod : a₀ * Multiplicative.ofAdd (Multiplicative.toAdd (a₀⁻¹ * a) +
          Multiplicative.toAdd (b * b₀⁻¹)) * b₀ = a * b := by
        rw [ofAdd_add, ofAdd_toAdd, ofAdd_toAdd]
        group
      change a₀ * Multiplicative.ofAdd (Multiplicative.toAdd (a₀⁻¹ * a) +
          Multiplicative.toAdd (b * b₀⁻¹)) * b₀ ∈ (T : Set _)
      rw [hprod, Finset.mem_coe]
      refine mem_filter.mpr ⟨mul_mem_mul haA hbB, ?_⟩
      refine repCount_eq_one_of_uniqueMul haA hbB fun a' b' ha' hb' hmul ↦ ?_
      have hsum : Multiplicative.toAdd (a₀⁻¹ * a') + Multiplicative.toAdd (b' * b₀⁻¹) =
          Multiplicative.toAdd (a₀⁻¹ * a) + Multiplicative.toAdd (b * b₀⁻¹) := by
        rw [← toAdd_mul, ← toAdd_mul]
        congr 1
        calc
          a₀⁻¹ * a' * (b' * b₀⁻¹) = a₀⁻¹ * (a' * b') * b₀⁻¹ := by group
          _ = a₀⁻¹ * (a * b) * b₀⁻¹ := by rw [hmul]
          _ = a₀⁻¹ * a * (b * b₀⁻¹) := by group
      obtain ⟨h1, h2⟩ := hq.2 _ (mem_image_of_mem _ ha') _ (mem_image_of_mem _ hb') hsum
      exact ⟨mul_left_cancel (Multiplicative.toAdd.injective h1),
        mul_right_cancel (Multiplicative.toAdd.injective h2)⟩
    · rintro ⟨x₁, y₁⟩ hq₁ ⟨x₂, y₂⟩ hq₂ heq
      have hsum : x₁ + y₁ = x₂ + y₂ :=
        Multiplicative.ofAdd.injective (mul_left_cancel (mul_right_cancel heq))
      rw [Finset.mem_coe, mem_filter, mem_product] at hq₁ hq₂
      obtain ⟨hx, hy⟩ := hq₁.2 x₂ hq₂.1.1 y₂ hq₂.1.2 hsum.symm
      exact Prod.ext hx.symm hy.symm
  -- Enumerate `A₀ \ {0}` and `B₀ \ {0}` as `Fin mL` and `Fin mR`.
  let Apos := A₀.erase 0
  let Bpos := B₀.erase 0
  let mL := Apos.card
  let mR := Bpos.card
  have hmL : mL = A.card - 1 := by
    rw [← hA₀_card]
    exact Finset.card_erase_of_mem h0A₀
  have hmR : mR = B.card - 1 := by
    rw [← hB₀_card]
    exact Finset.card_erase_of_mem h0B₀
  have hmL_pos : 0 < mL := by omega
  have hmR_pos : 0 < mR := by omega
  let eL : Fin mL ≃ Apos := (Fintype.equivFinOfCardEq (Fintype.card_coe Apos)).symm
  let eR : Fin mR ≃ Bpos := (Fintype.equivFinOfCardEq (Fintype.card_coe Bpos)).symm
  let aVal : Option (Fin mL) → ZMod p := fun u ↦
    match u with
    | none => 0
    | some i => (eL i).1
  let bVal : Option (Fin mR) → ZMod p := fun v ↦
    match v with
    | none => 0
    | some j => (eR j).1
  have haVal_inj : Function.Injective aVal := by
    intro u₁ u₂ h
    cases u₁ <;> cases u₂
    · rfl
    · exfalso
      exact (mem_erase.mp (eL _).2).1 h.symm
    · exfalso
      exact (mem_erase.mp (eL _).2).1 h
    · congr 1
      exact eL.injective (Subtype.ext h)
  have hbVal_inj : Function.Injective bVal := by
    intro v₁ v₂ h
    cases v₁ <;> cases v₂
    · rfl
    · exfalso
      exact (mem_erase.mp (eR _).2).1 h.symm
    · exfalso
      exact (mem_erase.mp (eR _).2).1 h
    · congr 1
      exact eR.injective (Subtype.ext h)
  have haVal_mem : ∀ u, aVal u ∈ A₀ := by
    intro u; cases u with
    | none => exact h0A₀
    | some i => exact (mem_erase.mp (eL i).2).2
  have hbVal_mem : ∀ v, bVal v ∈ B₀ := by
    intro v; cases v with
    | none => exact h0B₀
    | some j => exact (mem_erase.mp (eR j).2).2
  have haVal_surj : ∀ x ∈ A₀, ∃ u, aVal u = x := by
    intro x hx
    by_cases hx0 : x = 0
    · exact ⟨none, hx0.symm⟩
    · exact ⟨some (eL.symm ⟨x, mem_erase.mpr ⟨hx0, hx⟩⟩), by simp [aVal]⟩
  have hbVal_surj : ∀ y ∈ B₀, ∃ v, bVal v = y := by
    intro y hy
    by_cases hy0 : y = 0
    · exact ⟨none, hy0.symm⟩
    · exact ⟨some (eR.symm ⟨y, mem_erase.mpr ⟨hy0, hy⟩⟩), by simp [bVal]⟩
  -- Set up unknowns `ι = Fin mL ⊕ Fin mR` of size `|A| + |B| - 2`.
  let ι := Fin mL ⊕ Fin mR
  have hι_card : Fintype.card ι = A.card + B.card - 2 := by
    simp [ι]
    omega
  let zMod : ι → ZMod p := Sum.elim (fun i ↦ (eL i).1) (fun j ↦ (eR j).1)
  let indL : Option (Fin mL) → (ι → ℤ) := fun u idx ↦
    match u, idx with
    | some i, Sum.inl i' => if i = i' then 1 else 0
    | _, _ => 0
  let indR : Option (Fin mR) → (ι → ℤ) := fun v idx ↦
    match v, idx with
    | some j, Sum.inr j' => if j = j' then 1 else 0
    | _, _ => 0
  have hindL_dot : ∀ {R : Type} [CommRing R] (u : Option (Fin mL)) (x : ι → R),
      (∑ idx : ι, (indL u idx : R) * x idx) =
        match u with | none => 0 | some i => x (Sum.inl i) := by
    intro R _ u x
    rw [Fintype.sum_sum_type]
    cases u with
    | none => simp [indL]
    | some i =>
      simp only [indL, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hne
        simp [hne.symm]
      · intro hnot; exact (hnot (mem_univ i)).elim
  have hindR_dot : ∀ {R : Type} [CommRing R] (v : Option (Fin mR)) (x : ι → R),
      (∑ idx : ι, (indR v idx : R) * x idx) =
        match v with | none => 0 | some j => x (Sum.inr j) := by
    intro R _ v x
    rw [Fintype.sum_sum_type]
    cases v with
    | none => simp [indR]
    | some j =>
      simp only [indR, Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hne
        simp [hne.symm]
      · intro hnot; exact (hnot (mem_univ j)).elim
  -- Collision quadruples `(u, v, u', v')` with `aVal u + bVal v = aVal u' + bVal v'`.
  let Quad := Option (Fin mL) × Option (Fin mR) × Option (Fin mL) × Option (Fin mR)
  let C : Finset Quad := univ.filter fun q ↦
    aVal q.1 + bVal q.2.1 = aVal q.2.2.1 + bVal q.2.2.2
  let eC : Fin C.card ≃ C := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
  let rowVec : Fin C.card → (ι → ℤ) := fun r idx ↦
    let q := (eC r).1
    (indL q.1 idx + indR q.2.1 idx) - (indL q.2.2.1 idx + indR q.2.2.2 idx)
  -- Every collision row annihilates `zMod` in `ZMod p`.
  have hrow_zMod : ∀ r : Fin C.card, ∑ idx : ι, (rowVec r idx : ZMod p) * zMod idx = 0 := by
    intro r
    have hq := (mem_filter.mp (eC r).2).2
    have heval : ∀ u v, (∑ idx : ι, ((indL u idx + indR v idx : ℤ) : ZMod p) * zMod idx) =
        aVal u + bVal v := by
      intro u v
      simp_rw [Int.cast_add, add_mul, Finset.sum_add_distrib]
      rw [hindL_dot (R := ZMod p), hindR_dot (R := ZMod p)]
      cases u <;> cases v <;> rfl
    simp only [rowVec, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
    rw [heval, heval, hq, sub_self]
  -- Every collision row has squared Euclidean norm at most `4`.
  have hrow_norm : ∀ r : Fin C.card,
      dotProduct (fun idx ↦ (rowVec r idx : ℚ)) (fun idx ↦ (rowVec r idx : ℚ)) ≤ 4 := by
    intro r
    set q := (eC r).1
    have hL_sq : ∀ u₁ u₂ : Option (Fin mL),
        ∑ i : Fin mL, ((indL u₁ (Sum.inl i) - indL u₂ (Sum.inl i) : ℤ) : ℚ) ^ 2 ≤ 2 := by
      intro u₁ u₂
      have hterm : ∀ i : Fin mL,
          ((indL u₁ (Sum.inl i) - indL u₂ (Sum.inl i) : ℤ) : ℚ) ^ 2 ≤
            (indL u₁ (Sum.inl i) : ℚ) ^ 2 + (indL u₂ (Sum.inl i) : ℚ) ^ 2 := by
        intro i
        cases u₁ <;> cases u₂ <;> simp [indL]
        split_ifs <;> norm_num
      have hsum_ind : ∀ u : Option (Fin mL), ∑ i : Fin mL, (indL u (Sum.inl i) : ℚ) ^ 2 ≤ 1 := by
        intro u
        cases u with
        | none => simp [indL]
        | some i₀ =>
          rw [Finset.sum_eq_single i₀]
          · simp [indL]
          · intro i _ hne; simp [indL, hne.symm]
          · intro hnot; exact (hnot (mem_univ i₀)).elim
      calc
        ∑ i : Fin mL, ((indL u₁ (Sum.inl i) - indL u₂ (Sum.inl i) : ℤ) : ℚ) ^ 2
            ≤ ∑ i : Fin mL, ((indL u₁ (Sum.inl i) : ℚ) ^ 2 + (indL u₂ (Sum.inl i) : ℚ) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (∑ i : Fin mL, (indL u₁ (Sum.inl i) : ℚ) ^ 2) +
            (∑ i : Fin mL, (indL u₂ (Sum.inl i) : ℚ) ^ 2) := Finset.sum_add_distrib
        _ ≤ 1 + 1 := add_le_add (hsum_ind u₁) (hsum_ind u₂)
        _ = 2 := by norm_num
    have hR_sq : ∀ v₁ v₂ : Option (Fin mR),
        ∑ j : Fin mR, ((indR v₁ (Sum.inr j) - indR v₂ (Sum.inr j) : ℤ) : ℚ) ^ 2 ≤ 2 := by
      intro v₁ v₂
      have hterm : ∀ j : Fin mR,
          ((indR v₁ (Sum.inr j) - indR v₂ (Sum.inr j) : ℤ) : ℚ) ^ 2 ≤
            (indR v₁ (Sum.inr j) : ℚ) ^ 2 + (indR v₂ (Sum.inr j) : ℚ) ^ 2 := by
        intro j
        cases v₁ <;> cases v₂ <;> simp [indR]
        split_ifs <;> norm_num
      have hsum_ind : ∀ v : Option (Fin mR), ∑ j : Fin mR, (indR v (Sum.inr j) : ℚ) ^ 2 ≤ 1 := by
        intro v
        cases v with
        | none => simp [indR]
        | some j₀ =>
          rw [Finset.sum_eq_single j₀]
          · simp [indR]
          · intro j _ hne; simp [indR, hne.symm]
          · intro hnot; exact (hnot (mem_univ j₀)).elim
      calc
        ∑ j : Fin mR, ((indR v₁ (Sum.inr j) - indR v₂ (Sum.inr j) : ℤ) : ℚ) ^ 2
            ≤ ∑ j : Fin mR, ((indR v₁ (Sum.inr j) : ℚ) ^ 2 + (indR v₂ (Sum.inr j) : ℚ) ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
        _ = (∑ j : Fin mR, (indR v₁ (Sum.inr j) : ℚ) ^ 2) +
            (∑ j : Fin mR, (indR v₂ (Sum.inr j) : ℚ) ^ 2) := Finset.sum_add_distrib
        _ ≤ 1 + 1 := add_le_add (hsum_ind v₁) (hsum_ind v₂)
        _ = 2 := by norm_num
    rw [dotProduct, Fintype.sum_sum_type]
    have h1 : ∑ i : Fin mL, (rowVec r (Sum.inl i) : ℚ) * (rowVec r (Sum.inl i) : ℚ) ≤ 2 := by
      simpa [rowVec, indR, sq] using hL_sq q.1 q.2.2.1
    have h2 : ∑ j : Fin mR, (rowVec r (Sum.inr j) : ℚ) * (rowVec r (Sum.inr j) : ℚ) ≤ 2 := by
      simpa [rowVec, indL, sq] using hR_sq q.2.1 q.2.2.2
    linarith
  -- Construct a difference vector `δ : ι → ℤ` with `δ · zMod ≠ 0` that vanishes on the rational
  -- nullspace `K` of `rowVec`.
  let K : Submodule ℚ (ι → ℚ) :=
    { carrier := { x | ∀ r : Fin C.card, dotProduct (fun idx ↦ (rowVec r idx : ℚ)) x = 0 }
      add_mem' := fun hx hy r ↦ by rw [dotProduct_add, hx r, hy r, add_zero]
      zero_mem' := fun r ↦ by rw [dotProduct_zero]
      smul_mem' := fun c _ hx r ↦ by rw [dotProduct_smul, hx r, smul_zero] }
  let kerDiffL (u₁ u₂ : Option (Fin mL)) : Submodule ℚ K :=
    { carrier := { x | dotProduct (fun idx ↦ ((indL u₁ idx - indL u₂ idx : ℤ) : ℚ)) x.1 = 0 }
      add_mem' := fun {x y} hx hy ↦ by
        change dotProduct _ (x.1 + y.1) = 0
        rw [dotProduct_add, hx, hy, add_zero]
      zero_mem' := by change dotProduct _ 0 = 0; rw [dotProduct_zero]
      smul_mem' := fun c x hx ↦ by
        change dotProduct _ (c • x.1) = 0
        rw [dotProduct_smul, hx, smul_zero] }
  let kerDiffR (v₁ v₂ : Option (Fin mR)) : Submodule ℚ K :=
    { carrier := { x | dotProduct (fun idx ↦ ((indR v₁ idx - indR v₂ idx : ℤ) : ℚ)) x.1 = 0 }
      add_mem' := fun {x y} hx hy ↦ by
        change dotProduct _ (x.1 + y.1) = 0
        rw [dotProduct_add, hx, hy, add_zero]
      zero_mem' := by change dotProduct _ 0 = 0; rw [dotProduct_zero]
      smul_mem' := fun c x hx ↦ by
        change dotProduct _ (c • x.1) = 0
        rw [dotProduct_smul, hx, smul_zero] }
  have hex_delta : ∃ δ : ι → ℤ,
      (∑ idx : ι, (δ idx : ZMod p) * zMod idx) ≠ 0 ∧
      ∀ x : ι → ℚ, (∀ r : Fin C.card, dotProduct (fun idx ↦ (rowVec r idx : ℚ)) x = 0) →
        dotProduct (fun idx ↦ (δ idx : ℚ)) x = 0 := by
    by_contra hno
    push Not at hno
    let pairsL := (univ : Finset (Option (Fin mL) × Option (Fin mL))).filter fun q ↦ q.1 ≠ q.2
    let pairsR := (univ : Finset (Option (Fin mR) × Option (Fin mR))).filter fun q ↦ q.1 ≠ q.2
    let subs : Finset (Submodule ℚ K) :=
      (pairsL.image fun q ↦ kerDiffL q.1 q.2) ∪ (pairsR.image fun q ↦ kerDiffR q.1 q.2)
    have hmatchL : ∀ u : Option (Fin mL),
        (match u with | none => (0 : ZMod p) | some i => zMod (Sum.inl i)) = aVal u :=
      fun u ↦ by cases u <;> rfl
    have hmatchR : ∀ v : Option (Fin mR),
        (match v with | none => (0 : ZMod p) | some j => zMod (Sum.inr j)) = bVal v :=
      fun v ↦ by cases v <;> rfl
    have hproper : ∀ W ∈ subs, W ≠ ⊤ := by
      intro W hW
      rcases mem_union.mp hW with hL | hR
      · obtain ⟨⟨u₁, u₂⟩, hq, rfl⟩ := mem_image.mp hL
        have hne : u₁ ≠ u₂ := (mem_filter.mp hq).2
        have hnz : (∑ idx : ι, ((indL u₁ idx - indL u₂ idx : ℤ) : ZMod p) * zMod idx) ≠ 0 := by
          simp_rw [Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
          rw [hindL_dot (R := ZMod p), hindL_dot (R := ZMod p), hmatchL u₁, hmatchL u₂]
          exact sub_ne_zero.mpr fun h ↦ hne (haVal_inj h)
        obtain ⟨x, hxK, hxne⟩ := hno (fun idx ↦ indL u₁ idx - indL u₂ idx) hnz
        intro htop
        have hmem : (⟨x, hxK⟩ : K) ∈ kerDiffL u₁ u₂ := by rw [htop]; trivial
        exact hxne hmem
      · obtain ⟨⟨v₁, v₂⟩, hq, rfl⟩ := mem_image.mp hR
        have hne : v₁ ≠ v₂ := (mem_filter.mp hq).2
        have hnz : (∑ idx : ι, ((indR v₁ idx - indR v₂ idx : ℤ) : ZMod p) * zMod idx) ≠ 0 := by
          simp_rw [Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
          rw [hindR_dot (R := ZMod p), hindR_dot (R := ZMod p), hmatchR v₁, hmatchR v₂]
          exact sub_ne_zero.mpr fun h ↦ hne (hbVal_inj h)
        obtain ⟨x, hxK, hxne⟩ := hno (fun idx ↦ indR v₁ idx - indR v₂ idx) hnz
        intro htop
        have hmem : (⟨x, hxK⟩ : K) ∈ kerDiffR v₁ v₂ := by rw [htop]; trivial
        exact hxne hmem
    obtain ⟨⟨x, hxK⟩, hx_avoid⟩ := exists_notMem_finset_submodules subs hproper
    -- Define rational coordinates `α` and `β` from `x ∈ K`; avoidance makes them injective.
    let α : Option (Fin mL) → ℚ := fun u ↦ match u with | none => 0 | some i => x (Sum.inl i)
    let β : Option (Fin mR) → ℚ := fun v ↦ match v with | none => 0 | some j => x (Sum.inr j)
    have hα_inj : Function.Injective α := by
      intro u₁ u₂ h
      by_contra hne
      have hmem_subs : kerDiffL u₁ u₂ ∈ subs :=
        mem_union_left _ (mem_image.mpr ⟨(u₁, u₂), mem_filter.mpr ⟨mem_univ _, hne⟩, rfl⟩)
      apply hx_avoid _ hmem_subs
      change dotProduct (fun idx ↦ ((indL u₁ idx - indL u₂ idx : ℤ) : ℚ)) x = 0
      simp_rw [dotProduct, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
      rw [hindL_dot (R := ℚ), hindL_dot (R := ℚ)]
      exact sub_eq_zero.mpr h
    have hβ_inj : Function.Injective β := by
      intro v₁ v₂ h
      by_contra hne
      have hmem_subs : kerDiffR v₁ v₂ ∈ subs :=
        mem_union_right _ (mem_image.mpr ⟨(v₁, v₂), mem_filter.mpr ⟨mem_univ _, hne⟩, rfl⟩)
      apply hx_avoid _ hmem_subs
      change dotProduct (fun idx ↦ ((indR v₁ idx - indR v₂ idx : ℤ) : ℚ)) x = 0
      simp_rw [dotProduct, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
      rw [hindR_dot (R := ℚ), hindR_dot (R := ℚ)]
      exact sub_eq_zero.mpr h
    -- Every collision in `ZMod p` lifts to a rational sum equality `α u + β v = α u' + β v'`.
    have hcoll_rat : ∀ u u' v v', aVal u + bVal v = aVal u' + bVal v' →
        α u + β v = α u' + β v' := by
      intro u u' v v' heq
      have hqmem : (u, v, u', v') ∈ C := mem_filter.mpr ⟨mem_univ _, heq⟩
      have hr := hxK (eC.symm ⟨(u, v, u', v'), hqmem⟩)
      simp only [rowVec, Equiv.apply_symm_apply, dotProduct, Int.cast_sub, Int.cast_add,
        sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hr
      rw [hindL_dot (R := ℚ), hindR_dot (R := ℚ), hindL_dot (R := ℚ), hindR_dot (R := ℚ)] at hr
      exact sub_eq_zero.mp hr
    -- Min and max elements of `α` and `β` yield two distinct uniquely represented sums in `A₀+B₀`.
    obtain ⟨uMin, -, huMin⟩ := Finset.exists_min_image univ α univ_nonempty
    obtain ⟨uMax, -, huMax⟩ := Finset.exists_max_image univ α univ_nonempty
    obtain ⟨vMin, -, hvMin⟩ := Finset.exists_min_image univ β univ_nonempty
    obtain ⟨vMax, -, hvMax⟩ := Finset.exists_max_image univ β univ_nonempty
    have hu_lt : α uMin < α uMax := by
      have hne_opt : (none : Option (Fin mL)) ≠ some ⟨0, hmL_pos⟩ := by simp
      have hne_val : α none ≠ α (some ⟨0, hmL_pos⟩) := fun h ↦ hne_opt (hα_inj h)
      have hle1 := huMin none (mem_univ _)
      have hle2 := huMin (some ⟨0, hmL_pos⟩) (mem_univ _)
      have hge1 := huMax none (mem_univ _)
      have hge2 := huMax (some ⟨0, hmL_pos⟩) (mem_univ _)
      by_contra hnot
      have heq : α uMin = α uMax := le_antisymm (huMin uMax (mem_univ _)) (not_lt.mp hnot)
      exact hne_val (by linarith)
    have hv_lt : β vMin < β vMax := by
      have hne_opt : (none : Option (Fin mR)) ≠ some ⟨0, hmR_pos⟩ := by simp
      have hne_val : β none ≠ β (some ⟨0, hmR_pos⟩) := fun h ↦ hne_opt (hβ_inj h)
      have hle1 := hvMin none (mem_univ _)
      have hle2 := hvMin (some ⟨0, hmR_pos⟩) (mem_univ _)
      have hge1 := hvMax none (mem_univ _)
      have hge2 := hvMax (some ⟨0, hmR_pos⟩) (mem_univ _)
      by_contra hnot
      have heq : β vMin = β vMax := le_antisymm (hvMin vMax (mem_univ _)) (not_lt.mp hnot)
      exact hne_val (by linarith)
    have hmin_uniq : ∀ x ∈ A₀, ∀ y ∈ B₀, x + y = aVal uMin + bVal vMin →
        x = aVal uMin ∧ y = bVal vMin := by
      intro x hx y hy hsum
      obtain ⟨u', rfl⟩ := haVal_surj x hx
      obtain ⟨v', rfl⟩ := hbVal_surj y hy
      have hrat := hcoll_rat u' uMin v' vMin hsum
      have h1 := huMin u' (mem_univ _)
      have h2 := hvMin v' (mem_univ _)
      have hαeq : α u' = α uMin := by linarith
      have hβeq : β v' = β vMin := by linarith
      rw [hα_inj hαeq, hβ_inj hβeq]
      exact ⟨rfl, rfl⟩
    have hmax_uniq : ∀ x ∈ A₀, ∀ y ∈ B₀, x + y = aVal uMax + bVal vMax →
        x = aVal uMax ∧ y = bVal vMax := by
      intro x hx y hy hsum
      obtain ⟨u', rfl⟩ := haVal_surj x hx
      obtain ⟨v', rfl⟩ := hbVal_surj y hy
      have hrat := hcoll_rat u' uMax v' vMax hsum
      have h1 := huMax u' (mem_univ _)
      have h2 := hvMax v' (mem_univ _)
      have hαeq : α u' = α uMax := by linarith
      have hβeq : β v' = β vMax := by linarith
      rw [hα_inj hαeq, hβ_inj hβeq]
      exact ⟨rfl, rfl⟩
    have hpair_ne : (aVal uMin, bVal vMin) ≠ (aVal uMax, bVal vMax) := by
      intro heq
      rw [Prod.mk.injEq] at heq
      have : uMin = uMax := haVal_inj heq.1
      rw [this] at hu_lt
      exact lt_irrefl _ hu_lt
    have hmem_min : (aVal uMin, bVal vMin) ∈ (A₀ ×ˢ B₀).filter fun q ↦
        ∀ x ∈ A₀, ∀ y ∈ B₀, x + y = q.1 + q.2 → x = q.1 ∧ y = q.2 :=
      mem_filter.mpr ⟨mem_product.mpr ⟨haVal_mem uMin, hbVal_mem vMin⟩, hmin_uniq⟩
    have hmem_max : (aVal uMax, bVal vMax) ∈ (A₀ ×ˢ B₀).filter fun q ↦
        ∀ x ∈ A₀, ∀ y ∈ B₀, x + y = q.1 + q.2 → x = q.1 ∧ y = q.2 :=
      mem_filter.mpr ⟨mem_product.mpr ⟨haVal_mem uMax, hbVal_mem vMax⟩, hmax_uniq⟩
    have hge2 : 2 ≤ ((A₀ ×ˢ B₀).filter fun q ↦
        ∀ x ∈ A₀, ∀ y ∈ B₀, x + y = q.1 + q.2 → x = q.1 ∧ y = q.2).card :=
      one_lt_card.mpr ⟨_, hmem_min, _, hmem_max, hpair_ne⟩
    omega
  obtain ⟨δ, hδ_nz, hδ_orth⟩ := hex_delta
  -- Express `δ` in the `ℚ`-span of `rowVec`, extract the `ρ × ρ` submatrix `B`, and apply Cramer.
  have hδ_span : (fun idx ↦ (δ idx : ℚ)) ∈
      Submodule.span ℚ (Set.range fun r : Fin C.card ↦ fun idx ↦ (rowVec r idx : ℚ)) :=
    mem_span_of_forall_dotProduct_eq_zero _ _ hδ_orth
  obtain ⟨ρ, ridx, cidx, u, hρ_le, hcidx_inj, hBdet_nz, hcramer⟩ :=
    exists_square_submatrix_cramer rowVec δ hδ_span
  let Bmat : Matrix (Fin ρ) (Fin ρ) ℤ := fun a b ↦ rowVec (ridx a) (cidx b)
  -- Evaluate `Bmat.det * δ = u ᵥ* M` against `zMod` in `ZMod p` to deduce `p ∣ Bmat.det`.
  have hBdet_mod : (Bmat.det : ZMod p) = 0 := by
    have hsum_eq : (Bmat.det : ZMod p) * (∑ idx : ι, (δ idx : ZMod p) * zMod idx) = 0 := by
      rw [Finset.mul_sum]
      calc
        ∑ idx : ι, (Bmat.det : ZMod p) * ((δ idx : ZMod p) * zMod idx)
            = ∑ idx : ι, ((Bmat.det * δ idx : ℤ) : ZMod p) * zMod idx := by
              refine Finset.sum_congr rfl fun idx _ ↦ by push_cast; ring
        _ = ∑ idx : ι, ((∑ a : Fin ρ, u a * rowVec (ridx a) idx : ℤ) : ZMod p) * zMod idx := by
              refine Finset.sum_congr rfl fun idx _ ↦ by rw [hcramer idx]
        _ = ∑ a : Fin ρ, (u a : ZMod p) *
              (∑ idx : ι, (rowVec (ridx a) idx : ZMod p) * zMod idx) := by
              simp_rw [Int.cast_sum, Int.cast_mul, Finset.sum_mul, mul_assoc]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ ↦ by rw [Finset.mul_sum]
        _ = 0 := by
              refine Finset.sum_eq_zero fun a _ ↦ ?_
              rw [hrow_zMod (ridx a), mul_zero]
    exact (mul_eq_zero.mp hsum_eq).resolve_right hδ_nz
  have hp_dvd : (p : ℤ) ∣ Bmat.det := (ZMod.intCast_zmod_eq_zero_iff_dvd Bmat.det p).mp hBdet_mod
  have hp_le_abs : p ≤ Bmat.det.natAbs := by
    have hdvd_nat : p ∣ Bmat.det.natAbs := Int.natCast_dvd.mp hp_dvd
    have hpos : 0 < Bmat.det.natAbs := Int.natAbs_pos.mpr hBdet_nz
    exact Nat.le_of_dvd hpos hdvd_nat
  -- Bound `Bmat.det.natAbs ≤ 2 ^ ρ` via Hadamard's inequality over `ℚ`.
  let Bq : Matrix (Fin ρ) (Fin ρ) ℚ := Bmat.map (Int.cast : ℤ → ℚ)
  have hBq_row : ∀ a : Fin ρ, dotProduct (Bq a) (Bq a) ≤ 4 := by
    intro a
    have hsub : ∑ b : Fin ρ, (Bq a b) * (Bq a b) ≤
        ∑ idx : ι, (rowVec (ridx a) idx : ℚ) * (rowVec (ridx a) idx : ℚ) := by
      have heq : ∑ b : Fin ρ, (Bq a b) * (Bq a b) =
          ∑ idx ∈ univ.image cidx, (rowVec (ridx a) idx : ℚ) * (rowVec (ridx a) idx : ℚ) := by
        rw [Finset.sum_image (fun b₁ _ b₂ _ h ↦ hcidx_inj h)]
        rfl
      rw [heq]
      exact Finset.sum_le_univ_sum_of_nonneg fun idx ↦ mul_self_nonneg _
    exact hsub.trans (hrow_norm (ridx a))
  have hhad : Bq.det ^ 2 ≤ 4 ^ ρ := by
    calc
      Bq.det ^ 2 ≤ ∏ a : Fin ρ, dotProduct (Bq a) (Bq a) := sq_det_le_prod_row_dot Bq
      _ ≤ ∏ _a : Fin ρ, (4 : ℚ) := by
        gcongr with a _
        · intro a _
          exact dotProduct_self_nonneg (Bq a)
        · exact hBq_row a
      _ = 4 ^ ρ := by simp
  have hBdet_cast : (Bmat.det : ℚ) = Bq.det := by
    simpa [Bq] using (Int.castRingHom ℚ).map_det Bmat
  have habs_sq : (Bmat.det.natAbs : ℚ) ^ 2 ≤ ((2 ^ ρ : ℕ) : ℚ) ^ 2 := by
    have h1 : (Bmat.det.natAbs : ℚ) ^ 2 = Bq.det ^ 2 := by
      rw [← hBdet_cast]
      simp
    have h2 : ((2 ^ ρ : ℕ) : ℚ) ^ 2 = (4 : ℚ) ^ ρ := by
      push_cast
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [h1, h2]
    exact hhad
  have habs_le : Bmat.det.natAbs ≤ 2 ^ ρ := by
    have hnat : Bmat.det.natAbs ^ 2 ≤ (2 ^ ρ) ^ 2 := by exact_mod_cast habs_sq
    by_contra hlt
    push Not at hlt
    have : (2 ^ ρ) ^ 2 < Bmat.det.natAbs ^ 2 := Nat.pow_lt_pow_left hlt two_ne_zero
    omega
  have hpow_le : 2 ^ ρ ≤ 2 ^ (A.card + B.card - 2) :=
    Nat.pow_le_pow_right (by norm_num) (hι_card ▸ hρ_le)
  exact hp_le_abs.trans (habs_le.trans hpow_le)

/-- **Logarithmic lower bound on `mUnit (ℤ/pℤ)`**: for every prime `p`,
`⌈log₂ p⌉ + 2 ≤ mUnit (Multiplicative (ZMod p))`. -/
theorem clog_two_add_two_le_mUnit_zmod (p : ℕ) [Fact p.Prime] :
    ((Nat.clog 2 p + 2 : ℕ) : ℕ∞) ≤ Collision.mUnit (Multiplicative (ZMod p)) := by
  refine le_sInf ?_
  rintro n ⟨A, B, hA, hB, hu, rfl⟩
  have hpow : p ≤ 2 ^ (A.card + B.card - 2) :=
    prime_le_two_pow_of_unitSupport_zmod hA hB hu
  have hclog : Nat.clog 2 p ≤ A.card + B.card - 2 :=
    (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hpow
  exact_mod_cast (by omega : Nat.clog 2 p + 2 ≤ A.card + B.card)

end HadamardZMod

/-! ### Explicit dyadic midpoint upper bound on `ℤ/pℤ` -/

section DyadicUpperBound

/-- In an abelian group, `HasMinMult A A 2` holds as soon as `A` is nonempty and every square
`a * a` (`a ∈ A`) admits a second representation `b * c` with `b, c ∈ A` and `b ≠ a`. -/
private lemma hasMinMult_self_two_of_comm {G : Type*} [CommGroup G] {A : Finset G}
    (hAne : A.Nonempty)
    (hsq : ∀ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, b * c = a * a ∧ b ≠ a) :
    HasMinMult A A 2 := by
  classical
  refine ⟨hAne, hAne, fun g hg ↦ ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hg
  rw [repCount_eq_card_filter]
  by_cases hab : a = b
  · subst hab
    obtain ⟨x, hx, y, hy, hxy, hne⟩ := hsq a ha
    refine one_lt_card.mpr ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hxy⟩,
      (a, a), mem_filter.mpr ⟨mem_product.mpr ⟨ha, ha⟩, rfl⟩, fun h ↦ hne (congrArg Prod.fst h)⟩
  · refine one_lt_card.mpr ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, rfl⟩,
      (b, a), mem_filter.mpr ⟨mem_product.mpr ⟨hb, ha⟩, mul_comm b a⟩,
      fun h ↦ hab (congrArg Prod.fst h)⟩

/-- **Matching logarithmic upper bound on `m1 (ℤ/pℤ; 2)`**: for every prime `p`,
`m1 (Multiplicative (ZMod p)) 2 ≤ 4 ⌊log₂ p⌋ + 1`. -/
theorem m1_zmod_two_le_log (p : ℕ) [Fact p.Prime] :
    Collision.m1 (Multiplicative (ZMod p)) 2 ≤ ((4 * Nat.log 2 p + 1 : ℕ) : ℕ∞) := by
  classical
  have hp : p.Prime := Fact.out
  by_cases hp5 : p < 5
  · -- Small primes `p = 2` and `p = 3`: take `A = univ`.
    have hlog : 1 ≤ Nat.log 2 p :=
      Nat.le_log_of_pow_le (by norm_num) (by rw [pow_one]; exact hp.two_le)
    have hcard : (univ : Finset (Multiplicative (ZMod p))).card ≤ 4 * Nat.log 2 p + 1 := by
      have : (univ : Finset (Multiplicative (ZMod p))).card = p := by
        simp [ZMod.card p]
      omega
    have hmult : HasMinMult (univ : Finset (Multiplicative (ZMod p))) univ 2 := by
      refine hasMinMult_self_two_of_comm univ_nonempty fun a _ ↦ ?_
      let b : Multiplicative (ZMod p) := Multiplicative.ofAdd (Multiplicative.toAdd a + 1)
      let c : Multiplicative (ZMod p) := Multiplicative.ofAdd (Multiplicative.toAdd a - 1)
      refine ⟨b, mem_univ _, c, mem_univ _, ?_, ?_⟩
      · apply Multiplicative.toAdd.injective
        simp [b, c]
      · intro heq
        have h1 : Multiplicative.toAdd a + 1 = Multiplicative.toAdd a :=
          congrArg Multiplicative.toAdd heq
        have h10 : (1 : ZMod p) = 0 := by simp at h1
        exact one_ne_zero h10
    exact (m1_le_of_hasMinMult hmult).trans (by exact_mod_cast hcard)
  · -- Odd prime `p ≥ 5`: dyadic midpoint ravel `A = {0} ∪ {±q_i, ±(q_i + 1) : 1 ≤ i ≤ ⌊log₂ p⌋}`.
    have hp_ge5 : 5 ≤ p := by omega
    have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    let k := Nat.log 2 p
    have hk2 : 2 ≤ k := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
    have hpow_le : 2 ^ k ≤ p := Nat.pow_log_le_self 2 hp.ne_zero
    have hlt_pow : p < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
    let q : ℕ → ℕ := fun i ↦ p / 2 ^ i
    have hqk : q k = 1 := by
      dsimp [q]
      have hpos2 : 0 < 2 ^ k := pow_pos (by norm_num) k
      have hge1 : 1 ≤ p / 2 ^ k := Nat.div_pos hpow_le hpos2
      have hlt2 : p / 2 ^ k < 2 :=
        Nat.div_lt_of_lt_mul (by simpa [pow_succ, mul_comm] using hlt_pow)
      omega
    have hq_step : ∀ i : ℕ, 1 ≤ i → q (i - 1) = 2 * q i ∨ q (i - 1) = 2 * q i + 1 := by
      intro i hi
      have hdiv : q i = q (i - 1) / 2 := by
        dsimp [q]
        rw [Nat.div_div_eq_div_mul, ← pow_succ, show i - 1 + 1 = i by omega]
      rw [hdiv]
      have hmod := Nat.div_add_mod (q (i - 1)) 2
      have hlt2 : q (i - 1) % 2 < 2 := Nat.mod_lt _ (by norm_num)
      omega
    have hq_pos : ∀ i, 1 ≤ i → i ≤ k → 1 ≤ q i := by
      intro i _ hik
      dsimp [q]
      have hle : 2 ^ i ≤ p := (Nat.pow_le_pow_right (by norm_num) hik).trans hpow_le
      exact Nat.div_pos hle (pow_pos (by norm_num) i)
    have hq_lt : ∀ i, 1 ≤ i → q i < p := by
      intro i hi
      dsimp [q]
      exact Nat.div_lt_self hp.pos (Nat.one_lt_pow (by omega) (by norm_num))
    have hq1_ge2 : 2 ≤ q 1 := by dsimp [q]; omega
    have hq1_eq : p = 2 * q 1 + 1 := by dsimp [q]; omega
    have hq_small : ∀ i, 2 ≤ i → q i + 1 < p := by
      intro i hi
      have h4 : 4 ≤ 2 ^ i := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hi
        norm_num at this ⊢
        exact this
      have hle : q i ≤ p / 4 := Nat.div_le_div_left h4 (by norm_num)
      omega
    -- Build the additive set `S ⊆ ZMod p` of size at most `4k + 1`.
    let block (i : ℕ) : Finset (ZMod p) :=
      {(q i : ZMod p), ((q i + 1 : ℕ) : ZMod p), -(q i : ZMod p), -((q i + 1 : ℕ) : ZMod p)}
    let S : Finset (ZMod p) := insert 0 ((Finset.Icc 1 k).biUnion block)
    have hScard : S.card ≤ 4 * k + 1 := by
      calc
        S.card ≤ ((Finset.Icc 1 k).biUnion block).card + 1 := card_insert_le _ _
        _ ≤ (∑ i ∈ Finset.Icc 1 k, (block i).card) + 1 :=
          Nat.add_le_add_right card_biUnion_le 1
        _ ≤ (∑ _i ∈ Finset.Icc 1 k, 4) + 1 := by
          refine Nat.add_le_add_right (Finset.sum_le_sum fun i _ ↦ ?_) 1
          exact (card_insert_le _ _).trans <| Nat.add_le_add_right
            ((card_insert_le _ _).trans <| Nat.add_le_add_right
              ((card_insert_le _ _).trans (by simp)) 1) 1
        _ = 4 * k + 1 := by simp [mul_comm]
    have h0S : (0 : ZMod p) ∈ S := mem_insert_self _ _
    have hqS : ∀ i, 1 ≤ i → i ≤ k → (q i : ZMod p) ∈ S := fun i h1 h2 ↦
      mem_insert_of_mem (mem_biUnion.mpr ⟨i, Finset.mem_Icc.mpr ⟨h1, h2⟩, by simp [block]⟩)
    have hq1S : ∀ i, 1 ≤ i → i ≤ k → ((q i + 1 : ℕ) : ZMod p) ∈ S := fun i h1 h2 ↦
      mem_insert_of_mem (mem_biUnion.mpr ⟨i, Finset.mem_Icc.mpr ⟨h1, h2⟩, by simp [block]⟩)
    have hnegS : ∀ x ∈ S, -x ∈ S := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx'
      · simpa using h0S
      · obtain ⟨i, hi, hxb⟩ := mem_biUnion.mp hx'
        refine mem_insert_of_mem (mem_biUnion.mpr ⟨i, hi, ?_⟩)
        simp only [block, mem_insert, mem_singleton] at hxb ⊢
        rcases hxb with rfl | rfl | rfl | rfl <;> simp
    have h1S : (1 : ZMod p) ∈ S := by
      have := hqS k (by omega) le_rfl
      rwa [hqk, Nat.cast_one] at this
    have hneg1S : (-1 : ZMod p) ∈ S := hnegS 1 h1S
    have h2S : (2 : ZMod p) ∈ S := by
      have := hq1S k (by omega) le_rfl
      rw [hqk] at this
      simpa using this
    have hcast_ne_zero : ∀ n : ℕ, 1 ≤ n → n < p → (n : ZMod p) ≠ 0 := by
      intro n h1 hlt h0
      have hdvd := (ZMod.natCast_eq_zero_iff n p).mp h0
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    -- Check the doubling condition for every nonnegative generator, then negate.
    have hdoub_pos : ∀ i, 1 ≤ i → i ≤ k →
        (∃ b ∈ S, ∃ c ∈ S, b + c = (q i : ZMod p) + (q i : ZMod p) ∧ b ≠ (q i : ZMod p)) ∧
        (∃ b ∈ S, ∃ c ∈ S,
          b + c = ((q i + 1 : ℕ) : ZMod p) + ((q i + 1 : ℕ) : ZMod p) ∧
          b ≠ ((q i + 1 : ℕ) : ZMod p)) := by
      intro i h1 hik
      by_cases hi1 : i = 1
      · subst hi1
        have h2q1 : (q 1 : ZMod p) + (q 1 : ZMod p) = -1 := by
          have hp0 : (p : ZMod p) = 0 := ZMod.natCast_self p
          have hcast : (p : ZMod p) = 2 * (q 1 : ZMod p) + 1 := by
            have := congrArg (Nat.cast : ℕ → ZMod p) hq1_eq
            push_cast at this
            exact this
          linear_combination hp0 - hcast
        constructor
        · refine ⟨0, h0S, -1, hneg1S, by rw [zero_add, h2q1], ?_⟩
          exact (hcast_ne_zero (q 1) (by omega) (hq_lt 1 le_rfl)).symm
        · refine ⟨2, h2S, -1, hneg1S, ?_, ?_⟩
          · push_cast
            linear_combination -h2q1
          · intro heq
            have hsub : ((q 1 - 1 : ℕ) : ZMod p) = 0 := by
              have hq1_cast : ((q 1 - 1 : ℕ) : ZMod p) = (q 1 : ZMod p) - 1 := by
                rw [Nat.cast_sub (by omega), Nat.cast_one]
              rw [hq1_cast]
              push_cast at heq
              linear_combination -heq
            exact hcast_ne_zero (q 1 - 1) (by omega) (by have := hq_lt 1 le_rfl; omega) hsub
      · have hi2 : 2 ≤ i := by omega
        have hi_prev1 : 1 ≤ i - 1 := by omega
        have hi_prevk : i - 1 ≤ k := by omega
        rcases hq_step i h1 with heven | hodd
        · constructor
          · refine ⟨0, h0S, (q (i - 1) : ZMod p), hqS (i - 1) hi_prev1 hi_prevk, ?_, ?_⟩
            · rw [zero_add, heven]
              push_cast
              ring
            · exact (hcast_ne_zero (q i) (hq_pos i h1 hik) (hq_lt i h1)).symm
          · refine ⟨1, h1S, ((q (i - 1) + 1 : ℕ) : ZMod p), hq1S (i - 1) hi_prev1 hi_prevk,
              ?_, ?_⟩
            · rw [heven]
              push_cast
              ring
            · intro heq
              have h0 : (q i : ZMod p) = 0 := by
                push_cast at heq
                linear_combination -heq
              exact hcast_ne_zero (q i) (hq_pos i h1 hik) (hq_lt i h1) h0
        · constructor
          · refine ⟨-1, hneg1S, (q (i - 1) : ZMod p), hqS (i - 1) hi_prev1 hi_prevk, ?_, ?_⟩
            · rw [hodd]
              push_cast
              ring
            · intro heq
              have h0 : ((q i + 1 : ℕ) : ZMod p) = 0 := by
                push_cast
                linear_combination -heq
              exact hcast_ne_zero (q i + 1) (by omega) (hq_small i hi2) h0
          · refine ⟨0, h0S, ((q (i - 1) + 1 : ℕ) : ZMod p), hq1S (i - 1) hi_prev1 hi_prevk,
              ?_, ?_⟩
            · rw [zero_add, hodd]
              push_cast
              ring
            · exact (hcast_ne_zero (q i + 1) (by omega) (hq_small i hi2)).symm
    -- Lift `S` to `Multiplicative (ZMod p)`.
    let A : Finset (Multiplicative (ZMod p)) := S.map Multiplicative.ofAdd.toEmbedding
    have hAcard : A.card ≤ 4 * k + 1 := by rw [card_map]; exact hScard
    have hmult : HasMinMult A A 2 := by
      refine hasMinMult_self_two_of_comm ⟨Multiplicative.ofAdd 0, mem_map.mpr ⟨0, h0S, rfl⟩⟩ ?_
      intro a ha
      obtain ⟨x, hxS, rfl⟩ := mem_map.mp ha
      suffices hadd : ∃ b ∈ S, ∃ c ∈ S, b + c = x + x ∧ b ≠ x by
        obtain ⟨b, hb, c, hc, hsum, hne⟩ := hadd
        refine ⟨Multiplicative.ofAdd b, mem_map.mpr ⟨b, hb, rfl⟩,
          Multiplicative.ofAdd c, mem_map.mpr ⟨c, hc, rfl⟩, ?_, ?_⟩
        · dsimp only [Equiv.coe_toEmbedding]
          rw [← ofAdd_add, ← ofAdd_add, hsum]
        · intro heq; exact hne (Multiplicative.ofAdd.injective heq)
      rcases mem_insert.mp hxS with rfl | hx'
      · exact ⟨1, h1S, -1, hneg1S, by ring, one_ne_zero⟩
      · obtain ⟨i, hi, hxb⟩ := mem_biUnion.mp hx'
        obtain ⟨h1, hik⟩ := Finset.mem_Icc.mp hi
        obtain ⟨hqi, hqi1⟩ := hdoub_pos i h1 hik
        simp only [block, mem_insert, mem_singleton] at hxb
        rcases hxb with rfl | rfl | rfl | rfl
        · exact hqi
        · exact hqi1
        · obtain ⟨b, hb, c, hc, hsum, hne⟩ := hqi
          exact ⟨-b, hnegS b hb, -c, hnegS c hc, by linear_combination -hsum,
            fun h ↦ hne (neg_inj.mp h)⟩
        · obtain ⟨b, hb, c, hc, hsum, hne⟩ := hqi1
          exact ⟨-b, hnegS b hb, -c, hnegS c hc, by linear_combination -hsum,
            fun h ↦ hne (neg_inj.mp h)⟩
    exact (m1_le_of_hasMinMult hmult).trans (by exact_mod_cast hAcard)

/-- **Matching logarithmic upper bound on `m2 (ℤ/pℤ; 2)`**: for every prime `p`,
`m2 (Multiplicative (ZMod p)) 2 ≤ 8 ⌊log₂ p⌋ + 2`. -/
theorem m2_zmod_two_le_log (p : ℕ) [Fact p.Prime] :
    Collision.m2 (Multiplicative (ZMod p)) 2 ≤ ((8 * Nat.log 2 p + 2 : ℕ) : ℕ∞) := by
  calc
    m2 (Multiplicative (ZMod p)) 2 ≤ 2 * m1 (Multiplicative (ZMod p)) 2 :=
      m2_le_two_mul_m1 _ 2
    _ ≤ 2 * ((4 * Nat.log 2 p + 1 : ℕ) : ℕ∞) := by
      gcongr
      exact m1_zmod_two_le_log p
    _ = ((8 * Nat.log 2 p + 2 : ℕ) : ℕ∞) := by
      norm_cast
      ring

end DyadicUpperBound

end Spectrum.Proof
end
