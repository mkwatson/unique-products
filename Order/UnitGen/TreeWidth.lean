module

public import Order.Flagship2.WidthDescent
public import Order.UnitGen.TreeCut

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Tree-Width Criterion and Higher-Rank Real Dihedral Criterion

This file combines the real directional Laurent-width calculus (`Order.UnitGen.RealLaurentWidth`),
universal Coxeter peeling (`Order.UnitGen.TreePeel`), and tree-cut invariants (`Order.UnitGen.TreeCut`) to
prove the first two headline theorems (Theorems A and B of `UnitGen.pdf`):

1. `UnitGen.Proofs.hasTrivialUnits_of_treeWidth`: abstract tree-width criterion for universal
   Coxeter extensions `1 → ℤⁿ → G → *_{i : ι} C₂ → 1` (`|ι| ≥ 2`) with real-valued direction
   forms `φ_i : ℤⁿ →+ ℝ` and `(2 |ι| - 3) M ≤ λ`.
2. `UnitGen.Proofs.hasTrivialUnits_of_dihedralRealWidth`: higher-rank real dihedral criterion
   for `1 → ℤⁿ → G → D_∞ → 1` with `|c_{st} c_{ts}| ≥ 1`, deduced directly from Theorem A via
   `dihedralEquivUniversalCoxeter` and √-rescaling of the two eigenforms.

We also prove `UnitGen.Proofs.isMulTorsionFree_of_treeWidth`, showing that parity protection
automatically forces torsion-freeness for every universal Coxeter extension satisfying the
tree-width hypotheses.
-/

@[expose] public section

namespace UnitGen.Proofs

open Associates Finset Flagship2.CutInvariant MonoidAlgebra UnitGen

universe u v

/-! ### Auxiliary width bounds on `cutBranch` and single-coset strictness -/

section TreeWidthEngine

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {G : Type u} [Group G]
  (C : CoxeterExt G ι n) {k : Type*} [Field k]
  (φ : ι → (Fin n → ℤ) →+ ℝ) (lam M : ℝ)

private theorem cutBranch_transverse_le
    (htrans : ∀ i j, i ≠ j → ∃ c : ℝ, lam ≤ |c| ∧
      ∀ v, φ i v + φ i (C.sigma (C.a j) v) = 2 * c * φ j v)
    {i j : ι} (hij : i ≠ j) {u : CoxeterSpace C k} (hright : C.HasRightScalarInv u) :
    lam * assocWidth (φ j) (cutBranch C j u) ≤ assocWidth (φ i) (cutBranch C j u) := by
  obtain ⟨c, hlam, hcross⟩ := htrans i j hij
  have hfix := cutBranch_fixed C j hright
  have hne := cutBranch_ne_zero C j hright
  generalize cutBranch C j u = x at hfix hne ⊢
  obtain ⟨f, rfl⟩ := mk_surjective x
  rw [mk_ne_zero] at hne
  rw [assocWidth_mk (φ j) hne, assocWidth_mk (φ i) hne]
  rw [act_mk] at hfix
  exact width_transverse_le hlam hcross hne (mk_eq_mk_iff_associated.mp hfix)

private theorem cutBranch_distortion_all_le
    (hM : 1 ≤ M) (hlam1 : 1 ≤ lam)
    (htrans : ∀ i j, i ≠ j → ∃ c : ℝ, lam ≤ |c| ∧
      ∀ v, φ i v + φ i (C.sigma (C.a j) v) = 2 * c * φ j v)
    (hdist : ∀ i j l, i ≠ j → l ≠ i → l ≠ j → ∃ α β : ℝ, |α| + |β| ≤ M ∧
      ∀ v, 2 * φ l v = α * (φ i v + φ i (C.sigma (C.a j) v)) +
        β * (φ i v - φ i (C.sigma (C.a j) v)))
    {i j : ι} (hij : i ≠ j) (l : ι) {u : CoxeterSpace C k} (hright : C.HasRightScalarInv u) :
    assocWidth (φ l) (cutBranch C j u) ≤ M * assocWidth (φ i) (cutBranch C j u) := by
  have hne := cutBranch_ne_zero C j hright
  have hwi_nn : 0 ≤ assocWidth (φ i) (cutBranch C j u) := assocWidth_nonneg (φ i) hne
  by_cases hli : l = i
  · subst hli; nlinarith
  · by_cases hlj : l = j
    · subst l
      have htr := cutBranch_transverse_le C φ lam htrans hij hright
      have hwj_nn : 0 ≤ assocWidth (φ j) (cutBranch C j u) := assocWidth_nonneg (φ j) hne
      nlinarith
    · obtain ⟨α, β, hαβ, hd⟩ := hdist i j l hij hli hlj
      have hfix := cutBranch_fixed C j hright
      generalize cutBranch C j u = x at hfix hne ⊢
      obtain ⟨f, rfl⟩ := mk_surjective x
      rw [mk_ne_zero] at hne
      rw [assocWidth_mk (φ l) hne, assocWidth_mk (φ i) hne]
      rw [act_mk] at hfix
      exact width_distortion_le hαβ hd hne (mk_eq_mk_iff_associated.mp hfix)

private theorem cutBranch_pos_of_singleCoset_le (i : ι)
    (hinv : ∀ v, φ i (C.sigma (C.a i) v) = φ i v)
    (hpar : ∀ v, φ i (C.sqVec i) ≠ 2 * φ i v)
    {u : CoxeterSpace C k} (hright : C.HasRightScalarInv u)
    (hs : C.IsSingleCoset u) (hne : u ≠ 0)
    {f g : LaurentPoly k n} (hf : f ≠ 0) (hg : g ≠ 0)
    (hle : width (φ i) g ≤ width (φ i) f) :
    0 < assocWidth (φ i) (cutBranch C i (C.block i f g * u)) := by
  have hgain := tree_cut_width_gain C i hinv hpar hright (f := f) hg
  have hstrict := (blockDelta_mixed hinv hpar hf hg).2.2.2 hle
  have hbr0 : cutBranch C i u = 1 :=
    cut_eq_one_of_isSingleCoset C (isBranchPartition_startsWith i) hs hne
  have hcp0 : cutComp C i u = 1 :=
    cut_eq_one_of_isSingleCoset C (isBranchPartition_startsWith_or_one i) hs hne
  rw [hbr0, hcp0, assocWidth_one] at hgain
  linarith

private theorem cutBranch_pos_of_singleCoset (i : ι)
    (hinv : ∀ v, φ i (C.sigma (C.a i) v) = φ i v)
    (hpar : ∀ v, φ i (C.sqVec i) ≠ 2 * φ i v)
    {u : CoxeterSpace C k} (hright : C.HasRightScalarInv u)
    (hs : C.IsSingleCoset u) (hne : u ≠ 0)
    {f g : LaurentPoly k n} (hf : f ≠ 0) (hg : g ≠ 0) :
    0 < assocWidth (φ i) (cutBranch C i (C.block i f g * u)) := by
  rcases le_total (width (φ i) g) (width (φ i) f) with hle | hle
  · exact cutBranch_pos_of_singleCoset_le C φ i hinv hpar hright hs hne hf hg hle
  let z := C.block i 0 1 * u
  let y := monomialY k (C.sqVec i)
  have hyn : y ≠ 0 := monomialY_ne_zero (C.sqVec i)
  have hzy : C.block i (y * g) f * z = C.scalar k y * (C.block i f g * u) := by
    have hze : z = (coxeterTurn C k i).a u := by
      change (C.scalar k 0 + C.scalar k 1 * MonoidAlgebra.of k G (C.a i)) * u =
        MonoidAlgebra.of k G (C.a i) * u
      simp
    have hblk : ∀ (p q : LaurentPoly k n) (v : CoxeterSpace C k),
        C.block i p q * v = p • v + q • (coxeterTurn C k i).a v := fun p q v ↦ by
      change (C.scalar k p + C.scalar k q * MonoidAlgebra.of k G (C.a i)) * v =
        C.scalar k p * v + C.scalar k q * (MonoidAlgebra.of k G (C.a i) * v)
      rw [add_mul, mul_assoc]
    rw [hblk, hze, hblk]
    change (y * g) • (coxeterTurn C k i).a u + f • (coxeterTurn C k i).a ((coxeterTurn C k i).a u) =
      y • (f • u + g • (coxeterTurn C k i).a u)
    rw [(coxeterTurn C k i).a_sq, smul_add, mul_smul, smul_comm f (coxeterTurn C k i).y, add_comm]
    rfl
  have hΔ01 : blockDelta (C.sigma (C.a i)) (C.sqVec i) (0 : LaurentPoly k n) 1 ≠ 0 :=
    (blockDelta_bound hinv hpar 0 one_ne_zero).1
  have hrightz : C.HasRightScalarInv z := C.hasRightScalarInv_block_mul i 0 1 hright hΔ01
  have hlt : width (φ i) f ≤ width (φ i) (y * g) := by
    rw [width_mul (φ i) hyn hg]
    exact hle.trans (le_add_of_nonneg_left (width_nonneg (φ i) hyn))
  have hpos := cutBranch_pos_of_singleCoset_le C φ i hinv hpar hrightz
    (C.isSingleCoset_block_zero hs i 1) hrightz.ne_zero (mul_ne_zero hyn hg) hf hlt
  have hΔfg : blockDelta (C.sigma (C.a i)) (C.sqVec i) f g ≠ 0 :=
    (blockDelta_bound hinv hpar f hg).1
  rw [hzy, cutBranch, cut_scalar_mul C (isBranchPartition_startsWith i)
    (C.hasRightScalarInv_block_mul i f g hright hΔfg) hyn] at hpos
  exact hpos

/-- **Tree-width strict growth**: every two-sided scalar-invertible `u` with peak `(i, m)` either
lies in a single `π.ker`-coset or satisfies
`assocWidth (φ l) (cutBranch k u) < M * assocWidth (φ i) (cutBranch i u)` for `k ≠ i` and `l : ι`. -/
private theorem tree_width_strict_growth
    (hcard : 2 ≤ Fintype.card ι) (hM : 1 ≤ M)
    (hbound : (2 * (Fintype.card ι : ℝ) - 3) * M ≤ lam)
    (hinv : ∀ i v, φ i (C.sigma (C.a i) v) = φ i v)
    (hpar : ∀ i v, φ i (C.sqVec i) ≠ 2 * φ i v)
    (htrans : ∀ i j, i ≠ j → ∃ c : ℝ, lam ≤ |c| ∧
      ∀ v, φ i v + φ i (C.sigma (C.a j) v) = 2 * c * φ j v)
    (hdist : ∀ i j l, i ≠ j → l ≠ i → l ≠ j → ∃ α β : ℝ, |α| + |β| ≤ M ∧
      ∀ v, 2 * φ l v = α * (φ i v + φ i (C.sigma (C.a j) v)) +
        β * (φ i v - φ i (C.sigma (C.a j) v)))
    {u : CoxeterSpace C k} {i : ι} {m : ℕ}
    (hright : C.HasRightScalarInv u) (hleft : C.HasLeftScalarInv u) (hpeak : C.HasPeak u i m) :
    C.IsSingleCoset u ∨
      ∀ k₀ ≠ i, ∀ l : ι,
        assocWidth (φ l) (cutBranch C k₀ u) < M * assocWidth (φ i) (cutBranch C i u) := by
  have hcard_real : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  have hlam1 : 1 ≤ lam := by nlinarith
  have hlam_pos : 0 < lam := by linarith
  have hM_pos : 0 < M := by linarith
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  induction m generalizing u i with
  | zero =>
    left
    refine ⟨1, fun w hw ↦ ?_⟩
    by_contra hne
    have hle := (hpeak.2 w hne).1
    exact hw (eq_one_of_wordLen_eq_zero (Nat.eq_zero_of_le_zero hle))
  | succ m ih =>
    obtain ⟨f, g, hg, hleftz, hrightz, hz_le, ⟨w₁, hw₁_len, hw₁_noti, hw₁_ne⟩⟩ :=
      C.peel_step (hinv i) (hpar i) hleft hright hpeak
    let z : CoxeterSpace C k := C.block i (C.twist (C.a i) f) (-g) * u
    have hΔ_ne : blockDelta (C.sigma (C.a i)) (C.sqVec i) f g ≠ 0 :=
      (blockDelta_bound (hinv i) (hpar i) f hg).1
    have hblk_z : C.block i f g * z =
        C.scalar k (blockDelta (C.sigma (C.a i)) (C.sqVec i) f g) * u := by
      dsimp [z]
      rw [← mul_assoc, C.block_mul_adj]
    have hcut_same : ∀ b : ι, cutBranch C b (C.block i f g * z) = cutBranch C b u := fun b ↦ by
      rw [hblk_z, cutBranch, cutBranch,
        cut_scalar_mul C (isBranchPartition_startsWith b) hright hΔ_ne]
    have hcut_ne : ∀ b ≠ i, cutBranch C b u = cutBranch C b z := fun b hbi ↦ by
      rw [← hcut_same b, cutBranch_block_mul_of_ne C hbi hrightz hΔ_ne]
    -- Apply IH to `z` (if `m = 0`, `z` is single-coset directly; if `m ≥ 1`, find peak `(j, m)`).
    have hz_case : C.IsSingleCoset z ∨
        ∃ j ≠ i, ∀ k₀ ≠ j, ∀ l : ι,
          assocWidth (φ l) (cutBranch C k₀ z) < M * assocWidth (φ j) (cutBranch C j z) := by
      cases m with
      | zero =>
        left
        refine ⟨1, fun w hw ↦ ?_⟩
        by_contra hne
        exact hw (eq_one_of_wordLen_eq_zero (Nat.eq_zero_of_le_zero (hz_le w hne)))
      | succ m' =>
        obtain ⟨j, m_z, hpeakz⟩ := C.exists_hasPeak hleftz
        have hm_eq : m_z = m' + 1 := by
          obtain ⟨w_z, hwz_len, _, hwz_ne⟩ := hpeakz.1
          have h1 : m_z ≤ m' + 1 := hwz_len ▸ hz_le w_z hwz_ne
          have h2 : m' + 1 ≤ m_z := hw₁_len ▸ (hpeakz.2 w₁ hw₁_ne).1
          omega
        subst hm_eq
        have hji : j ≠ i := by
          intro heq; subst heq
          have hs := ((hpeakz.2 w₁ hw₁_ne).2 hw₁_len).resolve_left (Nat.succ_ne_zero m')
          simp [hw₁_noti] at hs
        rcases ih hrightz hleftz hpeakz with hsingle | hstrict
        · exact .inl hsingle
        · exact .inr ⟨j, hji, hstrict⟩
    rcases hz_case with hsingle | ⟨j, hji, hstrict_z⟩
    · by_cases hf0 : f = 0
      · left
        apply C.isSingleCoset_of_scalar_mul hΔ_ne
        rw [← hblk_z, hf0]
        exact C.isSingleCoset_block_zero hsingle i g
      · right
        have hpos := cutBranch_pos_of_singleCoset C φ i (hinv i) (hpar i) hrightz hsingle
          hleftz.ne_zero hf0 hg
        rw [hcut_same i] at hpos
        intro k₀ hk₀ l
        rw [hcut_ne k₀ hk₀, cutBranch,
          cut_eq_one_of_isSingleCoset C (isBranchPartition_startsWith k₀)
            hsingle hleftz.ne_zero, assocWidth_one]
        exact mul_pos hM_pos hpos
    · right
      have hij : i ≠ j := hji.symm
      -- Step 1: Combine width gain and `2 w_i(g) ≤ w_i(Δ)` to get
      -- `2 * w_i(cutComp i z) ≤ w_i(cutBranch i z) + w_i(cutBranch i u)`.
      have hgain := tree_cut_width_gain C i (hinv i) (hpar i) hrightz (f := f) hg
      rw [hcut_same i] at hgain
      have hdelta_ge := (blockDelta_bound (hinv i) (hpar i) f hg).2
      have hgain2 : 2 * assocWidth (φ i) (cutComp C i z) ≤
          assocWidth (φ i) (cutBranch C i z) + assocWidth (φ i) (cutBranch C i u) := by
        linarith
      -- Step 2: Branch submultiplicativity gives
      -- `w_i(cutBranch j z) ≤ w_i(cutComp i z) + ∑_{l ∈ s_rem} w_i(cutBranch l z)`.
      let s_rem : Finset ι := (Finset.univ.erase i).erase j
      have hsub_dvd := cutBranch_dvd_cutComp_prod C hij hrightz
      have hprod_ne : cutComp C i z * ∏ l ∈ s_rem, cutBranch C l z ≠ 0 :=
        mul_ne_zero (cutComp_ne_zero C i hrightz)
          (Finset.prod_ne_zero_iff.mpr fun l _ ↦ cutBranch_ne_zero C l hrightz)
      have hsub_w := assocWidth_le_of_le (φ i) hsub_dvd hprod_ne
      rw [assocWidth_mul (φ i) (cutComp_ne_zero C i hrightz)
            (Finset.prod_ne_zero_iff.mpr fun l _ ↦ cutBranch_ne_zero C l hrightz),
          assocWidth_prod (φ i) s_rem (fun l ↦ cutBranch C l z)
            (fun l _ ↦ cutBranch_ne_zero C l hrightz)] at hsub_w
      -- Step 3: Multiply by `lam` and bound each `k₀ ≠ j` term using IH + transversality.
      have htr_ij : lam * assocWidth (φ j) (cutBranch C j z) ≤
          assocWidth (φ i) (cutBranch C j z) :=
        cutBranch_transverse_le C φ lam htrans hij hrightz
      have hterm_lt : ∀ k₀ ≠ j,
          lam * assocWidth (φ i) (cutBranch C k₀ z) <
            M * assocWidth (φ i) (cutBranch C j z) := fun k₀ hk₀ ↦ by
        have h1 := hstrict_z k₀ hk₀ i
        have h2 : lam * assocWidth (φ i) (cutBranch C k₀ z) <
            lam * (M * assocWidth (φ j) (cutBranch C j z)) :=
          mul_lt_mul_of_pos_left h1 hlam_pos
        have h3 : lam * (M * assocWidth (φ j) (cutBranch C j z)) ≤
            M * assocWidth (φ i) (cutBranch C j z) := by
          have : M * (lam * assocWidth (φ j) (cutBranch C j z)) ≤
              M * assocWidth (φ i) (cutBranch C j z) :=
            mul_le_mul_of_nonneg_left htr_ij (by linarith)
          linarith
        exact h2.trans_le h3
      have hsum_le : ∑ l ∈ s_rem, lam * assocWidth (φ i) (cutBranch C l z) ≤
          (s_rem.card : ℝ) * (M * assocWidth (φ i) (cutBranch C j z)) := by
        calc ∑ l ∈ s_rem, lam * assocWidth (φ i) (cutBranch C l z)
            ≤ ∑ _l ∈ s_rem, (M * assocWidth (φ i) (cutBranch C j z)) :=
              Finset.sum_le_sum fun l hl ↦ (hterm_lt l (Finset.mem_erase.mp hl).1).le
          _ = (s_rem.card : ℝ) * (M * assocWidth (φ i) (cutBranch C j z)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hsrem_card : (s_rem.card : ℝ) = (Fintype.card ι : ℝ) - 2 := by
        have h1 : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
        have h2 : s_rem.card = Fintype.card ι - 2 := by
          dsimp [s_rem]
          rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ]
          omega
        rw [h2, Nat.cast_sub hcard]
        norm_num
      have hstrict_i := hterm_lt i hij
      have hsum_mul : lam * ∑ l ∈ s_rem, assocWidth (φ i) (cutBranch C l z) =
          ∑ l ∈ s_rem, lam * assocWidth (φ i) (cutBranch C l z) := Finset.mul_sum ..
      have hcomb : lam * (2 * assocWidth (φ i) (cutBranch C j z)) ≤
          lam * assocWidth (φ i) (cutBranch C i z) +
          lam * assocWidth (φ i) (cutBranch C i u) +
          2 * (lam * ∑ l ∈ s_rem, assocWidth (φ i) (cutBranch C l z)) := by
        have haux : 2 * assocWidth (φ i) (cutBranch C j z) ≤
            assocWidth (φ i) (cutBranch C i z) + assocWidth (φ i) (cutBranch C i u) +
            2 * ∑ l ∈ s_rem, assocWidth (φ i) (cutBranch C l z) := by linarith
        nlinarith
      have hwij_nn : 0 ≤ assocWidth (φ i) (cutBranch C j z) :=
        assocWidth_nonneg (φ i) (cutBranch_ne_zero C j hrightz)
      have hlam_gt : lam * assocWidth (φ i) (cutBranch C j z) <
          lam * assocWidth (φ i) (cutBranch C i u) := by
        rw [hsum_mul] at hcomb
        rw [hsrem_card] at hsum_le
        have hbd : (2 * (Fintype.card ι : ℝ) - 3) * M * assocWidth (φ i) (cutBranch C j z) ≤
            lam * assocWidth (φ i) (cutBranch C j z) :=
          mul_le_mul_of_nonneg_right hbound hwij_nn
        linarith
      have hgt : assocWidth (φ i) (cutBranch C j z) < assocWidth (φ i) (cutBranch C i u) :=
        lt_of_mul_lt_mul_left hlam_gt hlam_pos.le
      -- Step 4: Conclude for both `k₀ = j` and `k₀ ∉ {i, j}`.
      intro k₀ hk₀ l
      rw [hcut_ne k₀ hk₀]
      by_cases hkj : k₀ = j
      · subst k₀
        have hdist_le := cutBranch_distortion_all_le C φ lam M hM hlam1 htrans hdist hij l hrightz
        have hmul_lt : M * assocWidth (φ i) (cutBranch C j z) <
            M * assocWidth (φ i) (cutBranch C i u) :=
          mul_lt_mul_of_pos_left hgt hM_pos
        exact hdist_le.trans_lt hmul_lt
      · have h1 := hstrict_z k₀ hkj l
        have hwjj_nn : 0 ≤ assocWidth (φ j) (cutBranch C j z) :=
          assocWidth_nonneg (φ j) (cutBranch_ne_zero C j hrightz)
        have h2 : assocWidth (φ j) (cutBranch C j z) ≤ assocWidth (φ i) (cutBranch C j z) := by
          nlinarith
        have h3 : M * assocWidth (φ j) (cutBranch C j z) <
            M * assocWidth (φ i) (cutBranch C i u) :=
          mul_lt_mul_of_pos_left (h2.trans_lt hgt) hM_pos
        exact h1.trans h3

end TreeWidthEngine

/-! ### Theorem A: abstract Tree-Width Criterion -/

/-- **Abstract Tree-Width Criterion for Universal Coxeter Extensions.** -/
theorem hasTrivialUnits_of_treeWidth {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) {n : ℕ} {G : Type u} [Group G]
    (π : G →* UniversalCoxeter ι)
    (e : π.ker ≃* Multiplicative (Fin n → ℤ))
    (a : ι → G) (ha : ∀ i, π (a i) = universalGen i)
    (φ : ι → (Fin n → ℤ) →+ ℝ)
    (lam M : ℝ) (hM : 1 ≤ M) (hbound : (2 * (Fintype.card ι : ℝ) - 3) * M ≤ lam)
    (hinv : ∀ i v, φ i (conjAddEquiv π e (a i) v) = φ i v)
    (hpar : ∀ i v,
      φ i (squareVec π e (a i) (by rw [map_pow, ha i, universalGen_sq])) ≠ 2 * φ i v)
    (htrans : ∀ i j, i ≠ j → ∃ c : ℝ, lam ≤ |c| ∧
      ∀ v, φ i v + φ i (conjAddEquiv π e (a j) v) = 2 * c * φ j v)
    (hdist : ∀ i j l, i ≠ j → l ≠ i → l ≠ j → ∃ α β : ℝ, |α| + |β| ≤ M ∧
      ∀ v, 2 * φ l v = α * (φ i v + φ i (conjAddEquiv π e (a j) v)) +
        β * (φ i v - φ i (conjAddEquiv π e (a j) v))) :
    ∀ (R : Type v) [CommRing R] [IsDomain R], Collision.HasTrivialUnits R G := by
  classical
  let C : CoxeterExt G ι n := ⟨π, e, a, ha⟩
  intro R _ _
  refine Flagship2.hasTrivialUnits_of_fractionRing fun x y hxy hyx ↦ ?_
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hu : IsUnit (x : CoxeterSpace C (FractionRing R)) := ⟨⟨x, y, hxy, hyx⟩, rfl⟩
  have hleft : C.HasLeftScalarInv x := ⟨y, 1, one_ne_zero, by rw [map_one, hyx]⟩
  have hright : C.HasRightScalarInv x := ⟨y, 1, one_ne_zero, by rw [map_one, hxy]⟩
  obtain ⟨i, m, hpeak⟩ := C.exists_hasPeak hleft
  have hsingle : C.IsSingleCoset x := by
    rcases tree_width_strict_growth C φ lam M hcard hM hbound hinv hpar htrans hdist
        hright hleft hpeak with hs | hlt
    · exact hs
    · have hex : ∃ k₀ : ι, k₀ ≠ i := by
        have hlt_card : 1 < Fintype.card ι := by omega
        obtain ⟨a₁, a₂, hne⟩ := Fintype.exists_pair_of_one_lt_card hlt_card
        by_cases ha1 : a₁ = i
        · exact ⟨a₂, fun h ↦ hne (ha1.trans h.symm)⟩
        · exact ⟨a₁, ha1⟩
      obtain ⟨k₀, hk₀⟩ := hex
      have hbad := hlt k₀ hk₀ i
      rw [cutBranch, cutBranch,
        cut_eq_one_of_isUnit C (isBranchPartition_startsWith k₀) hu,
        cut_eq_one_of_isUnit C (isBranchPartition_startsWith i) hu,
        assocWidth_one, mul_zero] at hbad
      exact (lt_irrefl _ hbad).elim
  exact C.monomial_of_isSingleCoset hsingle hxy

/-! ### Automatic torsion-freeness from parity protection -/

/-- Any extension `1 → ℤⁿ → G → UniversalCoxeter ι → 1` with reflection lifts `a : ι → G` and
invariant real forms `φ_i` satisfying parity protection `φ_i(y_i) ∉ 2 φ_i(ℤⁿ)` is torsion-free. -/
theorem isMulTorsionFree_of_parity {ι : Type*} {n : ℕ} {G : Type u} [Group G]
    (π : G →* UniversalCoxeter ι)
    (e : π.ker ≃* Multiplicative (Fin n → ℤ))
    (a : ι → G) (ha : ∀ i, π (a i) = universalGen i)
    (φ : ι → (Fin n → ℤ) →+ ℝ)
    (hinv : ∀ i v, φ i (conjAddEquiv π e (a i) v) = φ i v)
    (hpar : ∀ i v,
      φ i (squareVec π e (a i) (by rw [map_pow, ha i, universalGen_sq])) ≠ 2 * φ i v) :
    IsMulTorsionFree G := by
  classical
  let C : CoxeterExt G ι n := ⟨π, e, a, ha⟩
  -- First note that `π.ker ≃* Multiplicative (Fin n → ℤ)` is torsion-free.
  have hker_tf : ∀ (g : G) (m : ℕ), π g = 1 → 0 < m → g ^ m = 1 → g = 1 := by
    intro g m hπ hm hpow
    let v : Fin n → ℤ := Multiplicative.toAdd (e ⟨g, hπ⟩)
    have hmv : (m : ℤ) • v = 0 := by
      have h1 : (⟨g, hπ⟩ : π.ker) ^ m = 1 := Subtype.ext hpow
      have h2 := congrArg (fun x ↦ Multiplicative.toAdd (e x)) h1
      rw [map_pow, toAdd_pow, map_one, toAdd_one] at h2
      simpa [v] using h2
    have hv0 : v = 0 := by
      ext j
      have hj := congrFun hmv j
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
      exact (mul_eq_zero.mp hj).resolve_left (by omega)
    have he1 : (⟨g, hπ⟩ : π.ker) = 1 := by
      apply e.injective
      apply Multiplicative.toAdd.injective
      simpa [v] using hv0
    exact congrArg Subtype.val he1
  refine ⟨fun {m} hm {g₁ g₂} hcomm hpow_eq ↦ ?_⟩
  let g : G := g₁ * g₂⁻¹
  have hg_pow : g ^ m = 1 := by
    have hcomm' : Commute g₁ g₂⁻¹ := hcomm.inv_right
    rw [hcomm'.mul_pow, hpow_eq, inv_pow, mul_inv_cancel]
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  have hg_eq1 : g = 1 := by
    by_cases hπ1 : π g = 1
    · exact hker_tf g m hπ1 hm_pos hg_pow
    · -- `π g ≠ 1` has finite order in `UniversalCoxeter ι`, so it is conjugate to some `s_i`.
      have hπ_pow : (π g) ^ m = 1 := by rw [← map_pow, hg_pow, map_one]
      obtain ⟨h_w, i, hconj⟩ := exists_conj_universalGen_of_pow_eq_one hπ1 hm_pos hπ_pow
      let h : G := C.lift h_w
      let g' : G := h * g * h⁻¹
      have hπg' : π g' = universalGen i := by
        dsimp [g', h]
        rw [map_mul, map_mul, map_inv, C.proj_lift, hconj]
      have hg'_pow : g' ^ m = 1 := by
        dsimp [g']
        rw [conj_pow, hg_pow, mul_one, mul_inv_cancel]
      have hg'2_ker : π (g' ^ 2) = 1 := by
        rw [map_pow, hπg', universalGen_sq]
      have hg'2_pow : (g' ^ 2) ^ m = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hg'_pow, one_pow]
      have hg'2 : g' ^ 2 = 1 := hker_tf (g' ^ 2) m hg'2_ker hm_pos hg'2_pow
      -- Write `g' = C.lat v * a i`; then `g'^2 = 1` gives `v + σ_i(v) + y_i = 0`, contradicting
      -- `hpar`.
      have hv_ker : g' * (a i)⁻¹ ∈ π.ker := by
        change π (g' * (a i)⁻¹) = 1
        rw [map_mul, map_inv, hπg', ha i, mul_inv_cancel]
      let v : Fin n → ℤ := Multiplicative.toAdd (e ⟨g' * (a i)⁻¹, hv_ker⟩)
      have hg'_eq : g' = C.lat v * a i := by
        have hl : C.lat v = g' * (a i)⁻¹ := by
          unfold CoxeterExt.lat v
          dsimp only [C]
          simp only [ofAdd_toAdd, MulEquiv.symm_apply_apply]
        rw [hl, inv_mul_cancel_right]
      have hsq_lat : C.lat (v + C.sigma (a i) v + C.sqVec i) = 1 := by
        rw [C.lat_add, C.lat_add, C.lat_sqVec]
        calc C.lat v * C.lat (C.sigma (a i) v) * (a i * a i)
            = C.lat v * (C.lat (C.sigma (a i) v) * a i) * a i := by group
          _ = C.lat v * (a i * C.lat v) * a i := by rw [← C.mul_lat]
          _ = (C.lat v * a i) * (C.lat v * a i) := by group
          _ = g' ^ 2 := by rw [← hg'_eq, sq]
          _ = 1 := hg'2
      have hsum0 : v + C.sigma (a i) v + C.sqVec i = 0 :=
        C.lat_injective (hsq_lat.trans C.lat_zero.symm)
      have hφ0 := congrArg (φ i) hsum0
      rw [map_add, map_add, map_zero] at hφ0
      change φ i v + φ i (conjAddEquiv π e (a i) v) +
        φ i (squareVec π e (a i) (by rw [map_pow, ha i, universalGen_sq])) = 0 at hφ0
      rw [hinv i v] at hφ0
      exact (hpar i (-v) (by rw [map_neg]; linarith)).elim
  exact mul_inv_eq_one.mp hg_eq1

/-! ### Theorem B: higher-rank real dihedral criterion -/

/-- **Higher-Rank Real Dihedral Criterion.** -/
theorem hasTrivialUnits_of_dihedralRealWidth {n : ℕ} {G : Type u} [Group G]
    (π : G →* DihedralGroup 0)
    (e : π.ker ≃* Multiplicative (Fin n → ℤ))
    (a_s a_t : G) (hs : π a_s = DihedralGroup.sr 0) (ht : π a_t = DihedralGroup.sr 1)
    (φ_s φ_t : (Fin n → ℤ) →+ ℝ)
    (c_st c_ts : ℝ) (hprod : 1 ≤ |c_st * c_ts|)
    (hinv_s : ∀ v, φ_s (conjAddEquiv π e a_s v) = φ_s v)
    (hinv_t : ∀ v, φ_t (conjAddEquiv π e a_t v) = φ_t v)
    (hpar_s : ∀ v,
      φ_s (squareVec π e a_s (by rw [map_pow, hs, sq]; rfl)) ≠ 2 * φ_s v)
    (hpar_t : ∀ v,
      φ_t (squareVec π e a_t (by rw [map_pow, ht, sq]; rfl)) ≠ 2 * φ_t v)
    (hcross_s : ∀ v, φ_t v + φ_t (conjAddEquiv π e a_s v) = 2 * c_ts * φ_s v)
    (hcross_t : ∀ v, φ_s v + φ_s (conjAddEquiv π e a_t v) = 2 * c_st * φ_t v) :
    ∀ (R : Type v) [CommRing R] [IsDomain R], Collision.HasTrivialUnits R G := by
  let iso := dihedralEquivUniversalCoxeter
  let π' : G →* UniversalCoxeter (Fin 2) := iso.toMonoidHom.comp π
  have hker_eq : ∀ g : G, g ∈ π'.ker ↔ g ∈ π.ker := fun g ↦ by
    change iso (π g) = 1 ↔ π g = 1
    exact map_eq_one_iff iso iso.injective
  let e' : π'.ker ≃* Multiplicative (Fin n → ℤ) :=
    (MulEquiv.subgroupCongr (Subgroup.ext hker_eq)).trans e
  have hconj_eq : ∀ g v, conjAddEquiv π' e' g v = conjAddEquiv π e g v := fun g v ↦ rfl
  let a : Fin 2 → G
    | 0 => a_s
    | 1 => a_t
  have ha : ∀ i : Fin 2, π' (a i) = universalGen i := fun i ↦ by
    fin_cases i
    · change iso (π a_s) = universalGen 0; rw [hs]; exact dihedralEquivUniversalCoxeter_sr0
    · change iso (π a_t) = universalGen 1; rw [ht]; exact dihedralEquivUniversalCoxeter_sr1
  have habs_mul : 1 ≤ |c_st| * |c_ts| := by rwa [← abs_mul]
  have hst_pos : 0 < |c_st| := by
    by_contra h
    have h0 : |c_st| = 0 := le_antisymm (le_of_not_gt h) (abs_nonneg _)
    rw [h0, zero_mul] at habs_mul; linarith
  have hts_pos : 0 < |c_ts| := by
    by_contra h
    have h0 : |c_ts| = 0 := le_antisymm (le_of_not_gt h) (abs_nonneg _)
    rw [h0, mul_zero] at habs_mul; linarith
  let α_s : ℝ := Real.sqrt |c_ts|
  let α_t : ℝ := Real.sqrt |c_st|
  have hαs_pos : 0 < α_s := Real.sqrt_pos.mpr hts_pos
  have hαt_pos : 0 < α_t := Real.sqrt_pos.mpr hst_pos
  let scaleForm (r : ℝ) (f : (Fin n → ℤ) →+ ℝ) : (Fin n → ℤ) →+ ℝ :=
    { toFun := fun v ↦ r * f v
      map_zero' := by simp
      map_add' := fun u v ↦ by rw [map_add, mul_add] }
  let φ : Fin 2 → (Fin n → ℤ) →+ ℝ
    | 0 => scaleForm α_s φ_s
    | 1 => scaleForm α_t φ_t
  refine hasTrivialUnits_of_treeWidth (ι := Fin 2) (by decide) π' e' a ha φ 1 1 le_rfl
    (by norm_num) ?_ ?_ ?_ ?_
  · intro i v
    fin_cases i
    · change α_s * φ_s (conjAddEquiv π' e' a_s v) = α_s * φ_s v
      rw [hconj_eq, hinv_s]
    · change α_t * φ_t (conjAddEquiv π' e' a_t v) = α_t * φ_t v
      rw [hconj_eq, hinv_t]
  · intro i v
    fin_cases i
    · change α_s * φ_s (squareVec π' e' a_s _) ≠ 2 * (α_s * φ_s v)
      intro heq
      have hsq : squareVec π' e' a_s (by rw [map_pow, ha 0, universalGen_sq]) =
          squareVec π e a_s (by rw [map_pow, hs, sq]; rfl) := rfl
      rw [hsq] at heq
      exact hpar_s v (mul_left_cancel₀ hαs_pos.ne' (by linarith))
    · change α_t * φ_t (squareVec π' e' a_t _) ≠ 2 * (α_t * φ_t v)
      intro heq
      have hsq : squareVec π' e' a_t (by rw [map_pow, ha 1, universalGen_sq]) =
          squareVec π e a_t (by rw [map_pow, ht, sq]; rfl) := rfl
      rw [hsq] at heq
      exact hpar_t v (mul_left_cancel₀ hαt_pos.ne' (by linarith))
  · intro i j hij
    have hsqrt_ge : 1 ≤ α_s * α_t := by
      dsimp [α_s, α_t]
      rw [← Real.sqrt_mul (abs_nonneg _), mul_comm]
      exact Real.one_le_sqrt.mpr habs_mul
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · refine ⟨c_st * α_s / α_t, ?_, fun v ↦ ?_⟩
      · rw [abs_div, abs_mul, abs_of_pos hαs_pos, abs_of_pos hαt_pos,
          le_div_iff₀ hαt_pos, one_mul]
        have hsq : α_t * α_t = |c_st| := Real.mul_self_sqrt (abs_nonneg _)
        have h1 : α_t ≤ α_s * (α_t * α_t) := by nlinarith
        nlinarith
      · change α_s * φ_s v + α_s * φ_s (conjAddEquiv π' e' a_t v) =
          2 * (c_st * α_s / α_t) * (α_t * φ_t v)
        rw [hconj_eq, ← mul_add, hcross_t]
        field_simp [hαt_pos.ne']
    · refine ⟨c_ts * α_t / α_s, ?_, fun v ↦ ?_⟩
      · rw [abs_div, abs_mul, abs_of_pos hαt_pos, abs_of_pos hαs_pos,
          le_div_iff₀ hαs_pos, one_mul]
        have hsq : α_s * α_s = |c_ts| := Real.mul_self_sqrt (abs_nonneg _)
        have h1 : α_s ≤ α_t * (α_s * α_s) := by nlinarith
        nlinarith
      · change α_t * φ_t v + α_t * φ_t (conjAddEquiv π' e' a_s v) =
          2 * (c_ts * α_t / α_s) * (α_s * φ_s v)
        rw [hconj_eq, ← mul_add, hcross_s]
        field_simp [hαs_pos.ne']
    · exact (hij rfl).elim
  · intro i j l hij hli hlj
    fin_cases i <;> fin_cases j <;> fin_cases l <;> contradiction

end UnitGen.Proofs
