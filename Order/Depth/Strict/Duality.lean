/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Depth.Strict.Statement

import Order.Depth.Inv.Basic
import Order.Depth.Inv.Obstacles
import Order.Hyperbolic3.PeakFree.Game
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exact combinatorial duality for `pairingDepth` and `IsPeakFree`: Theorems 1 and 2

This file proves Part 1 of `DepthStrict`:

* Theorem 1 (`pairingDepth_le_iff_no_isDepthObstacle`): exact converse to `DepthInv` Theorem 11
  for countable groups: `HasPairingDepth G k` and `pairingDepth G ≤ k` are each equivalent to
  `NoOrderTwo G ∧ ∀ A : Finset G, ¬ IsDepthObstacle k A`.
* Theorem 2 (`uniqueProds_iff_exists_isPeakFree`): exact converse to `UPMech` Theorem 1 for
  countable groups: `UniqueProds G` is equivalent to `NoOrderTwo G` together with the existence
  of an unbounded peak-free separating pairing `IsPeakFree P`.
-/

@[expose] public section

universe u

namespace DepthStrict.Duality

open Finset UPMech UPMech.Game DepthInv DepthInv.Basic DepthInv.Obstacles

/-! ### Part 1: Set-valued mate trees, finite support, and Theorem 1 -/

/-- Set-valued version of `DepthInv.HasMateTree` inside an arbitrary ambient subset `I : Set G`. -/
private def HasMateTreeSet {G : Type u} [Group G] [DecidableEq G] (I : Set G) (a : G) :
    ℕ → Finset G → Finset G → Prop
  | 0, S, T => ∀ s ∈ S, ∀ t ∈ T, s⁻¹ * t * a ∈ I
  | k + 1, S, T =>
      (∀ s ∈ S, ∀ t ∈ T, s⁻¹ * t * a ∈ I) ∧
      ∀ x ∈ S, ∀ y ∈ T, ∃ h : G, h ≠ 1 ∧
        HasMateTreeSet I a k (insert (h * x) S) (insert (h * y) T)

/-- `HasMateTree` is monotone in the ambient finset `A`. -/
private lemma hasMateTree_mono {G : Type u} [Group G] [DecidableEq G]
    {A B : Finset G} (hAB : A ⊆ B) {a : G} :
    ∀ {k : ℕ} {S T : Finset G}, HasMateTree A a k S T → HasMateTree B a k S T
  | 0, _, _, h => fun s hs t ht ↦ hAB (h s hs t ht)
  | _ + 1, _, _, ⟨h0, hstep⟩ =>
      ⟨fun s hs t ht ↦ hAB (h0 s hs t ht), fun x hx y hy ↦
        let ⟨h, hh, hsub⟩ := hstep x hx y hy
        ⟨h, hh, hasMateTree_mono hAB hsub⟩⟩

/-- Every `HasMateTreeSet` inside an arbitrary ambient set `I` is witnessed by a finite subset
`A ⊆ I`. -/
private lemma exists_finset_hasMateTree_of_set {G : Type u} [Group G] [DecidableEq G]
    {I : Set G} {a : G} :
    ∀ {k : ℕ} {S T : Finset G}, HasMateTreeSet I a k S T →
      ∃ A : Finset G, (∀ x ∈ A, x ∈ I) ∧ HasMateTree A a k S T
  | 0, S, T, h => by
    let A : Finset G := (S ×ˢ T).image fun p ↦ p.1⁻¹ * p.2 * a
    refine ⟨A, ?_, ?_⟩
    · intro x hx
      obtain ⟨⟨s, t⟩, hst, rfl⟩ := mem_image.mp hx
      obtain ⟨hs, ht⟩ := mem_product.mp hst
      exact h s hs t ht
    · intro s hs t ht
      exact mem_image.mpr ⟨(s, t), mem_product.mpr ⟨hs, ht⟩, rfl⟩
  | k + 1, S, T, ⟨h0, hstep⟩ => by
    have hbranch : ∀ p : G × G, p ∈ S ×ˢ T →
        ∃ (h : G) (B : Finset G), h ≠ 1 ∧ (∀ x ∈ B, x ∈ I) ∧
          HasMateTree B a k (insert (h * p.1) S) (insert (h * p.2) T) := by
      rintro ⟨x, y⟩ hxy
      obtain ⟨hx, hy⟩ := mem_product.mp hxy
      obtain ⟨h, hh, hsub⟩ := hstep x hx y hy
      obtain ⟨B, hBI, hBtree⟩ := exists_finset_hasMateTree_of_set hsub
      exact ⟨h, B, hh, hBI, hBtree⟩
    let A₀ : Finset G := (S ×ˢ T).image fun p ↦ p.1⁻¹ * p.2 * a
    let A : Finset G := A₀ ∪ (S ×ˢ T).attach.biUnion fun p ↦ (hbranch p.1 p.2).choose_spec.choose
    refine ⟨A, ?_, ?_, ?_⟩
    · intro x hx
      rcases mem_union.mp hx with hx₀ | hxB
      · obtain ⟨⟨s, t⟩, hst, rfl⟩ := mem_image.mp hx₀
        obtain ⟨hs, ht⟩ := mem_product.mp hst
        exact h0 s hs t ht
      · obtain ⟨p, -, hxp⟩ := mem_biUnion.mp hxB
        exact (hbranch p.1 p.2).choose_spec.choose_spec.2.1 x hxp
    · intro s hs t ht
      exact mem_union_left _ (mem_image.mpr ⟨(s, t), mem_product.mpr ⟨hs, ht⟩, rfl⟩)
    · intro x hx y hy
      have hxy : (x, y) ∈ S ×ˢ T := mem_product.mpr ⟨hx, hy⟩
      let h := (hbranch (x, y) hxy).choose
      let B := (hbranch (x, y) hxy).choose_spec.choose
      have hspec := (hbranch (x, y) hxy).choose_spec.choose_spec
      have hBA : B ⊆ A := by
        intro z hz
        exact mem_union_right _ (mem_biUnion.mpr ⟨⟨(x, y), hxy⟩, mem_attach _ _, hz⟩)
      exact ⟨h, hspec.1, hasMateTree_mono hBA hspec.2.2⟩

/-- Finite peeling: if `G` contains no depth-`k` obstacle, then every finite subset `F ⊆ G` admits
a ranking `r : G → ℕ` injective on `F` whose maximum on any subset `A ⊆ F` admits no depth-`k`
mate tree inside `A`. -/
private lemma exists_obstacleFree_rank {G : Type u} [Group G] [DecidableEq G] (k : ℕ)
    (hno : ∀ A : Finset G, ¬ IsDepthObstacle k A) :
    ∀ F : Finset G, ∃ r : G → ℕ,
      (∀ x ∈ F, ∀ y ∈ F, x ≠ y → r x ≠ r y) ∧
      (∀ A : Finset G, A ⊆ F → ∀ a ∈ A, (∀ b ∈ A, r b ≤ r a) →
        ∀ g : G, g ≠ 1 → ¬ HasMateTree A a k {1, g} {1, g}) := by
  intro F
  induction hcard : F.card using Nat.strong_induction_on generalizing F with
  | h n ih =>
    rcases F.eq_empty_or_nonempty with rfl | hFne
    · refine ⟨fun _ ↦ 0, by simp, fun A hA a ha _ ↦ ?_⟩
      exact (notMem_empty a (hA ha)).elim
    · have hnotobs : ¬ IsDepthObstacle k F := hno F
      have hm_ex : ∃ m ∈ F, ∀ g : G, g ≠ 1 → ¬ HasMateTree F m k {1, g} {1, g} := by
        by_contra hhall
        push Not at hhall
        exact hnotobs ⟨hFne, fun a ha ↦ by
          convert hhall a ha⟩
      obtain ⟨m, hmF, hmfree⟩ := hm_ex
      let F' : Finset G := F.erase m
      have hcard' : F'.card < n := by
        rw [← hcard]
        exact card_erase_lt_of_mem hmF
      obtain ⟨r', hinj', hfree'⟩ := ih F'.card hcard' F' rfl
      let M : ℕ := F'.sup r' + 1
      let r : G → ℕ := fun x ↦ if x = m then M else r' x
      have hr_lt : ∀ x ∈ F', r' x < M := fun x hx ↦
        Nat.lt_succ_of_le (le_sup (f := r') hx)
      refine ⟨r, ?_, ?_⟩
      · intro x hx y hy hne
        by_cases hxm : x = m
        · subst hxm
          have hy' : y ∈ F' := mem_erase.mpr ⟨hne.symm, hy⟩
          dsimp only [r]
          simp only [↓reduceIte, hne.symm]
          exact (hr_lt y hy').ne'
        · by_cases hym : y = m
          · subst hym
            have hx' : x ∈ F' := mem_erase.mpr ⟨hxm, hx⟩
            dsimp only [r]
            simp only [hxm, ↓reduceIte]
            exact (hr_lt x hx').ne
          · dsimp only [r]
            simp only [hxm, hym, ↓reduceIte]
            exact hinj' x (mem_erase.mpr ⟨hxm, hx⟩) y (mem_erase.mpr ⟨hym, hy⟩) hne
      · intro A hAF a ha hmax g hg htree
        by_cases hmA : m ∈ A
        · have ham : a = m := by
            by_contra hne
            have ha' : a ∈ F' := mem_erase.mpr ⟨hne, hAF ha⟩
            have hle : M ≤ r' a := by
              have h1 := hmax m hmA
              dsimp only [r] at h1
              simpa [hne] using h1
            exact (hr_lt a ha').not_ge hle
          subst ham
          exact hmfree g hg (hasMateTree_mono hAF htree)
        · have hAF' : A ⊆ F' := fun x hx ↦
            mem_erase.mpr ⟨fun hxm ↦ hmA (hxm ▸ hx), hAF hx⟩
          refine hfree' A hAF' a ha (fun b hb ↦ ?_) g hg htree
          have hbm : b ≠ m := fun h ↦ hmA (h ▸ hb)
          have ham : a ≠ m := fun h ↦ hmA (h ▸ ha)
          have h1 := hmax b hb
          dsimp only [r] at h1
          simpa [hbm, ham] using h1

/-- Ultrafilter compactness: if `G` contains no depth-`k` obstacle, then `G` admits a strict total
order `lt` such that no element `a ∈ G` admits a depth-`k` mate tree inside its initial segment
`{b | b = a ∨ lt b a}`. -/
private lemma exists_obstacleFree_order {G : Type u} [Group G] [DecidableEq G] (k : ℕ)
    (hno : ∀ A : Finset G, ¬ IsDepthObstacle k A) :
    ∃ lt : G → G → Prop,
      (∀ x, ¬ lt x x) ∧
      (∀ x y z, lt x y → lt y z → lt x z) ∧
      (∀ x y, x ≠ y → lt x y ∨ lt y x) ∧
      (∀ a g : G, g ≠ 1 → ¬ HasMateTreeSet {b : G | b = a ∨ lt b a} a k {1, g} {1, g}) := by
  have hrank := exists_obstacleFree_rank k hno
  let rF (F : Finset G) : G → ℕ := (hrank F).choose
  have hrF_inj (F : Finset G) : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → rF F x ≠ rF F y :=
    (hrank F).choose_spec.1
  have hrF_free (F : Finset G) :
      ∀ A : Finset G, A ⊆ F → ∀ a ∈ A, (∀ b ∈ A, rF F b ≤ rF F a) →
        ∀ g : G, g ≠ 1 → ¬ HasMateTree A a k {1, g} {1, g} :=
    (hrank F).choose_spec.2
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (Filter.atTop : Filter (Finset G))
  let lt : G → G → Prop := fun x y ↦ {F : Finset G | rF F x < rF F y} ∈ U
  refine ⟨lt, ?_, ?_, ?_, ?_⟩
  · intro x hx
    dsimp only [lt] at hx
    have hempty : ({F : Finset G | rF F x < rF F x} : Set (Finset G)) = ∅ := by
      ext F; simp
    rw [hempty] at hx
    exact U.empty_notMem hx
  · intro x y z hxy hyz
    have hinter : {F : Finset G | rF F x < rF F y} ∩ {F : Finset G | rF F y < rF F z} ∈ U :=
      Filter.inter_mem hxy hyz
    refine Filter.mem_of_superset hinter fun F hF ↦ ?_
    exact lt_trans (Set.mem_ofPred_eq.mp hF.1) (Set.mem_ofPred_eq.mp hF.2)
  · intro x y hne
    have hsup : {F : Finset G | ({x, y} : Finset G) ⊆ F} ∈ U :=
      hU (Filter.mem_atTop {x, y})
    have hunion : {F : Finset G | rF F x < rF F y} ∪ {F : Finset G | rF F y < rF F x} ∈ U := by
      refine Filter.mem_of_superset hsup fun F hF ↦ ?_
      have hneq : rF F x ≠ rF F y :=
        hrF_inj F x (hF (by simp)) y (hF (by simp)) hne
      exact lt_or_gt_of_ne hneq
    exact Ultrafilter.union_mem_iff.mp hunion
  · intro a g hg hset
    obtain ⟨A, hAI, hAtree⟩ := exists_finset_hasMateTree_of_set hset
    have haA : a ∈ A := by
      have hmem : ∀ s ∈ ({1, g} : Finset G), ∀ t ∈ ({1, g} : Finset G), s⁻¹ * t * a ∈ A := by
        cases k with
        | zero => exact hAtree
        | succ _ => exact hAtree.1
      simpa using hmem 1 (by simp) 1 (by simp)
    have hsup : {F : Finset G | A ⊆ F} ∈ U := hU (Filter.mem_atTop A)
    have hlt_all : {F : Finset G | ∀ b ∈ A.erase a, rF F b < rF F a} ∈ U := by
      have hbi : (⋂ b ∈ A.erase a, {F : Finset G | rF F b < rF F a}) ∈ U := by
        refine (Filter.biInter_finset_mem (A.erase a)).mpr fun b hb ↦ ?_
        obtain ⟨hbne, hbA⟩ := mem_erase.mp hb
        rcases hAI b hbA with rfl | hlt
        · exact (hbne rfl).elim
        · exact hlt
      refine Filter.mem_of_superset hbi fun F hF b hb ↦ ?_
      have := Set.mem_iInter₂.mp hF b hb
      exact Set.mem_ofPred_eq.mp this
    obtain ⟨F, hAF, hltF⟩ := U.nonempty_of_mem (Filter.inter_mem hsup hlt_all)
    refine hrF_free F A hAF a haA (fun b hb ↦ ?_) g hg hAtree
    by_cases hba : b = a
    · rw [hba]
    · exact (hltF b (mem_erase.mpr ⟨hba, hb⟩)).le

/-- A countable type with a strict total order admits a strictly monotone positive real function. -/
private lemma exists_pos_strictMono_of_countable {H : Type*} [Countable H]
    (lt : H → H → Prop)
    (hirr : ∀ x, ¬ lt x x)
    (htrans : ∀ x y z, lt x y → lt y z → lt x z) :
    ∃ f : H → ℝ, (∀ x, 0 < f x) ∧ ∀ x y, lt x y → f x < f y := by
  classical
  obtain ⟨e, he⟩ := exists_injective_nat H
  let w : H → ℝ := fun y ↦ (1 / 2 : ℝ) ^ (e y + 1)
  have hw_pos : ∀ y, 0 < w y := fun y ↦ by positivity
  have hw_sum : Summable w := by
    have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) := by
      have h0 : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      exact (summable_nat_add_iff 1).mpr h0
    exact hgeom.comp_injective he
  let f : H → ℝ := fun x ↦ 1 + ∑' y : H, if lt y x then w y else 0
  have hsumm : ∀ x : H, Summable (fun y : H ↦ if lt y x then w y else 0) := fun x ↦
    Summable.of_nonneg_of_le (fun y ↦ by split_ifs <;> [exact (hw_pos y).le; exact le_rfl])
      (fun y ↦ by split_ifs <;> [exact le_rfl; exact (hw_pos y).le]) hw_sum
  refine ⟨f, fun x ↦ ?_, fun x z hxz ↦ ?_⟩
  · have hnn : 0 ≤ ∑' y : H, if lt y x then w y else 0 :=
      tsum_nonneg fun y ↦ by split_ifs <;> [exact (hw_pos y).le; exact le_rfl]
    dsimp only [f]
    linarith
  · dsimp only [f]
    suffices hlt : (∑' y : H, if lt y x then w y else 0) <
        ∑' y : H, if lt y z then w y else 0 by linarith
    refine (hsumm x).tsum_lt_tsum (i := x) (fun y ↦ ?_) ?_ (hsumm z)
    · by_cases hyx : lt y x
      · simp only [hyx, htrans y x z hyx hxz, ↓reduceIte, le_rfl]
      · simp only [hyx, ↓reduceIte]
        split_ifs
        · exact (hw_pos y).le
        · exact le_rfl
    · simp only [hirr x, hxz, ↓reduceIte]
      exact hw_pos x

/-- **Theorem 1 (Exact combinatorial duality for `pairingDepth`)**: for every countable group `G`
and every `k : ℕ`, having intrinsic certification depth at most `k` is equivalent to having no
element of order `2` and containing no finite `IsDepthObstacle k`. -/
theorem pairingDepth_le_iff_no_isDepthObstacle (G : Type u) [Group G] [Countable G] (k : ℕ) :
    (HasPairingDepth G k ↔ NoOrderTwo G ∧ ∀ A : Finset G, ¬ IsDepthObstacle k A) ∧
    (pairingDepth G ≤ (k : ℕ∞) ↔ NoOrderTwo G ∧ ∀ A : Finset G, ¬ IsDepthObstacle k A) := by
  let _ : DecidableEq G := Classical.decEq G
  have hhas : HasPairingDepth G k ↔ NoOrderTwo G ∧ ∀ A : Finset G, ¬ IsDepthObstacle k A := by
    constructor
    · intro hk
      refine ⟨hk.1, fun A hobs ↦ ?_⟩
      have hgt : (k : ℕ∞) < pairingDepth G :=
        (DepthInv.Obstacles.pairingDepth_gt_of_isDepthObstacle (G := G)).2.2.2 k A hobs
      have hle : pairingDepth G ≤ (k : ℕ∞) := (pairingDepth_le_coe_iff k).mpr hk
      exact hgt.not_ge hle
    · rintro ⟨h2, hno⟩
      obtain ⟨lt, hirr, htrans, htri, hfree⟩ := exists_obstacleFree_order k hno
      obtain ⟨f, hfpos, hfmono⟩ := exists_pos_strictMono_of_countable lt hirr htrans
      let P : SeparatingPairing G G :=
        { act := fun g x ↦ g * x
          act_one := fun x ↦ one_mul x
          act_mul := fun g h x ↦ mul_assoc g h x
          ω := fun x y ↦ ((f (x⁻¹ * y) : ℝ) : ℂ)
          ω_inv := fun g u v ↦ by simp [mul_assoc]
          separates := fun _ ↦ by
            refine ⟨1, 1, fun g _ h _ hne heq ↦ ?_⟩
            have hfeq : f g = f h := by simpa using Complex.ofReal_injective heq
            rcases htri g h hne with hlt | hlt
            · exact (hfmono g h hlt).ne hfeq
            · exact (hfmono h g hlt).ne' hfeq }
      have hnorm : ∀ x y : G, ‖P.ω x y‖ = f (x⁻¹ * y) := fun x y ↦ by
        change ‖((f (x⁻¹ * y) : ℝ) : ℂ)‖ = f (x⁻¹ * y)
        rw [Complex.norm_real, Real.norm_of_nonneg (hfpos _).le]
      -- Bridge: failure of `HasMateTreeSet` in the initial segment `{b ≤ p⁻¹ * q}` produces
      -- `PeakClosedDepth P p q`.
      have hclose : ∀ (p q : G) (n : ℕ) (S T : Finset G),
          ¬ HasMateTreeSet {b : G | b = p⁻¹ * q ∨ lt b (p⁻¹ * q)} (p⁻¹ * q) n
            (S.image fun s ↦ p⁻¹ * s * p) (T.image fun t ↦ p⁻¹ * t * p) →
          PeakClosedDepth P p q n S T := by
        intro p q n
        induction n with
        | zero =>
          intro S T hnot
          change ¬ (∀ s' ∈ S.image (fun s ↦ p⁻¹ * s * p),
            ∀ t' ∈ T.image (fun t ↦ p⁻¹ * t * p),
            s'⁻¹ * t' * (p⁻¹ * q) ∈ {b : G | b = p⁻¹ * q ∨ lt b (p⁻¹ * q)}) at hnot
          push Not at hnot
          obtain ⟨s', hs', t', ht', hnotmem⟩ := hnot
          obtain ⟨s, hs, rfl⟩ := mem_image.mp hs'
          obtain ⟨t, ht, rfl⟩ := mem_image.mp ht'
          have hcalc : (p⁻¹ * s * p)⁻¹ * (p⁻¹ * t * p) * (p⁻¹ * q) = (s * p)⁻¹ * (t * q) := by
            simp [mul_assoc]
          rw [hcalc] at hnotmem
          simp only [Set.mem_ofPred_eq, not_or] at hnotmem
          have hlt : lt (p⁻¹ * q) ((s * p)⁻¹ * (t * q)) :=
            (htri _ _ (Ne.symm hnotmem.1)).resolve_right hnotmem.2
          refine PeakClosedDepth.prune s t hs ht ?_
          change ‖P.ω p q‖ < ‖P.ω (s * p) (t * q)‖
          rw [hnorm, hnorm]
          exact hfmono _ _ hlt
        | succ n ih =>
          intro S T hnot
          by_cases hall : ∀ s' ∈ S.image (fun s ↦ p⁻¹ * s * p),
              ∀ t' ∈ T.image (fun t ↦ p⁻¹ * t * p),
              s'⁻¹ * t' * (p⁻¹ * q) ∈ {b : G | b = p⁻¹ * q ∨ lt b (p⁻¹ * q)}
          · have hstep_not : ¬ ∀ x' ∈ S.image (fun s ↦ p⁻¹ * s * p),
                ∀ y' ∈ T.image (fun t ↦ p⁻¹ * t * p),
                ∃ h' : G, h' ≠ 1 ∧
                  HasMateTreeSet {b : G | b = p⁻¹ * q ∨ lt b (p⁻¹ * q)} (p⁻¹ * q) n
                    (insert (h' * x') (S.image fun s ↦ p⁻¹ * s * p))
                    (insert (h' * y') (T.image fun t ↦ p⁻¹ * t * p)) :=
              fun hstep ↦ hnot ⟨hall, hstep⟩
            push Not at hstep_not
            obtain ⟨x', hx', y', hy', hforall⟩ := hstep_not
            obtain ⟨x, hx, rfl⟩ := mem_image.mp hx'
            obtain ⟨y, hy, rfl⟩ := mem_image.mp hy'
            refine PeakClosedDepth.branch x y hx hy fun h hh _ _ ↦ ?_
            have hh' : p⁻¹ * h * p ≠ 1 := by
              intro h1
              apply hh
              have h2' : p⁻¹ * h = p⁻¹ := by
                have := congrArg (· * p⁻¹) h1
                simpa [mul_assoc] using this
              exact mul_left_cancel (h2'.trans (mul_one p⁻¹).symm)
            have himgS : (insert (h * x) S).image (fun s ↦ p⁻¹ * s * p) =
                insert ((p⁻¹ * h * p) * (p⁻¹ * x * p)) (S.image fun s ↦ p⁻¹ * s * p) := by
              rw [image_insert]
              congr 1
              simp [mul_assoc]
            have himgT : (insert (h * y) T).image (fun t ↦ p⁻¹ * t * p) =
                insert ((p⁻¹ * h * p) * (p⁻¹ * y * p)) (T.image fun t ↦ p⁻¹ * t * p) := by
              rw [image_insert]
              congr 1
              simp [mul_assoc]
            refine ih (insert (h * x) S) (insert (h * y) T) ?_
            rw [himgS, himgT]
            exact hforall (p⁻¹ * h * p) hh'
          · push Not at hall
            obtain ⟨s', hs', t', ht', hnotmem⟩ := hall
            obtain ⟨s, hs, rfl⟩ := mem_image.mp hs'
            obtain ⟨t, ht, rfl⟩ := mem_image.mp ht'
            have hcalc : (p⁻¹ * s * p)⁻¹ * (p⁻¹ * t * p) * (p⁻¹ * q) = (s * p)⁻¹ * (t * q) := by
              simp [mul_assoc]
            rw [hcalc] at hnotmem
            simp only [Set.mem_ofPred_eq, not_or] at hnotmem
            have hlt : lt (p⁻¹ * q) ((s * p)⁻¹ * (t * q)) :=
              (htri _ _ (Ne.symm hnotmem.1)).resolve_right hnotmem.2
            refine PeakClosedDepth.prune s t hs ht ?_
            change ‖P.ω p q‖ < ‖P.ω (s * p) (t * q)‖
            rw [hnorm, hnorm]
            exact hfmono _ _ hlt
      refine ⟨h2, G, P, ?_⟩
      intro g p q hbad
      have hg' : p⁻¹ * g * p ≠ 1 := by
        intro h1
        apply hbad.1
        have h2' : p⁻¹ * g = p⁻¹ := by
          have := congrArg (· * p⁻¹) h1
          simpa [mul_assoc] using this
        exact mul_left_cancel (h2'.trans (mul_one p⁻¹).symm)
      have himg : ({1, g} : Finset G).image (fun s ↦ p⁻¹ * s * p) = {1, p⁻¹ * g * p} := by
        simp [image_insert]
      have hnot : ¬ HasMateTreeSet {b : G | b = p⁻¹ * q ∨ lt b (p⁻¹ * q)} (p⁻¹ * q) k
          (({1, g} : Finset G).image fun s ↦ p⁻¹ * s * p)
          (({1, g} : Finset G).image fun t ↦ p⁻¹ * t * p) := by
        rw [himg]
        exact hfree (p⁻¹ * q) (p⁻¹ * g * p) hg'
      exact hclose p q k {1, g} {1, g} hnot
  exact ⟨hhas, (pairingDepth_le_coe_iff k).trans hhas⟩

/-! ### Part 2: Exact characterization of unbounded `IsPeakFree` (Theorem 2) -/

/-- Every `UniqueProds` group has no element of order `2`. -/
lemma noOrderTwo_of_uniqueProds {G : Type u} [Group G] [UniqueProds G] : NoOrderTwo G := by
  classical
  intro g hg
  by_contra hne
  let A : Finset G := {1, g}
  have hAne : A.Nonempty := ⟨1, by simp [A]⟩
  obtain ⟨a, ha, b, hb, hu⟩ := UniqueProds.uniqueMul_of_nonempty hAne hAne
  simp only [A, mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · have := hu (by simp [A] : g ∈ A) (by simp [A] : g ∈ A) (by simpa using hg)
    exact hne this.1
  · rw [hb] at hu
    have := hu (by simp [A] : g ∈ A) (by simp [A] : (1 : G) ∈ A) (by simp)
    exact hne this.1
  · rw [ha] at hu
    have := hu (by simp [A] : (1 : G) ∈ A) (by simp [A] : g ∈ A) (by simp)
    exact hne this.1.symm
  · rw [ha, hb] at hu
    have := hu (by simp [A] : (1 : G) ∈ A) (by simp [A] : (1 : G) ∈ A) (by simpa using hg.symm)
    exact hne this.1.symm

/-- **Theorem 2 (Exact characterization of unbounded `IsPeakFree`)**: a countable group `G` has
the unique product property if and only if it has no element of order `2` and admits an unbounded
peak-free separating pairing. -/
theorem uniqueProds_iff_exists_isPeakFree (G : Type u) [Group G] [Countable G] :
    UniqueProds G ↔
      NoOrderTwo G ∧ ∃ (Z : Type u) (P : SeparatingPairing G Z), IsPeakFree P := by
  let _ : DecidableEq G := Classical.decEq G
  constructor
  · intro hup
    have _ := hup
    refine ⟨noOrderTwo_of_uniqueProds, ?_⟩
    obtain ⟨e, he⟩ := exists_injective_nat G
    let P : SeparatingPairing G G :=
      { act := fun g x ↦ g * x
        act_one := fun x ↦ one_mul x
        act_mul := fun g h x ↦ mul_assoc g h x
        ω := fun x y ↦ (((e (x⁻¹ * y) + 1 : ℕ) : ℝ) : ℂ)
        ω_inv := fun g u v ↦ by simp [mul_assoc]
        separates := fun _ ↦ by
          refine ⟨1, 1, fun g _ h _ hne hEq ↦ ?_⟩
          have hnat : e g + 1 = e h + 1 := by
            have hr := Complex.ofReal_injective hEq
            simpa using Nat.cast_injective (R := ℝ) hr
          exact hne (he (Nat.add_right_cancel hnat)) }
    have hnorm : ∀ x y : G, ‖P.ω x y‖ = ((e (x⁻¹ * y) + 1 : ℕ) : ℝ) := fun x y ↦ by
      change ‖(((e (x⁻¹ * y) + 1 : ℕ) : ℝ) : ℂ)‖ = _
      rw [Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hle_iff : ∀ x y p q : G, ‖P.ω x y‖ ≤ ‖P.ω p q‖ ↔ e (x⁻¹ * y) ≤ e (p⁻¹ * q) := by
      intro x y p q
      rw [hnorm, hnorm]
      exact_mod_cast Nat.add_le_add_iff_right (n := 1)
    refine ⟨G, P, ?_⟩
    intro g p q hbad
    let a : G := p⁻¹ * q
    have hFfin : {b : G | e b ≤ e a}.Finite :=
      (Set.finite_Iic (e a)).preimage he.injOn
    let F : Finset G := hFfin.toFinset
    have hmemF : ∀ b : G, b ∈ F ↔ e b ≤ e a := fun b ↦ by
      simp [F]
    let Xmax : Finset G := F.image fun b ↦ q * b⁻¹ * p⁻¹
    let Ymax : Finset G := F.image fun b ↦ p * b * q⁻¹
    have hclose : ∀ (m : ℕ) (S T : Finset G),
        (Xmax \ S).card + (Ymax \ T).card = m →
        (1 : G) ∈ S → (1 : G) ∈ T →
        (∀ s ∈ S, ∀ t ∈ T, (s * p)⁻¹ * (t * q) ∈ F) →
        PeakClosed P p q S T := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro S T hm h1S h1T hinv
        have hSX : S ⊆ Xmax := by
          intro s hs
          have hb : (s * p)⁻¹ * (1 * q) ∈ F := hinv s hs 1 h1T
          refine mem_image.mpr ⟨(s * p)⁻¹ * (1 * q), hb, ?_⟩
          simp [mul_assoc]
        have hTY : T ⊆ Ymax := by
          intro t ht
          have hb : (1 * p)⁻¹ * (t * q) ∈ F := hinv 1 h1S t ht
          refine mem_image.mpr ⟨(1 * p)⁻¹ * (t * q), hb, ?_⟩
          simp [mul_assoc]
        -- Extract a cell `(x, y) ∈ S × T` with no simultaneous left mate in `S × T`.
        have hSinv_ne : (S.image Inv.inv).Nonempty := ⟨1⁻¹, mem_image_of_mem _ h1S⟩
        have hTne : T.Nonempty := ⟨1, h1T⟩
        obtain ⟨u, hu, y, hy, huniq⟩ := UniqueProds.uniqueMul_of_nonempty hSinv_ne hTne
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
        have hnomate : ∀ h : G, h ≠ 1 → h * x ∉ S ∨ h * y ∉ T := by
          intro h hh
          by_contra hboth
          push Not at hboth
          have hprod : (h * x)⁻¹ * (h * y) = x⁻¹ * y := by simp [mul_assoc]
          have heq := huniq (mem_image_of_mem _ hboth.1) hboth.2 hprod
          have hy_eq : h * y = y := heq.2
          exact hh (mul_right_cancel (hy_eq.trans (one_mul y).symm))
        refine PeakClosed.branch x y hx hy fun h hh ht hs ↦ ?_
        let S' : Finset G := insert (h * x) S
        let T' : Finset G := insert (h * y) T
        have hinv' : ∀ s ∈ S', ∀ t ∈ T', (s * p)⁻¹ * (t * q) ∈ F := by
          intro s hs' t ht'
          rcases mem_insert.mp hs' with rfl | hsS <;> rcases mem_insert.mp ht' with rfl | htT
          · have hcancel : (h * x * p)⁻¹ * (h * y * q) = (x * p)⁻¹ * (y * q) := by
              simp [mul_assoc]
            rw [hcancel]
            exact hinv x hx y hy
          · exact (hmemF _).mpr ((hle_iff (h * x * p) (t * q) p q).mp (ht t htT))
          · exact (hmemF _).mpr ((hle_iff (s * p) (h * y * q) p q).mp (hs s hsS))
          · exact hinv s hsS t htT
        have hhx_mem : h * x ∈ Xmax := by
          have hb : (h * x * p)⁻¹ * (1 * q) ∈ F := hinv' (h * x) (mem_insert_self _ _) 1
            (mem_insert_of_mem h1T)
          refine mem_image.mpr ⟨(h * x * p)⁻¹ * (1 * q), hb, ?_⟩
          simp [mul_assoc]
        have hhy_mem : h * y ∈ Ymax := by
          have hb : (1 * p)⁻¹ * (h * y * q) ∈ F := hinv' 1 (mem_insert_of_mem h1S) (h * y)
            (mem_insert_self _ _)
          refine mem_image.mpr ⟨(1 * p)⁻¹ * (h * y * q), hb, ?_⟩
          simp [mul_assoc]
        have hleS : (Xmax \ S').card ≤ (Xmax \ S).card :=
          card_le_card (sdiff_subset_sdiff Subset.rfl (subset_insert _ _))
        have hleT : (Ymax \ T').card ≤ (Ymax \ T).card :=
          card_le_card (sdiff_subset_sdiff Subset.rfl (subset_insert _ _))
        have hlt_m : (Xmax \ S').card + (Ymax \ T').card < m := by
          rw [← hm]
          rcases hnomate h hh with hnx | hny
          · have hltS : (Xmax \ S').card < (Xmax \ S).card := by
              refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                ⟨sdiff_subset_sdiff Subset.rfl (subset_insert _ _), fun heq ↦ ?_⟩)
              have hmem : h * x ∈ Xmax \ S := mem_sdiff.mpr ⟨hhx_mem, hnx⟩
              rw [← heq] at hmem
              exact (mem_sdiff.mp hmem).2 (mem_insert_self _ _)
            omega
          · have hltT : (Ymax \ T').card < (Ymax \ T).card := by
              refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                ⟨sdiff_subset_sdiff Subset.rfl (subset_insert _ _), fun heq ↦ ?_⟩)
              have hmem : h * y ∈ Ymax \ T := mem_sdiff.mpr ⟨hhy_mem, hny⟩
              rw [← heq] at hmem
              exact (mem_sdiff.mp hmem).2 (mem_insert_self _ _)
            omega
        exact ih _ hlt_m S' T' rfl (mem_insert_of_mem h1S) (mem_insert_of_mem h1T) hinv'
    refine hclose _ {1, g} {1, g} rfl (by simp) (by simp) fun s hs t ht ↦ ?_
    simp only [mem_insert, mem_singleton] at hs ht
    rcases hs with hs | hs <;> rcases ht with ht | ht <;> rw [hs, ht]
    · simp [hmemF, a]
    · exact (hmemF _).mpr ((hle_iff (1 * p) (g * q) p q).mp (by simpa [P] using hbad.2.2.2.2))
    · exact (hmemF _).mpr ((hle_iff (g * p) (1 * q) p q).mp (by simpa [P] using hbad.2.2.2.1))
    · simp [hmemF, a, mul_assoc]
  · rintro ⟨h2, Z, P, hpf⟩
    exact UPMech.Game.uniqueProds_of_peakFree P h2 hpf

end DepthStrict.Duality
