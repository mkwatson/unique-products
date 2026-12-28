/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.SmallCancellation.Ivanov.WeightedMap

/-!
# Greendlinger's Lemma via Bridge and Cut-Vertex Reductions

This file proves `WeightedMap.reduce_bridge`, `WeightedMap.reduce_cutVertex`, the strong
Greendlinger map theorem `WeightedMap.greendlinger_weightedMap`, and Headline 1
`Ivanov.Proof.greendlinger_lemma` (Lyndon–Schupp Chapter V, Theorem 4.5).
-/

@[expose] public section

namespace Ivanov.Proof

open Equiv Classify Ivanov

namespace WeightedMap

/-! ### Section 4: Bridge and Cut-Vertex Reductions -/

/-- A bridge on `f_∞` yields a strictly smaller `WeightedMap R` whose outer word is a contiguous
subword of `W.faceWord W.d₀` (choosing a minimal enclosed arc preserves `hdeg2`!). -/
lemma reduce_bridge {n : ℕ} {R : List (Word n)} (W : WeightedMap R)
    (hbr : ¬ W.NoOuterBridge) :
    ∃ W' : WeightedMap R, Fintype.card W'.M.D < Fintype.card W.M.D ∧
      ∃ p s : Word n, W.faceWord W.d₀ = p ++ W'.faceWord W'.d₀ ++ s := by
  classical
  -- Express any bridge on `f_∞` via its index pair `i < j` in `orbitList W.M.φ W.d₀` with
  -- `L[j] = W.M.α L[i]`, and minimize the enclosed arc length `j - i - 1`!
  set L := orbitList W.M.φ W.d₀
  have hL_len : L.length = orbitLen W.M.φ W.d₀ := orbitList_length _ _
  have hex_gap : ∃ g : ℕ, ∃ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
      i < j ∧ L[j]'hj = W.M.α (L[i]'hi) ∧ j - i - 1 = g := by
    unfold NoOuterBridge at hbr; push Not at hbr
    obtain ⟨b, hb1, hb2⟩ := hbr
    have hm1 : b ∈ L := (mem_orbitList_iff_sameCycle W.M.φ W.d₀ b).mpr hb1
    have hm2 : W.M.α b ∈ L := (mem_orbitList_iff_sameCycle W.M.φ W.d₀ (W.M.α b)).mpr hb2
    obtain ⟨i, hi, hbi⟩ := List.getElem_of_mem hm1
    obtain ⟨j, hj, hbj⟩ := List.getElem_of_mem hm2
    have hij : i ≠ j := fun h ↦ W.M.α_ne b (by subst h; exact hbj.symm.trans hbi)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨j - i - 1, i, j, hi, hj, hlt, by rw [hbj, hbi], rfl⟩
    · exact ⟨i - j - 1, j, i, hj, hi, hgt, by rw [hbj, hbi, W.M.α_invol], rfl⟩
  let gmin := Nat.find hex_gap
  obtain ⟨i, j, hi, hj, hij, hα_ij, hg_eq⟩ := Nat.find_spec hex_gap
  have hg_min : ∀ (i' j' : ℕ) (hi' : i' < L.length) (hj' : j' < L.length),
      i' < j' → L[j']'hj' = W.M.α (L[i']'hi') → gmin ≤ j' - i' - 1 :=
    fun i' j' hi' hj' hlt hα' ↦ Nat.find_min' hex_gap ⟨i', j', hi', hj', hlt, hα', rfl⟩
  set b := L[i]'hi
  have hαb : L[j]'hj = W.M.α b := hα_ij
  have hb_eq : (W.M.φ ^ i) W.d₀ = b := (orbitList_getElem W.M.φ W.d₀ i hi).symm
  have hαb_eq : (W.M.φ ^ j) W.d₀ = W.M.α b :=
    (orbitList_getElem W.M.φ W.d₀ j hj).symm.trans hαb
  have hb_sc : W.M.φ.SameCycle W.d₀ b := ⟨(i : ℤ), by rw [zpow_natCast, hb_eq]⟩
  have hαb_sc : W.M.φ.SameCycle W.d₀ (W.M.α b) := ⟨(j : ℤ), by rw [zpow_natCast, hαb_eq]⟩
  have hφ_b_αb : W.M.φ.SameCycle b (W.M.α b) := hb_sc.symm.trans hαb_sc
  -- Enclosed arc length is positive (`gmin ≥ 1`), else `W.M.φ b = W.M.α b`, violating `W.hdeg2`!
  have hg_pos : 1 ≤ gmin := by
    by_contra h0
    have hj_eq : j = i + 1 := by omega
    have hφb : W.M.φ b = W.M.α b := by
      conv_lhs => rw [← hb_eq]
      rw [← Perm.mul_apply, ← pow_succ', ← hj_eq, hαb_eq]
    have hσ_fix : W.M.σ (W.M.α b) = W.M.α b := hφb
    have := (orbitLen_eq_one_iff W.M.σ (W.M.α b)).mpr hσ_fix
    have := W.hdeg2 (W.M.α b)
    omega
  -- By minimality of `gmin`, `3 ≤ orbitLen W.M.σ (W.M.α b)`!
  have hdeg3_αb : 3 ≤ orbitLen W.M.σ (W.M.α b) := by
    by_contra hlt3
    have h2 : orbitLen W.M.σ (W.M.α b) = 2 := by have := W.hdeg2 (W.M.α b); omega
    have hσ2 : W.M.σ (W.M.σ (W.M.α b)) = W.M.α b := by
      have := pow_orbitLen_eq W.M.σ (W.M.α b)
      rwa [h2, pow_two, Perm.mul_apply] at this
    set c := W.M.φ b
    have hc_eq : L[i + 1]'(by omega) = c := by
      rw [orbitList_getElem, pow_succ', Perm.mul_apply, hb_eq]
    have hφ_αc : W.M.φ (W.M.α c) = W.M.α b := by
      change W.M.σ (W.M.α (W.M.α c)) = W.M.α b
      rw [W.M.α_invol]; exact hσ2
    have hαc_eq : L[j - 1]'(by omega) = W.M.α c := by
      apply W.M.φ.injective
      rw [hφ_αc, orbitList_getElem, ← Perm.mul_apply, ← pow_succ',
        Nat.sub_add_cancel (by omega), hαb_eq]
    have hlt_ij : i + 1 < j - 1 := by
      by_contra hge
      have heq_idx : i + 1 = j - 1 := by omega
      have : c = W.M.α c :=
        hc_eq.symm.trans ((list_getElem_congr (by omega) (by omega) heq_idx).trans hαc_eq)
      exact W.M.α_ne c this.symm
    have hmin := hg_min (i + 1) (j - 1) (by omega) (by omega) hlt_ij (by rw [hαc_eq, hc_eq])
    omega
  -- Delete edge `{b, W.M.α b}`: prove `M' := W.M.deleteEdge b` is planar with `C' = 2`!
  set M' := W.M.deleteEdge b
  set b' : { t : W.M.D // t ≠ b } := ⟨W.M.α b, W.M.α_ne b⟩
  set ψ : Perm W.M.D := W.M.φ * swap b (W.M.α b)
  have hσb_ne : W.M.σ b ≠ b := fun h ↦ by
    have := (orbitLen_eq_one_iff W.M.σ b).mpr h; have := W.hdeg2 b; omega
  have hσαb_ne : W.M.σ (W.M.α b) ≠ W.M.α b := fun h ↦ by
    have := (orbitLen_eq_one_iff W.M.σ (W.M.α b)).mpr h; omega
  have hσ1_ne : deletePerm W.M.σ b b' ≠ b' := by
    intro hfix
    have hv := congrArg Subtype.val hfix
    rw [deletePerm_val] at hv
    change (if W.M.σ (W.M.α b) = b then W.M.σ b else W.M.σ (W.M.α b)) = W.M.α b at hv
    split_ifs at hv with h1
    · -- `W.M.σ (W.M.α b) = b` and `W.M.σ b = W.M.α b` means `orbitLen W.M.σ (W.M.α b) ≤ 2`!
      have hle2 := orbitLen_le_of_pow_eq W.M.σ (W.M.α b) (show 0 < 2 by decide)
        (by rw [pow_two, Perm.mul_apply, h1, hv])
      omega
    · exact hσαb_ne hv
  have hV' : M'.numVerts = W.M.numVerts := by
    change numOrbits (deletePerm (deletePerm W.M.σ b) b') = W.M.numVerts
    rw [numOrbits_deletePerm_not_fixed _ hσ1_ne, numOrbits_deletePerm_not_fixed W.M.σ hσb_ne]; rfl
  have hψ_b : ψ b = W.M.σ b := by simp [ψ, CombMap.φ, Perm.mul_apply, swap_apply_left, W.M.α_invol]
  have hψ_αb : ψ (W.M.α b) = W.M.σ (W.M.α b) := by
    simp [ψ, CombMap.φ, Perm.mul_apply, swap_apply_right]
  have hψb_ne : ψ b ≠ b := by rw [hψ_b]; exact hσb_ne
  have hψ1_ne : deletePerm ψ b b' ≠ b' := by
    intro hfix
    have hv := congrArg Subtype.val hfix
    rw [deletePerm_val] at hv
    change (if ψ (W.M.α b) = b then ψ b else ψ (W.M.α b)) = W.M.α b at hv
    rw [hψ_αb, hψ_b] at hv
    split_ifs at hv with h1
    · have hle2 := orbitLen_le_of_pow_eq W.M.σ (W.M.α b) (show 0 < 2 by decide)
        (by rw [pow_two, Perm.mul_apply, h1, hv])
      omega
    · exact hσαb_ne hv
  have hψ_orbits : numOrbits ψ = W.M.numFaces + 1 :=
    numOrbits_mul_swap_sameCycle W.M.φ (W.M.α_ne b).symm hφ_b_αb
  have hF' : M'.numFaces = W.M.numFaces + 1 := by
    have hM'_F : M'.numFaces = numOrbits (deletePerm (deletePerm ψ b) b') := by
      unfold CombMap.numFaces; rw [W.M.deleteEdge_φ_eq b]; rfl
    rw [hM'_F, numOrbits_deletePerm_not_fixed _ hψ1_ne, numOrbits_deletePerm_not_fixed ψ hψb_ne]
    exact hψ_orbits
  have hcard' : Fintype.card M'.D + 2 = Fintype.card W.M.D := W.M.deleteEdge_card b
  have hEul' : M'.eulerChar = 8 := by
    have hWP := W.hP; have hWC := W.hC
    unfold CombMap.IsPlanar at hWP
    unfold CombMap.eulerChar at hWP ⊢
    have hVi : (M'.numVerts : ℤ) = W.M.numVerts := by exact_mod_cast hV'
    have hDi : (Fintype.card M'.D : ℤ) + 2 = Fintype.card W.M.D := by exact_mod_cast hcard'
    have hFi : (M'.numFaces : ℤ) = (W.M.numFaces : ℤ) + 1 := by exact_mod_cast hF'
    rw [hWC, Nat.cast_one] at hWP; linarith
  have hC'_ge2 : 2 ≤ M'.numComps := by have := M'.euler_ineq; omega
  obtain ⟨hiso, hnb_c, hbr_c⟩ := W.M.numComps_deleteEdge_cases b
  have hC'_eq2 : M'.numComps = 2 := by
    by_cases h1 : (¬ ∃ u : M'.D, W.M.σ.SameCycle b u.1.1) ∧
        (¬ ∃ v : M'.D, W.M.σ.SameCycle (W.M.α b) v.1.1)
    · have h0 : M'.numComps + 1 = W.M.numComps := hiso h1
      rw [W.hC] at h0; omega
    · by_cases h2 : ∀ u v : M'.D, W.M.σ.SameCycle b u.1.1 →
          W.M.σ.SameCycle (W.M.α b) v.1.1 → M'.SameComp u v
      · have hor : (∃ u : M'.D, W.M.σ.SameCycle b u.1.1) ∨
            (∃ v : M'.D, W.M.σ.SameCycle (W.M.α b) v.1.1) := by
          by_contra hno
          push Not at hno
          exact h1 ⟨fun ⟨u, hu⟩ ↦ hno.1 u hu, fun ⟨v, hv⟩ ↦ hno.2 v hv⟩
        have h0 : M'.numComps = W.M.numComps := hnb_c hor h2
        rw [W.hC] at h0; omega
      · push Not at h2
        have h0 : M'.numComps = W.M.numComps + 1 := hbr_c h2
        rw [W.hC] at h0; omega
  have hP' : M'.IsPlanar := by unfold CombMap.IsPlanar; rw [hEul', hC'_eq2]; norm_num
  -- Prove `b` and `W.M.α b` are NOT at the same vertex (`¬ W.M.σ.SameCycle b (W.M.α b)`), and
  -- any dart at `b`'s vertex is in a DIFFERENT component of `M'` from `c := W.M.φ b`!
  have hdis_ends : ∀ u v : M'.D, W.M.σ.SameCycle b u.1.1 →
      W.M.σ.SameCycle (W.M.α b) v.1.1 → ¬ M'.SameComp u v := by
    intro u v hu hv huv
    have hall : ∀ u' v' : M'.D, W.M.σ.SameCycle b u'.1.1 →
        W.M.σ.SameCycle (W.M.α b) v'.1.1 → M'.SameComp u' v' := by
      intro u' v' hu' hv'
      have h1 : M'.SameComp u' u :=
        M'.sameComp_of_sameCycle_σ ((W.M.deleteEdge_σ_sameCycle b u' u).mpr (hu'.symm.trans hu))
      have h2 : M'.SameComp v v' :=
        M'.sameComp_of_sameCycle_σ ((W.M.deleteEdge_σ_sameCycle b v v').mpr (hv.symm.trans hv'))
      exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.trans _ _ _ huv h2)
    have h0 : M'.numComps = W.M.numComps := hnb_c (Or.inl ⟨u, hu⟩) hall
    rw [W.hC] at h0; omega
  -- Restrict `M'` to the component of `c := W.M.φ b = W.M.σ (W.M.α b)`!
  set c := W.M.φ b
  have hc_ne_b : c ≠ b := fun h ↦ by
    have h1 : W.M.φ b = b := h
    have := (orbitLen_eq_one_iff W.M.φ b).mpr h1
    have h2 : (orbitList W.M.φ b).length = orbitLen W.M.φ W.d₀ := by
      rw [orbitList_length, orbitLen_eq_of_sameCycle W.M.φ hb_sc.symm]
    rw [orbitList_length, this] at h2; omega
  have hc_ne_αb : c ≠ W.M.α b := hσαb_ne
  let c' : M'.D := ⟨⟨c, hc_ne_b⟩, fun h ↦ hc_ne_αb (congrArg Subtype.val h)⟩
  have hc'_σ : W.M.σ.SameCycle (W.M.α b) c'.1.1 :=
    Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl
  set M_B := M'.restrictComp c'
  obtain ⟨hP_B, hC_B⟩ := M'.isPlanar_restrictComp hP' c'
  -- Every dart `z ∈ M_B.D` satisfies `¬ W.M.σ.SameCycle b z.1.1.1` (because `c'` is at `α b`!).
  have hnot_σb : ∀ z : M_B.D, ¬ W.M.σ.SameCycle b z.1.1.1 := fun z hsc ↦
    hdis_ends z.1 c' hsc hc'_σ z.2.symm
  -- Vertex degrees in `M_B` are ALL `≥ 2`!
  have hdeg2_B : ∀ z : M_B.D, 2 ≤ orbitLen M_B.σ z := by
    intro z
    have hpow : ∀ k : ℕ, ((M_B.σ ^ k) z).1 = (M'.σ ^ k) z.1 := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, ← ih]; rfl
    have hlen_M' : orbitLen M_B.σ z = orbitLen M'.σ z.1 := by
      apply le_antisymm
      · exact orbitLen_le_of_pow_eq _ _ (orbitLen_pos M'.σ z.1)
          (Subtype.ext (by rw [hpow, pow_orbitLen_eq]))
      · exact orbitLen_le_of_pow_eq _ _ (orbitLen_pos _ _) (by rw [← hpow, pow_orbitLen_eq])
    rw [hlen_M']
    have ha := orbitList_deletePerm_map_val (deletePerm W.M.σ b) b' z.1
    have hb := orbitList_deletePerm_map_val W.M.σ b z.1.1
    have hmap : (orbitList M'.σ z.1).map (fun t : M'.D ↦ t.1.1) =
        ((orbitList W.M.σ z.1.1.1).filter (· ≠ b)).filter (· ≠ W.M.α b) := by
      calc (orbitList M'.σ z.1).map (fun t : M'.D ↦ t.1.1)
          = ((orbitList (deletePerm (deletePerm W.M.σ b) b') z.1).map Subtype.val).map
              Subtype.val := by rw [List.map_map]; rfl
        _ = ((orbitList (deletePerm W.M.σ b) z.1.1).filter (· ≠ b')).map Subtype.val := by rw [ha]
        _ = ((orbitList (deletePerm W.M.σ b) z.1.1).map Subtype.val).filter (· ≠ W.M.α b) := by
              rw [List.filter_map]; congr 1
              exact List.filter_congr (fun a _ ↦ by
                simp only [Function.comp_apply, ne_eq, decide_not, Subtype.ext_iff, b'])
        _ = ((orbitList W.M.σ z.1.1.1).filter (· ≠ b)).filter (· ≠ W.M.α b) := by rw [hb]
    have hno_b : (orbitList W.M.σ z.1.1.1).filter (· ≠ b) = orbitList W.M.σ z.1.1.1 :=
      List.filter_eq_self.mpr fun a ha ↦ by
        rw [decide_eq_true_iff]; intro hab; rw [hab] at ha
        exact hnot_σb z ((mem_orbitList_iff_sameCycle W.M.σ z.1.1.1 b).mp ha).symm
    rw [hno_b] at hmap
    have hlen_eq : orbitLen M'.σ z.1 = ((orbitList W.M.σ z.1.1.1).filter (· ≠ W.M.α b)).length := by
      have := congrArg List.length hmap; simpa [orbitList_length] using this
    rw [hlen_eq]
    by_cases hsc : W.M.σ.SameCycle (W.M.α b) z.1.1.1
    · have hlen_z : 3 ≤ (orbitList W.M.σ z.1.1.1).length := by
        rw [orbitList_length, orbitLen_eq_of_sameCycle W.M.σ hsc.symm]; exact hdeg3_αb
      have hcard_f : (orbitList W.M.σ z.1.1.1).length ≤
          ((orbitList W.M.σ z.1.1.1).filter (· ≠ W.M.α b)).length + 1 := by
        have hnd := orbitList_nodup W.M.σ z.1.1.1
        rw [← List.toFinset_card_of_nodup (hnd.filter _), ← List.toFinset_card_of_nodup hnd]
        have hsub : (orbitList W.M.σ z.1.1.1).toFinset ⊆
            ((orbitList W.M.σ z.1.1.1).filter (· ≠ W.M.α b)).toFinset ∪ {W.M.α b} := by
          intro a ha
          simp only [Finset.mem_union, Finset.mem_singleton, List.mem_toFinset,
            List.mem_filter, decide_eq_true_eq] at ha ⊢
          by_cases h : a = W.M.α b
          · exact Or.inr h
          · exact Or.inl ⟨ha, h⟩
        have hle := Finset.card_le_card hsub
        have hu := Finset.card_union_le
          ((orbitList W.M.σ z.1.1.1).filter (· ≠ W.M.α b)).toFinset {W.M.α b}
        rw [Finset.card_singleton] at hu
        omega
      omega
    · have hno_αb : (orbitList W.M.σ z.1.1.1).filter (· ≠ W.M.α b) = orbitList W.M.σ z.1.1.1 :=
        List.filter_eq_self.mpr fun a ha ↦ by
          rw [decide_eq_true_iff]; intro haα; rw [haα] at ha
          exact hsc ((mem_orbitList_iff_sameCycle W.M.σ z.1.1.1 (W.M.α b)).mp ha).symm
      rw [hno_αb, orbitList_length]; exact W.hdeg2 z.1.1.1
  -- Orbit lists in `M_B.φ` match `M'.φ`, and for `c'`, `orbitList M_B.φ c'` is the exact enclosed
  -- sublist `(L.drop (i + 1)).take (j - i - 1)` of `L`!
  have horb_MB : ∀ z : M_B.D, (orbitList M_B.φ z).map (fun t : M_B.D ↦ t.1) =
      orbitList M'.φ z.1 := by
    intro z
    have hpow : ∀ k : ℕ, ((M_B.φ ^ k) z).1 = (M'.φ ^ k) z.1 := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, ← ih]; rfl
    have hlen : orbitLen M_B.φ z = orbitLen M'.φ z.1 := by
      apply le_antisymm
      · exact orbitLen_le_of_pow_eq _ _ (orbitLen_pos M'.φ z.1)
          (Subtype.ext (by rw [hpow, pow_orbitLen_eq]))
      · exact orbitLen_le_of_pow_eq _ _ (orbitLen_pos _ _) (by rw [← hpow, pow_orbitLen_eq])
    apply List.ext_getElem
    · rw [List.length_map, orbitList_length, orbitList_length, hlen]
    · intro k _ _; rw [List.getElem_map, orbitList_getElem, orbitList_getElem, hpow]
  -- Compute `orbitList M'.φ c'` via `orbitList_mul_swap_split`!
  have hsplit_ψ := orbitList_mul_swap_split W.M.φ (W.M.α_ne b).symm hφ_b_αb
  -- `orbitList W.M.φ (W.M.φ (W.M.α b)) = orbitList ψ (W.M.φ (W.M.α b)) ++ orbitList ψ (W.M.φ b)`!
  -- Swap `b` and `W.M.α b` so `orbitList W.M.φ c = orbitList ψ c ++ orbitList ψ (W.M.φ (W.M.α b))`.
  have hsplit_c : orbitList W.M.φ c =
      orbitList ψ c ++ orbitList ψ (W.M.φ (W.M.α b)) := by
    have h := orbitList_mul_swap_split W.M.φ (W.M.α_ne b) hφ_b_αb.symm
    rwa [swap_comm] at h
  -- Identify `orbitList ψ c` explicitly as `((L.drop (i + 1)).take (j - i - 1)) ++ [W.M.α b]`!
  set B_list := (L.drop (i + 1)).take (j - i - 1)
  have hL_decomp : L = L.take (i + 1) ++ B_list ++ L.drop j := by
    have h1 : L.drop (i + 1) = B_list ++ L.drop j := by
      rw [← List.take_append_drop (j - i - 1) (L.drop (i + 1)), List.drop_drop]
      congr 1; congr 1; omega
    rw [List.append_assoc, ← h1, List.take_append_drop]
  have hB_append_αb : orbitList ψ c = B_list ++ [W.M.α b] := by
    have hrot_c : orbitList W.M.φ c =
        B_list ++ [W.M.α b] ++ ((L.drop (j + 1)) ++ L.take (i + 1)) := by
      have hc_pow : (W.M.φ ^ (i + 1)) W.d₀ = c := by rw [pow_succ', Perm.mul_apply, hb_eq]
      rw [← hc_pow, orbitList_pow_eq_rotateList]
      change rotateList L (i + 1) = _
      unfold rotateList
      have hneL : L.isEmpty = false := List.isEmpty_eq_false_iff.mpr (orbitList_ne_nil _ _)
      have hm : (i + 1) % L.length = i + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hneL, Bool.false_eq_true, ↓reduceIte, hm]
      have hdrop_j : L.drop j = W.M.α b :: L.drop (j + 1) := by
        rw [List.drop_eq_getElem_cons hj, hαb]
      have h1 : L.drop (i + 1) = B_list ++ W.M.α b :: L.drop (j + 1) := by
        rw [← hdrop_j, ← List.take_append_drop (j - i - 1) (L.drop (i + 1)), List.drop_drop]
        congr 1; congr 1; omega
      rw [h1]; simp [List.append_assoc]
    -- Both `orbitList ψ c` and `B_list ++ [W.M.α b]` end at the unique occurrence of `W.M.α b`!
    have hlast_ψ : (orbitList ψ c).getLast (orbitList_ne_nil _ _) = W.M.α b := by
      have hlen_pos := orbitLen_pos ψ c
      rw [List.getLast_eq_getElem, orbitList_getElem]
      apply ψ.injective
      rw [← Perm.mul_apply, ← pow_succ', orbitList_length, Nat.sub_add_cancel hlen_pos,
        pow_orbitLen_eq, hψ_αb]; rfl
    have hαb_mem_ψ : W.M.α b ∈ orbitList ψ c := by
      rw [← hlast_ψ]; exact List.getLast_mem (orbitList_ne_nil _ _)
    have hαb_not_B : W.M.α b ∉ B_list := by
      intro hmem
      have hnd := orbitList_nodup W.M.φ c
      rw [hrot_c, List.nodup_append, List.nodup_append] at hnd
      exact hnd.1.2.2 (W.M.α b) hmem (W.M.α b) (by simp) rfl
    have hαb_not_tail : W.M.α b ∉ (L.drop (j + 1) ++ L.take (i + 1)) := by
      intro hmem
      have hnd := orbitList_nodup W.M.φ c
      rw [hrot_c, List.nodup_append] at hnd
      exact hnd.2.2 (W.M.α b) (by simp) (W.M.α b) hmem rfl
    have hlen_eq : (orbitList ψ c).length = (B_list ++ [W.M.α b]).length := by
      have heq_both : orbitList ψ c ++ orbitList ψ (W.M.φ (W.M.α b)) =
          (B_list ++ [W.M.α b]) ++ (L.drop (j + 1) ++ L.take (i + 1)) :=
        hsplit_c.symm.trans hrot_c
      have hnd := orbitList_nodup W.M.φ c
      rw [hsplit_c, List.nodup_append] at hnd
      -- Compare the unique index of `W.M.α b` on both sides!
      have hidx_L : (orbitList ψ c ++ orbitList ψ (W.M.φ (W.M.α b)))[(orbitList ψ c).length - 1]'(by
          have := List.length_pos_iff.mpr (orbitList_ne_nil ψ c); simp; omega) = W.M.α b := by
        rw [List.getElem_append_left
              (by have := List.length_pos_iff.mpr (orbitList_ne_nil ψ c); omega),
          ← List.getLast_eq_getElem (orbitList_ne_nil ψ c), hlast_ψ]
      have hidx_R : ((B_list ++ [W.M.α b]) ++ (L.drop (j + 1) ++ L.take (i + 1)))[B_list.length]'(by
          simp) = W.M.α b := by
        rw [List.getElem_append_left (by simp), List.getElem_append_right (le_refl _)]
        simp
      have heq_idx : (orbitList ψ c).length - 1 = B_list.length := by
        by_contra hne
        let R_full := (B_list ++ [W.M.α b]) ++ (L.drop (j + 1) ++ L.take (i + 1))
        have hnd2 := orbitList_nodup W.M.φ c
        rw [hrot_c, List.nodup_iff_injective_getElem] at hnd2
        have hpos_ψ : 0 < (orbitList ψ c).length :=
          List.length_pos_iff.mpr (orbitList_ne_nil ψ c)
        have hbd_L : (orbitList ψ c).length - 1 <
            (orbitList ψ c ++ orbitList ψ (W.M.φ (W.M.α b))).length := by
          simp only [List.length_append]; omega
        have hbd_R : (orbitList ψ c).length - 1 < R_full.length := by
          have := congrArg List.length heq_both
          dsimp only [R_full]; omega
        have h1 : R_full[(orbitList ψ c).length - 1]'hbd_R = W.M.α b :=
          (List.getElem_of_eq heq_both hbd_L).symm.trans hidx_L
        have := @hnd2 ⟨(orbitList ψ c).length - 1, hbd_R⟩ ⟨B_list.length, by simp⟩
          (h1.trans hidx_R.symm)
        exact hne (congrArg Fin.val this)
      have hpos := List.length_pos_iff.mpr (orbitList_ne_nil ψ c)
      simp; omega
    have heq_both := hsplit_c.symm.trans hrot_c
    rcases List.append_eq_append_iff.mp heq_both with ⟨a, ha1, _⟩ | ⟨a, ha1, _⟩
    · have ha_nil : a = [] := List.eq_nil_of_length_eq_zero (by
        have := congrArg List.length ha1
        simp only [List.length_append] at this hlen_eq; omega)
      rw [ha_nil, List.append_nil] at ha1; exact ha1.symm
    · have ha_nil : a = [] := List.eq_nil_of_length_eq_zero (by
        have := congrArg List.length ha1
        simp only [List.length_append] at this hlen_eq; omega)
      rw [ha_nil, List.append_nil] at ha1; exact ha1
  -- Therefore `(orbitList M_B.φ c'').map (fun t ↦ t.1.1.1) = B_list`!
  let c'' : M_B.D := ⟨c', Relation.EqvGen.refl _⟩
  have hM'_c' : (orbitList M'.φ c').map (fun t : M'.D ↦ t.1.1) = B_list := by
    rw [W.M.deleteEdge_φ_eq b]
    have ha := orbitList_deletePerm_map_val (deletePerm ψ b) b' c'
    have hb := orbitList_deletePerm_map_val ψ b c'.1
    have h1 : (orbitList (deletePerm (deletePerm ψ b) b') c').map (fun t : M'.D ↦ t.1.1) =
        ((orbitList ψ c).filter (· ≠ b)).filter (· ≠ W.M.α b) := by
      calc (orbitList (deletePerm (deletePerm ψ b) b') c').map (fun t : M'.D ↦ t.1.1)
          = ((orbitList (deletePerm (deletePerm ψ b) b') c').map Subtype.val).map Subtype.val := by
              rw [List.map_map]; rfl
        _ = ((orbitList (deletePerm ψ b) c'.1).filter (· ≠ b')).map Subtype.val := by rw [ha]
        _ = ((orbitList (deletePerm ψ b) c'.1).map Subtype.val).filter (· ≠ W.M.α b) := by
              rw [List.filter_map]; congr 1
              exact List.filter_congr (fun a _ ↦ by
                simp only [Function.comp_apply, ne_eq, decide_not, Subtype.ext_iff, b'])
        _ = ((orbitList ψ c).filter (· ≠ b)).filter (· ≠ W.M.α b) := by rw [hb]
    change (orbitList (deletePerm (deletePerm ψ b) b') c').map (fun t : M'.D ↦ t.1.1) = B_list
    rw [h1, hB_append_αb]
    have hb_not_B : b ∉ B_list := by
      intro hmem
      have hnd := orbitList_nodup W.M.φ W.d₀
      rw [show orbitList W.M.φ W.d₀ = L from rfl, hL_decomp, List.nodup_append,
        List.nodup_append] at hnd
      have hb_in_take : b ∈ L.take (i + 1) := by
        rw [List.mem_iff_getElem]
        exact ⟨i, by simp; omega, by rw [List.getElem_take]⟩
      exact hnd.1.2.2 b hb_in_take b hmem rfl
    have hαb_not_B : W.M.α b ∉ B_list := by
      intro hmem
      have hnd := orbitList_nodup W.M.φ W.d₀
      rw [show orbitList W.M.φ W.d₀ = L from rfl, hL_decomp, List.nodup_append] at hnd
      have hαb_in_drop : W.M.α b ∈ L.drop j := by
        rw [List.drop_eq_getElem_cons hj, hαb]; exact List.mem_cons_self ..
      exact hnd.2.2 (W.M.α b) (List.mem_append_right _ hmem) (W.M.α b) hαb_in_drop rfl
    have hf1 : (B_list ++ [W.M.α b]).filter (· ≠ b) = B_list ++ [W.M.α b] :=
      List.filter_eq_self.mpr fun a ha ↦ by
        rw [decide_eq_true_iff]; intro hab; subst hab
        rw [List.mem_append, List.mem_singleton] at ha
        exact ha.elim hb_not_B (W.M.α_ne b).symm
    have hf2 : B_list.filter (· ≠ W.M.α b) = B_list :=
      List.filter_eq_self.mpr fun a ha ↦ by
        rw [decide_eq_true_iff]; intro h; exact hαb_not_B (h ▸ ha)
    rw [hf1, List.filter_append, hf2]; simp
  have hMB_c'' : (orbitList M_B.φ c'').map (fun t : M_B.D ↦ t.1.1.1) = B_list := by
    calc (orbitList M_B.φ c'').map (fun t : M_B.D ↦ t.1.1.1)
        = ((orbitList M_B.φ c'').map (fun t : M_B.D ↦ t.1)).map (fun t : M'.D ↦ t.1.1) := by
            rw [List.map_map]; rfl
      _ = (orbitList M'.φ c').map (fun t : M'.D ↦ t.1.1) := by rw [horb_MB c'']
      _ = B_list := hM'_c'
  -- Every inner face `z` of `M_B` (`¬ M_B.φ.SameCycle c'' z`) is an untouched inner face of `W.M`!
  have hMB_inner : ∀ z : M_B.D, ¬ M_B.φ.SameCycle c'' z →
      ¬ W.M.φ.SameCycle W.d₀ z.1.1.1 ∧
      (orbitList M_B.φ z).map (fun t : M_B.D ↦ t.1.1.1) = orbitList W.M.φ z.1.1.1 := by
    intro z hz
    have hnot_d0 : ¬ W.M.φ.SameCycle W.d₀ z.1.1.1 := by
      intro hsc
      -- Since `z` is in `M_B`, `z.1.1.1` cannot lie in `orbitList ψ (W.M.φ (W.M.α b))` (which is in
      -- `b`'s component of `M'`!).
      have hmem_c : z.1.1.1 ∈ orbitList W.M.φ c :=
        (mem_orbitList_iff_sameCycle W.M.φ c z.1.1.1).mpr
          ((hb_sc.trans (Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl)).symm.trans hsc)
      rw [hsplit_c, List.mem_append] at hmem_c
      rcases hmem_c with h1 | h2
      · rw [hB_append_αb, List.mem_append, List.mem_singleton] at h1
        have hmem_B : z.1.1.1 ∈ B_list := h1.resolve_right (fun h ↦ z.1.2 (Subtype.ext h))
        rw [← hMB_c'', List.mem_map] at hmem_B
        obtain ⟨w, hw, hweq⟩ := hmem_B
        have : w = z := Subtype.ext (Subtype.ext (Subtype.ext hweq))
        subst this
        exact hz ((mem_orbitList_iff_sameCycle M_B.φ c'' w).mp hw)
      · -- `z.1.1.1 ∈ orbitList ψ (W.M.φ (W.M.α b))`, and `W.M.φ (W.M.α b) = W.M.σ b` is at `b`.
        have hσb_ne_αb : W.M.σ b ≠ W.M.α b := fun h ↦ by
          have : W.M.σ.SameCycle b (W.M.α b) := ⟨(1 : ℤ), by rw [zpow_one]; exact h⟩
          exact hdis_ends c' c' (this.trans hc'_σ) hc'_σ (Relation.EqvGen.refl _)
        let sb' : M'.D := ⟨⟨W.M.σ b, hσb_ne⟩, fun h ↦ hσb_ne_αb (congrArg Subtype.val h)⟩
        have hsc_ψ : ψ.SameCycle sb'.1.1 z.1.1.1 := by
          have : W.M.φ (W.M.α b) = sb'.1.1 := by simp [CombMap.φ, W.M.α_invol, sb']
          rw [← this]; exact (mem_orbitList_iff_sameCycle ψ _ _).mp h2
        have hsc_M' : M'.φ.SameCycle sb' z.1 := by
          rw [W.M.deleteEdge_φ_eq b]
          exact (sameCycle_deletePerm (deletePerm ψ b) b' sb' z.1).mpr
            ((sameCycle_deletePerm ψ b sb'.1 z.1.1).mpr hsc_ψ)
        have hcomp_sb : M'.SameComp sb' c' :=
          Relation.EqvGen.trans _ _ _ (M'.sameComp_of_sameCycle_φ hsc_M') z.2.symm
        exact hdis_ends sb' c' (Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl) hc'_σ hcomp_sb
    refine ⟨hnot_d0, ?_⟩
    have hnot_b : ¬ W.M.φ.SameCycle b z.1.1.1 := fun h ↦ hnot_d0 (hb_sc.trans h)
    have hnot_αb : ¬ W.M.φ.SameCycle (W.M.α b) z.1.1.1 := fun h ↦ hnot_d0 (hαb_sc.trans h)
    have hψ_eq := orbitList_mul_swap_other W.M.φ hnot_b hnot_αb
    calc (orbitList M_B.φ z).map (fun t : M_B.D ↦ t.1.1.1)
        = ((orbitList M_B.φ z).map (fun t : M_B.D ↦ t.1)).map (fun t : M'.D ↦ t.1.1) := by
            rw [List.map_map]; rfl
      _ = (orbitList M'.φ z.1).map (fun t : M'.D ↦ t.1.1) := by rw [horb_MB z]
      _ = ((orbitList ψ z.1.1.1).filter (· ≠ b)).filter (· ≠ W.M.α b) := by
            rw [W.M.deleteEdge_φ_eq b]
            have ha := orbitList_deletePerm_map_val (deletePerm ψ b) b' z.1
            have hb := orbitList_deletePerm_map_val ψ b z.1.1
            calc (orbitList (deletePerm (deletePerm ψ b) b') z.1).map (fun t : M'.D ↦ t.1.1)
                = ((orbitList (deletePerm (deletePerm ψ b) b') z.1).map Subtype.val).map
                    Subtype.val := by rw [List.map_map]; rfl
              _ = ((orbitList (deletePerm ψ b) z.1.1).filter (· ≠ b')).map Subtype.val := by rw [ha]
              _ = ((orbitList (deletePerm ψ b) z.1.1).map Subtype.val).filter (· ≠ W.M.α b) := by
                    rw [List.filter_map]; congr 1
                    exact List.filter_congr (fun a _ ↦ by
                      simp only [Function.comp_apply, ne_eq, decide_not, Subtype.ext_iff, b'])
              _ = ((orbitList ψ z.1.1.1).filter (· ≠ b)).filter (· ≠ W.M.α b) := by rw [hb]
      _ = ((orbitList W.M.φ z.1.1.1).filter (· ≠ b)).filter (· ≠ W.M.α b) := by rw [hψ_eq]
      _ = orbitList W.M.φ z.1.1.1 := by
            have hf1 : (orbitList W.M.φ z.1.1.1).filter (· ≠ b) = orbitList W.M.φ z.1.1.1 :=
              List.filter_eq_self.mpr fun a ha ↦ by
                rw [decide_eq_true_iff]; intro hab; rw [hab] at ha
                exact hnot_b ((mem_orbitList_iff_sameCycle W.M.φ z.1.1.1 b).mp ha).symm
            rw [hf1]
            exact List.filter_eq_self.mpr fun a ha ↦ by
              rw [decide_eq_true_iff]; intro haα; rw [haα] at ha
              exact hnot_αb ((mem_orbitList_iff_sameCycle W.M.φ z.1.1.1 (W.M.α b)).mp ha).symm
  let W' : WeightedMap R :=
    { M := M_B
      hP := hP_B
      hC := hC_B
      d₀ := c''
      wlab := fun z ↦ W.wlab z.1.1.1
      hwlab_ne := fun z ↦ W.hwlab_ne z.1.1.1
      hwlab_α := fun z ↦ W.hwlab_α z.1.1.1
      hdeg2 := hdeg2_B
      hinner := fun z hz ↦ by
        obtain ⟨hnot_d0, horb_eq⟩ := hMB_inner z hz
        have hmap : (orbitList M_B.φ z).map (fun t : M_B.D ↦ W.wlab t.1.1.1) =
            (orbitList W.M.φ z.1.1.1).map W.wlab := by
          calc (orbitList M_B.φ z).map (fun t : M_B.D ↦ W.wlab t.1.1.1)
              = ((orbitList M_B.φ z).map (fun t : M_B.D ↦ t.1.1.1)).map W.wlab := by
                  rw [List.map_map]; rfl
            _ = (orbitList W.M.φ z.1.1.1).map W.wlab := by rw [horb_eq]
        rw [hmap]
        exact W.hinner z.1.1.1 hnot_d0
      hred := fun e he hαe ↦ by
        obtain ⟨he_d0, horb_e⟩ := hMB_inner e he
        have hφαe : ¬ M_B.φ.SameCycle c'' (M_B.φ (M_B.α e)) := fun h ↦
          hαe (h.trans (Perm.SameCycle.symm (Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl)))
        obtain ⟨hαe_d0, horb_φαe⟩ := hMB_inner (M_B.φ (M_B.α e)) hφαe
        have hαe_in : ¬ W.M.φ.SameCycle W.d₀ (W.M.α e.1.1.1) := (hMB_inner (M_B.α e) hαe).1
        have hφαe_val : (M_B.φ (M_B.α e)).1.1.1 = W.M.φ (W.M.α e.1.1.1) := by
          have horb_αe := (hMB_inner (M_B.α e) hαe).2
          have hlen_eq : orbitLen M_B.φ (M_B.α e) = orbitLen W.M.φ (W.M.α e.1.1.1) := by
            have := congrArg List.length horb_αe
            simp only [List.length_map, orbitList_length] at this
            exact this
          by_cases h1 : orbitLen M_B.φ (M_B.α e) = 1
          · have hf1 : M_B.φ (M_B.α e) = M_B.α e := (orbitLen_eq_one_iff _ _).mp h1
            have hf2 : W.M.φ (W.M.α e.1.1.1) = W.M.α e.1.1.1 :=
              (orbitLen_eq_one_iff _ _).mp (hlen_eq ▸ h1)
            rw [hf1, hf2]; rfl
          · have hge2 : 1 < orbitLen M_B.φ (M_B.α e) := by
              have := orbitLen_pos M_B.φ (M_B.α e); omega
            have h3 := List.getElem_of_eq horb_αe (show 1 <
              ((orbitList M_B.φ (M_B.α e)).map (fun t : M_B.D ↦ t.1.1.1)).length by
                rw [List.length_map, orbitList_length]; exact hge2)
            rw [List.getElem_map, orbitList_getElem, orbitList_getElem, pow_one, pow_one] at h3
            exact h3
        have hmap1 : (orbitList M_B.φ e).map (fun t : M_B.D ↦ W.wlab t.1.1.1) =
            (orbitList W.M.φ e.1.1.1).map W.wlab := by
          calc (orbitList M_B.φ e).map (fun t : M_B.D ↦ W.wlab t.1.1.1)
              = ((orbitList M_B.φ e).map (fun t : M_B.D ↦ t.1.1.1)).map W.wlab := by
                  rw [List.map_map]; rfl
            _ = (orbitList W.M.φ e.1.1.1).map W.wlab := by rw [horb_e]
        have hmap2 : (orbitList M_B.φ (M_B.φ (M_B.α e))).map (fun t : M_B.D ↦ W.wlab t.1.1.1) =
            (orbitList W.M.φ (W.M.φ (W.M.α e.1.1.1))).map W.wlab := by
          calc (orbitList M_B.φ (M_B.φ (M_B.α e))).map (fun t : M_B.D ↦ W.wlab t.1.1.1)
              = ((orbitList M_B.φ (M_B.φ (M_B.α e))).map (fun t : M_B.D ↦ t.1.1.1)).map W.wlab := by
                  rw [List.map_map]; rfl
            _ = (orbitList W.M.φ (M_B.φ (M_B.α e)).1.1.1).map W.wlab := by rw [horb_φαe]
            _ = (orbitList W.M.φ (W.M.φ (W.M.α e.1.1.1))).map W.wlab := by rw [hφαe_val]
        change ((orbitList M_B.φ e).map (fun t : M_B.D ↦ W.wlab t.1.1.1)).flatten ≠
          wordInv ((orbitList M_B.φ (M_B.φ (M_B.α e))).map (fun t : M_B.D ↦ W.wlab t.1.1.1)).flatten
        rw [hmap1, hmap2]
        exact W.hred e.1.1.1 he_d0 hαe_in }
  have hcard_lt : Fintype.card W'.M.D < Fintype.card W.M.D := by
    have hle : Fintype.card M_B.D ≤ Fintype.card M'.D :=
      Fintype.card_le_of_injective (fun t : M_B.D ↦ t.1) Subtype.val_injective
    change Fintype.card M_B.D < Fintype.card W.M.D
    omega
  refine ⟨W', hcard_lt, ((L.take (i + 1)).map W.wlab).flatten, ((L.drop j).map W.wlab).flatten, ?_⟩
  have hfw' : W'.faceWord W'.d₀ = (B_list.map W.wlab).flatten := by
    unfold faceWord W'; dsimp only
    calc ((orbitList M_B.φ c'').map (fun t : M_B.D ↦ W.wlab t.1.1.1)).flatten
        = (((orbitList M_B.φ c'').map (fun t : M_B.D ↦ t.1.1.1)).map W.wlab).flatten := by
            rw [List.map_map]; rfl
      _ = (B_list.map W.wlab).flatten := by rw [hMB_c'']
  rw [hfw']
  unfold faceWord
  conv_lhs => rw [show orbitList W.M.φ W.d₀ = L from rfl, hL_decomp]
  simp [List.map_append, List.flatten_append, List.append_assoc]

/-- A cut-vertex on a bridge-free outer face `f_∞` yields a strictly smaller `WeightedMap R` whose
outer word is a contiguous subword of `W.faceWord W.d₀`. -/
lemma reduce_cutVertex {n : ℕ} {R : List (Word n)} (W : WeightedMap R)
    (hnb : W.NoOuterBridge) (hnsimp : ¬ W.SimpleOuter) :
    ∃ W' : WeightedMap R, Fintype.card W'.M.D < Fintype.card W.M.D ∧
      ∃ p s : Word n, W.faceWord W.d₀ = p ++ W'.faceWord W'.d₀ ++ s := by
  classical
  set L := orbitList W.M.φ W.d₀
  -- Find `d₁ ≠ d₂` on `f_∞` with `W.M.σ.SameCycle d₁ d₂` and index `i₁ < i₂` in `L`.
  have hex : ∃ (i₁ i₂ : ℕ) (h1 : i₁ < L.length) (h2 : i₂ < L.length),
      i₁ < i₂ ∧ W.M.σ.SameCycle (L[i₁]'h1) (L[i₂]'h2) := by
    unfold SimpleOuter at hnsimp; push Not at hnsimp
    obtain ⟨a, b, ha, hb, hσ, hne⟩ := hnsimp
    obtain ⟨i₁, h1, ha_eq⟩ :=
      List.getElem_of_mem ((mem_orbitList_iff_sameCycle W.M.φ W.d₀ a).mpr ha)
    obtain ⟨i₂, h2, hb_eq⟩ :=
      List.getElem_of_mem ((mem_orbitList_iff_sameCycle W.M.φ W.d₀ b).mpr hb)
    have hij : i₁ ≠ i₂ := fun h ↦ hne (by subst h; exact ha_eq.symm.trans hb_eq)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨i₁, i₂, h1, h2, hlt, by rw [ha_eq, hb_eq]; exact hσ⟩
    · exact ⟨i₂, i₁, h2, h1, hgt, by rw [ha_eq, hb_eq]; exact hσ.symm⟩
  obtain ⟨i₁, i₂, h1, h2, hi12, hσ12⟩ := hex
  set d₁ := L[i₁]'h1
  set d₂ := L[i₂]'h2
  have hd1_eq : (W.M.φ ^ i₁) W.d₀ = d₁ := (orbitList_getElem W.M.φ W.d₀ i₁ h1).symm
  have hd2_eq : (W.M.φ ^ i₂) W.d₀ = d₂ := (orbitList_getElem W.M.φ W.d₀ i₂ h2).symm
  have hd1_sc : W.M.φ.SameCycle W.d₀ d₁ := ⟨(i₁ : ℤ), by rw [zpow_natCast, hd1_eq]⟩
  have hd2_sc : W.M.φ.SameCycle W.d₀ d₂ := ⟨(i₂ : ℤ), by rw [zpow_natCast, hd2_eq]⟩
  have hne12 : d₂ ≠ d₁ := by
    intro h
    have hnd := (List.nodup_iff_injective_getElem.mp (orbitList_nodup W.M.φ W.d₀))
    have := congrArg Fin.val (@hnd ⟨i₂, h2⟩ ⟨i₁, h1⟩ h)
    dsimp only at this
    omega
  -- Apply `splitVertexMap W.M d₂ d₁` so
  -- `orbitList W.M.φ d₁ = orbitList S.φ d₁ ++ orbitList S.φ d₂`!
  set S := splitVertexMap W.M d₂ d₁
  obtain ⟨hSP, _, hdis, horb_split, horb_other⟩ :=
    splitVertexMap_props W.M W.hP W.hC hne12 (hd2_sc.symm.trans hd1_sc) hσ12.symm
  -- Because `W.NoOuterBridge`, `S` has NO degree-1 vertices (`∀ x, 2 ≤ orbitLen S.σ x`)!
  have hS_deg2 : ∀ x : S.D, 2 ≤ orbitLen S.σ x := by
    intro x
    let x₀ : W.M.D := x
    by_contra hlt2
    have hlen1 : orbitLen S.σ x = 1 := by have := orbitLen_pos S.σ x; omega
    have hfix : S.σ x = x := (orbitLen_eq_one_iff S.σ x).mp hlen1
    change W.M.σ (swap (W.M.σ.symm d₂) (W.M.σ.symm d₁) x₀) = x₀ at hfix
    by_cases hx1 : x₀ = W.M.σ.symm d₂
    · rw [hx1, swap_apply_left, W.M.σ.apply_symm_apply] at hfix
      have hσ_d1 : W.M.σ d₁ = d₂ := by
        have := congrArg W.M.σ hfix; rw [W.M.σ.apply_symm_apply] at this; exact this
      have hαd1_out : W.M.φ.SameCycle W.d₀ (W.M.α d₁) := by
        have hφ_αd1 : W.M.φ (W.M.α d₁) = d₂ := by
          change W.M.σ (W.M.α (W.M.α d₁)) = d₂; rw [W.M.α_invol]; exact hσ_d1
        exact hd2_sc.trans (Perm.SameCycle.symm ⟨(1 : ℤ), by rw [zpow_one]; exact hφ_αd1⟩)
      exact hnb d₁ hd1_sc hαd1_out
    · by_cases hx2 : x₀ = W.M.σ.symm d₁
      · rw [hx2, swap_apply_right, W.M.σ.apply_symm_apply] at hfix
        have hσ_d2 : W.M.σ d₂ = d₁ := by
          have := congrArg W.M.σ hfix; rw [W.M.σ.apply_symm_apply] at this; exact this
        have hαd2_out : W.M.φ.SameCycle W.d₀ (W.M.α d₂) := by
          have hφ_αd2 : W.M.φ (W.M.α d₂) = d₁ := by
            change W.M.σ (W.M.α (W.M.α d₂)) = d₁; rw [W.M.α_invol]; exact hσ_d2
          exact hd1_sc.trans (Perm.SameCycle.symm ⟨(1 : ℤ), by rw [zpow_one]; exact hφ_αd2⟩)
        exact hnb d₂ hd2_sc hαd2_out
      · rw [swap_apply_of_ne_of_ne hx1 hx2] at hfix
        have := (orbitLen_eq_one_iff W.M.σ x₀).mpr hfix
        have := W.hdeg2 x₀; omega
  -- Identify `orbitList S.φ d₁ = (L.drop i₁).take (i₂ - i₁)`!
  set B_list := (L.drop i₁).take (i₂ - i₁)
  have hL_decomp : L = L.take i₁ ++ B_list ++ L.drop i₂ := by
    have hsub : L.drop i₁ = B_list ++ L.drop i₂ := by
      rw [← List.take_append_drop (i₂ - i₁) (L.drop i₁), List.drop_drop]
      congr 1; congr 1; omega
    rw [List.append_assoc, ← hsub, List.take_append_drop]
  have horb_S_d1 : orbitList S.φ d₁ = B_list := by
    let L1 : List W.M.D := orbitList S.φ d₁
    let L2 : List W.M.D := orbitList S.φ d₂
    let R_list : List W.M.D := L.drop i₂ ++ L.take i₁
    have hrot_d1 : orbitList W.M.φ d₁ = B_list ++ R_list := by
      rw [← hd1_eq, orbitList_pow_eq_rotateList]
      change rotateList L i₁ = B_list ++ R_list
      unfold rotateList
      have hneL : L.isEmpty = false := List.isEmpty_eq_false_iff.mpr (orbitList_ne_nil _ _)
      have hm : i₁ % L.length = i₁ := Nat.mod_eq_of_lt h1
      simp only [hneL, Bool.false_eq_true, ↓reduceIte, hm]
      have hsub : L.drop i₁ = B_list ++ L.drop i₂ := by
        rw [← List.take_append_drop (i₂ - i₁) (L.drop i₁), List.drop_drop]
        congr 1; congr 1; omega
      change L.drop i₁ ++ L.take i₁ = _
      rw [hsub, List.append_assoc]
    have heq_both : L1 ++ L2 = B_list ++ R_list := horb_split.symm.trans hrot_d1
    have hpos_L2 : 0 < L2.length := List.length_pos_iff.mpr (orbitList_ne_nil S.φ d₂)
    have hpos_R : 0 < R_list.length := by simp [R_list]; omega
    have hbd_L : L1.length < (L1 ++ L2).length := by simp only [List.length_append]; omega
    have hbd_B : B_list.length < (B_list ++ R_list).length := by
      simp only [List.length_append]; omega
    have hlen_both : L1.length + L2.length = B_list.length + R_list.length := by
      have := congrArg List.length heq_both; simpa only [List.length_append] using this
    have hbd_L' : L1.length < (B_list ++ R_list).length := by
      simp only [List.length_append]; omega
    have hidx_L : (L1 ++ L2)[L1.length]'hbd_L = d₂ := by
      simp only [List.getElem_append_right (le_refl _), Nat.sub_self]
      exact (orbitList_getElem S.φ d₂ 0 hpos_L2).trans rfl
    have hidx_R : (B_list ++ R_list)[B_list.length]'hbd_B = d₂ := by
      simp only [List.getElem_append_right (le_refl _), Nat.sub_self, R_list]
      have h0 : 0 < (L.drop i₂).length := by simp; omega
      simp only [List.getElem_append_left h0, List.getElem_drop, add_zero]
      rfl
    have hlen_eq : L1.length = B_list.length := by
      by_contra hne
      have hnd := orbitList_nodup W.M.φ d₁
      rw [hrot_d1, List.nodup_iff_injective_getElem] at hnd
      have h1' : (B_list ++ R_list)[L1.length]'hbd_L' = d₂ :=
        (List.getElem_of_eq heq_both hbd_L).symm.trans hidx_L
      have := @hnd ⟨L1.length, hbd_L'⟩ ⟨B_list.length, hbd_B⟩ (h1'.trans hidx_R.symm)
      exact hne (congrArg Fin.val this)
    have hL1_eq : L1 = B_list := by
      rcases List.append_eq_append_iff.mp heq_both with ⟨a, ha1, _⟩ | ⟨a, ha1, _⟩
      · have ha_nil : a = [] := List.eq_nil_of_length_eq_zero (by
          have := congrArg List.length ha1; rw [List.length_append] at this; omega)
        rw [ha_nil, List.append_nil] at ha1; exact ha1.symm
      · have ha_nil : a = [] := List.eq_nil_of_length_eq_zero (by
          have := congrArg List.length ha1; rw [List.length_append] at this; omega)
        rw [ha_nil, List.append_nil] at ha1; exact ha1
    exact hL1_eq
  -- Restrict `S` to `d₁`'s component `M₁ := S.restrictComp d₁S`!
  let d₁S : S.D := d₁
  let d₂S : S.D := d₂
  set M₁ := S.restrictComp d₁S
  obtain ⟨hP₁, hC₁⟩ := S.isPlanar_restrictComp hSP d₁S
  let d₁' : M₁.D := ⟨d₁S, Relation.EqvGen.refl _⟩
  have horb_M1 : ∀ z : M₁.D, (orbitList M₁.φ z).map (fun t : M₁.D ↦ t.1) = orbitList S.φ z.1 := by
    intro z
    have hpow : ∀ k : ℕ, ((M₁.φ ^ k) z).1 = (S.φ ^ k) z.1 := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, ← ih]; rfl
    have hlen : orbitLen M₁.φ z = orbitLen S.φ z.1 := by
      apply le_antisymm
      · exact orbitLen_le_of_pow_eq _ _ (orbitLen_pos S.φ z.1)
          (Subtype.ext (by rw [hpow, pow_orbitLen_eq]))
      · exact orbitLen_le_of_pow_eq _ _ (orbitLen_pos _ _) (by rw [← hpow, pow_orbitLen_eq])
    apply List.ext_getElem
    · rw [List.length_map, orbitList_length, orbitList_length, hlen]
    · intro k _ _; rw [List.getElem_map, orbitList_getElem, orbitList_getElem, hpow]
  have hdeg2_M1 : ∀ z : M₁.D, 2 ≤ orbitLen M₁.σ z := by
    intro z
    have hpow : ∀ k : ℕ, ((M₁.σ ^ k) z).1 = (S.σ ^ k) z.1 := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, ← ih]; rfl
    have hlen : orbitLen M₁.σ z = orbitLen S.σ z.1 := by
      apply le_antisymm
      · exact orbitLen_le_of_pow_eq _ _ (orbitLen_pos S.σ z.1)
          (Subtype.ext (by rw [hpow, pow_orbitLen_eq]))
      · exact orbitLen_le_of_pow_eq _ _ (orbitLen_pos _ _) (by rw [← hpow, pow_orbitLen_eq])
    rw [hlen]; exact hS_deg2 z.1
  have hM1_inner : ∀ z : M₁.D, ¬ M₁.φ.SameCycle d₁' z →
      ¬ W.M.φ.SameCycle W.d₀ z.1 ∧
      (orbitList M₁.φ z).map (fun t : M₁.D ↦ (t.1 : W.M.D)) = orbitList W.M.φ z.1 := by
    intro z hz
    have hnot_d0 : ¬ W.M.φ.SameCycle W.d₀ z.1 := by
      intro hsc
      have hmem : (z.1 : W.M.D) ∈ orbitList W.M.φ d₁ :=
        (mem_orbitList_iff_sameCycle W.M.φ d₁ z.1).mpr (hd1_sc.symm.trans hsc)
      rw [horb_split] at hmem
      have hmem' : z.1 ∈ orbitList S.φ d₁ ++ orbitList S.φ d₂ := hmem
      rw [List.mem_append] at hmem'
      rcases hmem' with h1' | h2'
      · rw [← horb_M1 d₁', List.mem_map] at h1'
        obtain ⟨w, hw, hweq⟩ := h1'
        have : w = z := Subtype.ext hweq
        subst this
        exact hz ((mem_orbitList_iff_sameCycle M₁.φ d₁' w).mp hw)
      · have hsc2 : S.φ.SameCycle d₂ z.1 := (mem_orbitList_iff_sameCycle S.φ d₂ z.1).mp h2'
        exact hdis (Relation.EqvGen.trans _ _ _ (S.sameComp_of_sameCycle_φ hsc2) z.2.symm)
    refine ⟨hnot_d0, ?_⟩
    exact (horb_M1 z).trans (horb_other z.1 (fun h ↦ hnot_d0 (hd2_sc.trans h)))
  let emb : M₁.D → W.M.D := fun t ↦ t.1
  have hmap_emb : ∀ l : List M₁.D, l.map (fun t : M₁.D ↦ W.wlab t.1) = (l.map emb).map W.wlab := by
    intro l; induction l with
    | nil => rfl
    | cons a t ih => rw [List.map_cons, List.map_cons, List.map_cons, ih]
  let W' : WeightedMap R :=
    { M := M₁
      hP := hP₁
      hC := hC₁
      d₀ := d₁'
      wlab := fun z ↦ W.wlab z.1
      hwlab_ne := fun z ↦ W.hwlab_ne z.1
      hwlab_α := fun z ↦ W.hwlab_α z.1
      hdeg2 := hdeg2_M1
      hinner := fun z hz ↦ by
        obtain ⟨hnot_d0, horb_eq⟩ := hM1_inner z hz
        rw [hmap_emb, show (orbitList M₁.φ z).map emb = orbitList W.M.φ z.1 from horb_eq]
        exact W.hinner z.1 hnot_d0
      hred := fun e he hαe ↦ by
        obtain ⟨he_d0, horb_e⟩ := hM1_inner e he
        obtain ⟨hαe_d0, horb_αe⟩ := hM1_inner (M₁.α e) hαe
        have hφαe : ¬ M₁.φ.SameCycle d₁' (M₁.φ (M₁.α e)) := fun h ↦
          hαe (h.trans (Perm.SameCycle.symm (Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl)))
        obtain ⟨_, horb_φαe⟩ := hM1_inner (M₁.φ (M₁.α e)) hφαe
        have hφαe_val : emb (M₁.φ (M₁.α e)) = W.M.φ (W.M.α (emb e)) := by
          let x : W.M.D := emb e
          change W.M.σ (swap (W.M.σ.symm d₂) (W.M.σ.symm d₁) (W.M.α (W.M.α x))) =
            W.M.σ (W.M.α (W.M.α x))
          rw [W.M.α_invol]
          have hne1 : x ≠ W.M.σ.symm d₂ := by
            intro h
            have hφ : W.M.φ (W.M.α x) = d₂ := by
              change W.M.σ (W.M.α (W.M.α x)) = d₂
              rw [W.M.α_invol, h, W.M.σ.apply_symm_apply]
            exact hαe_d0 (hd2_sc.trans (Perm.SameCycle.symm ⟨(1 : ℤ), by rw [zpow_one]; exact hφ⟩))
          have hne2 : x ≠ W.M.σ.symm d₁ := by
            intro h
            have hφ : W.M.φ (W.M.α x) = d₁ := by
              change W.M.σ (W.M.α (W.M.α x)) = d₁
              rw [W.M.α_invol, h, W.M.σ.apply_symm_apply]
            exact hαe_d0 (hd1_sc.trans (Perm.SameCycle.symm ⟨(1 : ℤ), by rw [zpow_one]; exact hφ⟩))
          rw [swap_apply_of_ne_of_ne hne1 hne2]
        have hmap1 : (orbitList M₁.φ e).map (fun t : M₁.D ↦ W.wlab t.1) =
            (orbitList W.M.φ (emb e)).map W.wlab := by
          rw [hmap_emb, show (orbitList M₁.φ e).map emb = orbitList W.M.φ (emb e) from horb_e]
        have hmap2 : (orbitList M₁.φ (M₁.φ (M₁.α e))).map (fun t : M₁.D ↦ W.wlab t.1) =
            (orbitList W.M.φ (W.M.φ (W.M.α (emb e)))).map W.wlab := by
          rw [hmap_emb,
            show (orbitList M₁.φ (M₁.φ (M₁.α e))).map emb =
              orbitList W.M.φ (emb (M₁.φ (M₁.α e))) from horb_φαe,
            hφαe_val]
        change ((orbitList M₁.φ e).map (fun t : M₁.D ↦ W.wlab t.1)).flatten ≠
          wordInv ((orbitList M₁.φ (M₁.φ (M₁.α e))).map (fun t : M₁.D ↦ W.wlab t.1)).flatten
        rw [hmap1, hmap2]
        exact W.hred e.1 he_d0 hαe_d0 }
  -- Strictly smaller because `d₂ ∉ M₁.D`!
  have hcard_lt : Fintype.card W'.M.D < Fintype.card W.M.D := by
    have hlt : (Finset.univ.filter fun t : S.D ↦ S.SameComp d₁S t).card <
        (Finset.univ : Finset S.D).card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_univ _, fun heq ↦ hdis ?_⟩
      have hm : d₂S ∈ Finset.univ.filter fun t : S.D ↦ S.SameComp d₁S t := by
        rw [heq]; exact Finset.mem_univ d₂S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact hm.symm
    have h1 : Fintype.card M₁.D = (Finset.univ.filter fun t : S.D ↦ S.SameComp d₁S t).card := by
      change Fintype.card { t : S.D // S.SameComp d₁S t } = _
      rw [Fintype.card_subtype]
    have h2 : Fintype.card S.D = Fintype.card W.M.D := rfl
    change Fintype.card M₁.D < Fintype.card W.M.D
    rw [h1, ← h2]
    exact hlt
  refine ⟨W', hcard_lt, ((L.take i₁).map W.wlab).flatten, ((L.drop i₂).map W.wlab).flatten, ?_⟩
  have hfw' : W'.faceWord W'.d₀ = (B_list.map W.wlab).flatten := by
    unfold faceWord W'; dsimp only
    rw [hmap_emb, show (orbitList M₁.φ d₁').map emb = B_list from (horb_M1 d₁').trans horb_S_d1]
  rw [hfw']
  unfold faceWord
  conv_lhs => rw [show orbitList W.M.φ W.d₀ = L from rfl, hL_decomp]
  simp [List.map_append, List.flatten_append, List.append_assoc]

/-! ### Section 5: Strong Greendlinger Theorem on Weighted Maps -/

/-- Strong Greendlinger theorem for arbitrary `WeightedMap R` under `C'(λ)` (`λ ≤ 1/6`):
produces a contiguous subword `α` of `W.faceWord W.d₀` with `α <+: r ∈ Symmetrized R` and
`(1 - 3λ)|r| < |α|`. -/
theorem greendlinger_weightedMap {n : ℕ} {R : List (Word n)} {lam : ℚ}
    (hlam : lam ≤ 1 / 6) (hcp : SatisfiesCPrime R lam) :
    ∀ (m : ℕ) (W : WeightedMap R), Fintype.card W.M.D = m →
      ∃ r ∈ Symmetrized R, ∃ p α s : Word n,
        W.faceWord W.d₀ = p ++ α ++ s ∧ α <+: r ∧
        (1 - 3 * lam) * (r.length : ℚ) < (α.length : ℚ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro W hm
    by_cases hnb : W.NoOuterBridge
    · by_cases hsimp : W.SimpleOuter
      · exact greendlinger_simple hlam hcp W hnb hsimp
      · obtain ⟨W', hlt, p₀, s₀, hsplit⟩ := W.reduce_cutVertex hnb hsimp
        obtain ⟨r, hr, p₁, α, s₁, hsplit', hpref, hlen⟩ :=
          ih (Fintype.card W'.M.D) (by omega) W' rfl
        refine ⟨r, hr, p₀ ++ p₁, α, s₁ ++ s₀, ?_, hpref, hlen⟩
        rw [hsplit, hsplit']; simp [List.append_assoc]
    · obtain ⟨W', hlt, p₀, s₀, hsplit⟩ := W.reduce_bridge hnb
      obtain ⟨r, hr, p₁, α, s₁, hsplit', hpref, hlen⟩ :=
        ih (Fintype.card W'.M.D) (by omega) W' rfl
      refine ⟨r, hr, p₀ ++ p₁, α, s₁ ++ s₀, ?_, hpref, hlen⟩
      rw [hsplit, hsplit']; simp [List.append_assoc]

end WeightedMap

/-! ### Section 6: Greendlinger's Lemma -/

/-- Greendlinger's lemma (Lyndon–Schupp Ch. V, Thm. 4.5) for finite `C'(λ)` presentations with
`λ ≤ 1/6`: every nonempty cyclically reduced word evaluating to `1` in `PresGroup R` contains,
up to cyclic rotation, more than `1 - 3λ` of some symmetrized relator. -/
theorem greendlinger_lemma {n : ℕ} (R : List (Word n)) (lam : ℚ)
    (hlam : lam ≤ 1 / 6) (hcp : SatisfiesCPrime R lam)
    (w : Word n) (hne : w ≠ []) (hcr : IsCyclicallyReduced w)
    (htriv : evalWord R w = 1) :
    ∃ r ∈ Symmetrized R, ∃ k : ℕ, ∃ α : Word n,
      α <+: rotateWord w k ∧ α <+: r ∧ (1 - 3 * lam) * (r.length : ℚ) < (α.length : ℚ) := by
  obtain ⟨Δ, hred, k, hk⟩ := VKDiagram.exists_reduced_vkDiagram hcp.2.1 hne hcr htriv
  let W := WeightedMap.ofReducedVK Δ hred
  obtain ⟨r, hr, p, α, s, hsplit, hpref, hlen⟩ :=
    WeightedMap.greendlinger_weightedMap hlam hcp (Fintype.card W.M.D) W rfl
  have hrot_eq : rotateWord w k = p ++ α ++ s := by
    rw [← hk]
    change Δ.faceWord Δ.d₀ = p ++ α ++ s
    rw [← WeightedMap.ofReducedVK_faceWord Δ hred Δ.d₀]
    exact hsplit
  refine ⟨r, hr, k + p.length, α, ?_, hpref, hlen⟩
  have hrot2 : rotateWord w (k + p.length) = α ++ s ++ p := by
    rw [rotateWord_eq_rotateList, ← rotateList_rotateList,
      show rotateList w k = rotateWord w k from (rotateWord_eq_rotateList w k).symm, hrot_eq]
    unfold rotateList
    have hne' : (p ++ α ++ s).isEmpty = false := by
      have : p ++ α ++ s ≠ [] := by
        rw [← hrot_eq, rotateWord_eq_rotateList]
        intro hnil
        have := congrArg List.length hnil
        rw [rotateList_length, List.length_nil] at this
        exact hne (List.eq_nil_of_length_eq_zero this)
      exact List.isEmpty_eq_false_iff.mpr this
    simp only [hne', Bool.false_eq_true, ↓reduceIte]
    have hα_pos : 0 < α.length := by
      by_contra h0
      have hα0 : (α.length : ℚ) = 0 := by exact_mod_cast (show α.length = 0 by omega)
      have hr_pos : (0 : ℚ) < (r.length : ℚ) := by
        obtain ⟨r₀, hr₀, j, rfl | rfl⟩ := hr
        · rw [rotateWord_eq_rotateList, rotateList_length]
          exact_mod_cast List.length_pos_iff.mpr (hcp.2.1 r₀ hr₀).1
        · rw [rotateWord_eq_rotateList, rotateList_length, wordInv_length]
          exact_mod_cast List.length_pos_iff.mpr (hcp.2.1 r₀ hr₀).1
      nlinarith
    have hmod : p.length % (p ++ α ++ s).length = p.length :=
      Nat.mod_eq_of_lt (by simp; omega)
    rw [hmod]
    change (p ++ α ++ s).drop p.length ++ (p ++ α ++ s).take p.length = α ++ s ++ p
    simp only [List.append_assoc, List.drop_left, List.take_left]
  rw [hrot2, List.append_assoc]
  exact List.prefix_append _ _

end Ivanov.Proof
