/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.SmallCancellation.Ivanov.VKDiagram

/-!
# Inner-Face Cancellation and Reduced van Kampen Diagrams

This file proves `cancel_inner_faces` (deleting a shared edge between two inverse inner faces and
folding the resulting trivial face shut) and `exists_reduced_vkDiagram` (every nontrivial cyclically
reduced word evaluating to `1` in `PresGroup R` bounds a reduced planar van Kampen diagram).
-/

@[expose] public section

namespace Ivanov.Proof

open Equiv Classify Ivanov

namespace VKDiagram

/-- Helper structure for inner-face cancellation: a connected planar labeled map with outer face
`d₀` and at most one distinguished "bad" inner face `d_bad` whose word evaluates to `1` in
`FreeGroup (Fin n)`, while every other inner face reads a word in `Symmetrized R`. -/
private structure BadFaceDiagram {n : ℕ} (R : List (Word n)) where
  M : CombMap
  hP : M.IsPlanar
  hC : M.numComps = 1
  d₀ : M.D
  d_bad : M.D
  hbad_ne : ¬ M.φ.SameCycle d₀ d_bad
  lab : M.D → Fin n × Bool
  hlab_α : ∀ d : M.D, lab (M.α d) = invLetter (lab d)
  hbad_triv : FreeGroup.mk ((orbitList M.φ d_bad).map lab) = 1
  hinner : ∀ d : M.D, ¬ M.φ.SameCycle d₀ d → ¬ M.φ.SameCycle d_bad d →
    (orbitList M.φ d).map lab ∈ Symmetrized R

/-- Folding a single trivial inner face `d_bad` completely shut produces a genuine `VKDiagram R`
with strictly fewer faces and the exact same outer face word! -/
private lemma fold_bad_face_shut {n : ℕ} {R : List (Word n)} :
    ∀ (m : ℕ) (B : BadFaceDiagram R), Fintype.card B.M.D = m →
      ∃ Δ' : VKDiagram R,
        Δ'.M.numFaces < B.M.numFaces ∧
        Δ'.outerWord = (orbitList B.M.φ B.d₀).map B.lab := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro B hm
    -- Since `FreeGroup.mk ((orbitList B.M.φ B.d_bad).map B.lab) = 1` and the word is nonempty,
    -- it is not freely reduced, so some `x` on `d_bad`'s face has `lab (φ x) = invLetter (lab x)`.
    have hex_pair : ∃ x : B.M.D, B.M.φ.SameCycle B.d_bad x ∧
        B.lab (B.M.φ x) = invLetter (B.lab x) := by
      set u := (orbitList B.M.φ B.d_bad).map B.lab
      have hne : u ≠ [] := by simp [u, orbitList_ne_nil]
      have hnot_fr : ¬ IsFreelyReduced u := by
        intro hfr
        have h1 := freeGroup_toWord_mk_of_isFreelyReduced hfr
        rw [B.hbad_triv, FreeGroup.toWord_one] at h1
        exact hne h1.symm
      unfold IsFreelyReduced at hnot_fr
      push Not at hnot_fr
      obtain ⟨i, hi, hinv⟩ := hnot_fr
      have htrue : isInvLetter u[i] u[i + 1] = true := by
        cases h : isInvLetter u[i] u[i + 1]
        · exact absurd h hinv
        · rfl
      refine ⟨(B.M.φ ^ i) B.d_bad, ⟨(i : ℤ), by rw [zpow_natCast]⟩, ?_⟩
      have h1 : u[i] = B.lab ((B.M.φ ^ i) B.d_bad) := by
        simp [u, orbitList_getElem]
      have h2 : u[i + 1] = B.lab (B.M.φ ((B.M.φ ^ i) B.d_bad)) := by
        simp [u, orbitList_getElem, pow_succ', Perm.mul_apply]
      rw [h1, h2, isInvLetter_iff] at htrue
      exact htrue
    obtain ⟨x, hx_sc, hlab_inv⟩ := hex_pair
    set y := B.M.φ x
    have hyx : y ≠ x := fun h ↦ invLetter_ne_self (B.lab x) (by rw [← hlab_inv, h])
    have hx_ne_d0 : ¬ B.M.φ.SameCycle B.d₀ x := fun h ↦ B.hbad_ne (h.trans hx_sc.symm)
    have hy_ne_d0 : ¬ B.M.φ.SameCycle B.d₀ y := fun h ↦
      hx_ne_d0 (h.trans (Perm.SameCycle.symm (Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl)))
    have hd0_ne_x : B.d₀ ≠ x := fun h ↦ hx_ne_d0 (h ▸ Perm.SameCycle.rfl)
    have hd0_ne_y : B.d₀ ≠ y := fun h ↦ hy_ne_d0 (h ▸ Perm.SameCycle.rfl)
    by_cases hyα : y = B.M.α x
    · -- Spur into `d_bad`: since `d₀` is on another face, `2 < |D|` and `orbitLen φ x ≥ 3`.
      have hlen_ge3 : 3 ≤ orbitLen B.M.φ x := by
        by_contra hlt
        have hpos := orbitLen_pos B.M.φ x
        have hne1 : orbitLen B.M.φ x ≠ 1 := fun h1 ↦ hyx ((orbitLen_eq_one_iff _ _).mp h1)
        have hlen2 : orbitLen B.M.φ x = 2 := by omega
        -- If `orbitLen φ x = 2` and `φ x = α x`, then `φ (α x) = x`, so `σ x = x`, `σ (α x) = α x`,
        -- making `{x, α x}` an isolated component, contradicting `B.hC = 1` and `d₀ ∉ {x, α x}`!
        have hφ2 : B.M.φ (B.M.α x) = x := by
          have h1 := pow_orbitLen_eq B.M.φ x
          rw [hlen2, pow_two, Perm.mul_apply] at h1
          rwa [show B.M.φ x = B.M.α x from hyα] at h1
        have hσx : B.M.σ x = x := by
          have : B.M.σ (B.M.α (B.M.α x)) = x := hφ2
          rwa [B.M.α_invol] at this
        have hσαx : B.M.σ (B.M.α x) = B.M.α x := hyα
        have hcomp_eq : ∀ a, B.M.SameComp x a → a = x ∨ a = B.M.α x := by
          intro a ha
          have hP : ∀ u v, B.M.SameComp u v → ((u = x ∨ u = B.M.α x) ↔ (v = x ∨ v = B.M.α x)) := by
            intro u v huv; induction huv with
            | rel p q hpq =>
              rcases hpq with rfl | rfl
              · constructor
                · rintro (rfl | rfl)
                  · exact Or.inr rfl
                  · exact Or.inl (B.M.α_invol x)
                · rintro (h | h)
                  · exact Or.inr (B.M.α.injective (h.trans (B.M.α_invol x).symm))
                  · exact Or.inl (B.M.α.injective h)
              · constructor
                · rintro (rfl | rfl)
                  · exact Or.inl hσx
                  · exact Or.inr hσαx
                · rintro (h | h)
                  · exact Or.inl (B.M.σ.injective (h.trans hσx.symm))
                  · exact Or.inr (B.M.σ.injective (h.trans hσαx.symm))
            | refl _ => exact Iff.rfl
            | symm _ _ _ ih => exact ih.symm
            | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
          exact (hP x a ha).mp (Or.inl rfl)
        have hsc0 : B.M.SameComp x B.d₀ := by
          classical
          obtain ⟨q0, hq0⟩ := Fintype.card_eq_one_iff.mp B.hC
          exact Quotient.exact ((hq0 _).trans (hq0 _).symm)
        rcases hcomp_eq B.d₀ hsc0 with h1 | h2
        · exact hd0_ne_x h1
        · exact hd0_ne_y (h2.trans hyα.symm)
      have hgt2 : 2 < Fintype.card B.M.D := by
        have hle : (orbitList B.M.φ x).length ≤ Fintype.card B.M.D := by
          rw [← List.toFinset_card_of_nodup (orbitList_nodup B.M.φ x)]
          exact Finset.card_le_univ _
        rw [orbitList_length] at hle; omega
      obtain ⟨hP', hC', hF', horb'⟩ := deleteEdge_spur_props B.M B.hP B.hC x hyα hgt2
      set d_next := B.M.φ y
      have hdn_ne_x : d_next ≠ x := by
        intro h
        have h2 : (B.M.φ ^ 2) x = x := by rw [pow_two, Perm.mul_apply]; exact h
        have hle := orbitLen_le_of_pow_eq B.M.φ x (by decide) h2
        omega
      have hdn_ne_y : d_next ≠ y := fun h ↦ hyx (B.M.φ.injective h)
      have hdn_sc : B.M.φ.SameCycle x d_next := ⟨(2 : ℤ), by rw [zpow_two, Perm.mul_apply]⟩
      let d₀' : (B.M.deleteEdge x).D :=
        ⟨⟨B.d₀, hd0_ne_x⟩, fun h ↦ hd0_ne_y (by rw [hyα]; exact congrArg Subtype.val h)⟩
      let d_bad' : (B.M.deleteEdge x).D :=
        ⟨⟨d_next, hdn_ne_x⟩, fun h ↦ hdn_ne_y (by rw [hyα]; exact congrArg Subtype.val h)⟩
      have hfilt_other : ∀ z : (B.M.deleteEdge x).D, ¬ B.M.φ.SameCycle x z.1.1 →
          (orbitList (B.M.deleteEdge x).φ z).map (fun t ↦ B.lab t.1.1) =
            (orbitList B.M.φ z.1.1).map B.lab := by
        intro z hnot
        have hfe : (orbitList B.M.φ z.1.1).filter (fun d ↦ d ≠ x ∧ d ≠ B.M.α x) =
            orbitList B.M.φ z.1.1 :=
          List.filter_eq_self.mpr fun a ha ↦ by
            rw [decide_eq_true_iff]
            refine ⟨fun hax ↦ hnot ((mem_orbitList_iff_sameCycle _ _ _).mp (hax ▸ ha)).symm,
              fun haα ↦ hnot (Perm.SameCycle.trans ⟨(1 : ℤ), by rw [zpow_one]; exact hyα⟩
                ((mem_orbitList_iff_sameCycle B.M.φ z.1.1 (B.M.α x)).mp (haα ▸ ha)).symm)⟩
        calc (orbitList (B.M.deleteEdge x).φ z).map (fun t : (B.M.deleteEdge x).D ↦ B.lab t.1.1)
            = ((orbitList (B.M.deleteEdge x).φ z).map (fun t : (B.M.deleteEdge x).D ↦ t.1.1)).map
                B.lab := by rw [List.map_map]; rfl
          _ = (orbitList B.M.φ z.1.1).map B.lab := by rw [horb' z, hfe]
      have hbad_triv' : FreeGroup.mk ((orbitList (B.M.deleteEdge x).φ d_bad').map
          (fun t ↦ B.lab t.1.1)) = 1 := by
        have hmap_bad : (orbitList (B.M.deleteEdge x).φ d_bad').map
            (fun t : (B.M.deleteEdge x).D ↦ B.lab t.1.1) =
            ((orbitList B.M.φ d_next).filter (fun d ↦ d ≠ x ∧ d ≠ B.M.φ x)).map B.lab := by
          calc (orbitList (B.M.deleteEdge x).φ d_bad').map
                (fun t : (B.M.deleteEdge x).D ↦ B.lab t.1.1)
              = ((orbitList (B.M.deleteEdge x).φ d_bad').map
                  (fun t : (B.M.deleteEdge x).D ↦ t.1.1)).map B.lab := by rw [List.map_map]; rfl
            _ = ((orbitList B.M.φ d_next).filter (fun d ↦ d ≠ x ∧ d ≠ B.M.φ x)).map B.lab := by
                  rw [horb' d_bad']
                  change ((orbitList B.M.φ d_next).filter
                    (fun d ↦ d ≠ x ∧ d ≠ B.M.α x)).map B.lab = _
                  rw [← hyα]
        rw [hmap_bad]
        obtain ⟨g, hg⟩ := freeGroup_conj_filter_pair B.M.φ B.lab x d_next hyx hlab_inv
          hdn_sc hdn_ne_x hdn_ne_y
        rw [hg]
        -- `orbitList B.M.φ d_next` is a rotation of `orbitList B.M.φ B.d_bad` (trivial in `F_n`).
        obtain ⟨k, hk⟩ := (hx_sc.trans hdn_sc).exists_nat_pow_eq
        have hrot : (orbitList B.M.φ d_next).map B.lab =
            rotateList ((orbitList B.M.φ B.d_bad).map B.lab) k := by
          rw [← hk, orbitList_pow_eq_rotateList, ← rotateList_map]
        rw [hrot]; unfold rotateList
        set u := (orbitList B.M.φ B.d_bad).map B.lab
        have hu_ne : u.isEmpty = false := by simp [u, orbitList_ne_nil]
        simp only [hu_ne, Bool.false_eq_true, ↓reduceIte]
        set t := k % u.length
        have hsp : FreeGroup.mk u = FreeGroup.mk (u.take t) * FreeGroup.mk (u.drop t) := by
          rw [FreeGroup.mul_mk, List.take_append_drop]
        have h1 : FreeGroup.mk (u.drop t ++ u.take t) = 1 := by
          rw [← FreeGroup.mul_mk]
          have h2 : FreeGroup.mk (u.take t) * FreeGroup.mk (u.drop t) = 1 := by
            rw [← hsp]; exact B.hbad_triv
          have h3 : FreeGroup.mk (u.drop t) = (FreeGroup.mk (u.take t))⁻¹ :=
            eq_inv_of_mul_eq_one_right h2
          rw [h3, inv_mul_cancel]
        rw [h1]; group
      let B' : BadFaceDiagram R :=
        { M := B.M.deleteEdge x
          hP := hP'
          hC := hC'
          d₀ := d₀'
          d_bad := d_bad'
          hbad_ne := by
            intro hsc
            have hmem := (mem_orbitList_iff_sameCycle _ _ _).mpr hsc
            have hmem' : d_next ∈ (orbitList (B.M.deleteEdge x).φ d₀').map (fun t ↦ t.1.1) :=
              List.mem_map_of_mem hmem
            rw [horb' d₀', List.mem_filter, mem_orbitList_iff_sameCycle] at hmem'
            exact hx_ne_d0 (hmem'.1.trans hdn_sc.symm)
          lab := fun t ↦ B.lab t.1.1
          hlab_α := fun t ↦ B.hlab_α t.1.1
          hbad_triv := hbad_triv'
          hinner := by
            intro z hz0 hzbad
            have hnot_x : ¬ B.M.φ.SameCycle x z.1.1 := by
              intro hsc
              apply hzbad
              have hmem : z.1.1 ∈ (orbitList B.M.φ d_next).filter
                  (fun d ↦ d ≠ x ∧ d ≠ B.M.α x) := by
                rw [List.mem_filter, mem_orbitList_iff_sameCycle, decide_eq_true_iff]
                exact ⟨hdn_sc.symm.trans hsc, z.1.2, fun h ↦ z.2 (Subtype.ext h)⟩
              rw [← horb' d_bad', List.mem_map] at hmem
              obtain ⟨w', hw', hweq⟩ := hmem
              have : w' = z := Subtype.ext (Subtype.ext hweq)
              subst this
              exact (mem_orbitList_iff_sameCycle _ _ _).mp hw'
            have hnot_d0 : ¬ B.M.φ.SameCycle B.d₀ z.1.1 := by
              intro hsc
              apply hz0
              have hmem : z.1.1 ∈ (orbitList B.M.φ B.d₀).filter (fun d ↦ d ≠ x ∧ d ≠ B.M.α x) := by
                rw [List.mem_filter, mem_orbitList_iff_sameCycle, decide_eq_true_iff]
                exact ⟨hsc, z.1.2, fun h ↦ z.2 (Subtype.ext h)⟩
              rw [← horb' d₀', List.mem_map] at hmem
              obtain ⟨w', hw', hweq⟩ := hmem
              have : w' = z := Subtype.ext (Subtype.ext hweq)
              subst this
              exact (mem_orbitList_iff_sameCycle _ _ _).mp hw'
            rw [hfilt_other z hnot_x]
            exact B.hinner z.1.1 hnot_d0 (fun h ↦ hnot_x (hx_sc.symm.trans h)) }
      have hcard_lt : Fintype.card B'.M.D < m := by
        change Fintype.card (B.M.deleteEdge x).D < m
        have := B.M.deleteEdge_card x; omega
      obtain ⟨Δ', hF'', houter''⟩ := ih (Fintype.card B'.M.D) hcard_lt B' rfl
      have hBF : B'.M.numFaces = B.M.numFaces := hF'
      refine ⟨Δ', by omega, ?_⟩
      rw [houter'']
      exact hfilt_other d₀' (fun h ↦ hx_ne_d0 h.symm)
    · -- General zip on `d_bad` (either 2-gon collapse or general zip + `restrictComp d₀`).
      set Z := zipMap B.M x hyx hyα
      obtain ⟨hZP, hZ_2gon, hZ_gen⟩ := zipMap_isPlanar B.M B.hP B.hC x hyx hyα
      let d₀Z : Z.D := ⟨⟨B.d₀, hd0_ne_x⟩, fun h ↦ hd0_ne_y (congrArg Subtype.val h)⟩
      let labZ : Z.D → Fin n × Bool := fun t ↦ B.lab t.1.1
      have hlabZ_α : ∀ t : Z.D, labZ (Z.α t) = invLetter (labZ t) := by
        intro t; change B.lab (Z.α t).1.1 = invLetter (B.lab t.1.1)
        rw [zipMap_α_val]
        split_ifs with h1 h2
        · rw [h1, B.hlab_α y, B.hlab_α x, hlab_inv, invLetter_invol]
        · rw [h2, B.hlab_α x, B.hlab_α y, hlab_inv, invLetter_invol]
        · exact B.hlab_α t.1.1
      have hZ_other : ∀ t : Z.D, ¬ B.M.φ.SameCycle x t.1.1 →
          (orbitList Z.φ t).map labZ = (orbitList B.M.φ t.1.1).map B.lab := by
        intro t hnot
        have hfe : (orbitList B.M.φ t.1.1).filter (fun d ↦ d ≠ x ∧ d ≠ y) =
            orbitList B.M.φ t.1.1 :=
          List.filter_eq_self.mpr fun a ha ↦ by
            rw [decide_eq_true_iff]
            refine ⟨fun hax ↦ hnot ((mem_orbitList_iff_sameCycle _ _ _).mp (hax ▸ ha)).symm,
              fun hay ↦ hnot ((Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl).trans
                ((mem_orbitList_iff_sameCycle B.M.φ t.1.1 y).mp (hay ▸ ha)).symm)⟩
        calc (orbitList Z.φ t).map labZ
            = ((orbitList Z.φ t).map (fun s ↦ s.1.1)).map B.lab := by rw [List.map_map]; rfl
          _ = ((orbitList B.M.φ t.1.1).filter (fun d ↦ d ≠ x ∧ d ≠ y)).map B.lab := by
                rw [zipMap_orbitList]
          _ = (orbitList B.M.φ t.1.1).map B.lab := by rw [hfe]
      by_cases h2gon : B.M.φ y = x
      · -- 2-gon collapse: `d_bad` vanishes; `Z` is already connected and planar with `F' = F - 1`.
        obtain ⟨hZC, hZF⟩ := hZ_2gon h2gon
        let Δ' : VKDiagram R :=
          { M := Z
            hP := hZP
            hC := hZC
            d₀ := d₀Z
            lab := labZ
            hlab_α := hlabZ_α
            hinner := by
              intro t ht
              have hnot_x : ¬ B.M.φ.SameCycle x t.1.1 := by
                intro hsc
                have hlen2 : orbitLen B.M.φ x = 2 := by
                  apply le_antisymm
                  · exact orbitLen_le_of_pow_eq _ _ (by decide)
                      (by rw [pow_two, Perm.mul_apply]; exact h2gon)
                  · by_contra hlt
                    have h1 : orbitLen B.M.φ x = 1 := by have := orbitLen_pos B.M.φ x; omega
                    exact hyx ((orbitLen_eq_one_iff _ _).mp h1)
                have hmem := (mem_orbitList_iff_sameCycle B.M.φ x t.1.1).mpr hsc
                have hox : orbitList B.M.φ x = [x, y] := by
                  simp only [orbitList, hlen2, List.range_succ, List.range_zero, List.map_append,
                    List.map_cons, List.map_nil, List.nil_append, pow_zero, Perm.coe_one, id_eq,
                    pow_one]
                  rfl
                rw [hox, List.mem_cons, List.mem_singleton] at hmem
                rcases hmem with h1 | h2
                · exact t.1.2 h1
                · exact t.2 (Subtype.ext h2)
              have hnot_d0 : ¬ B.M.φ.SameCycle B.d₀ t.1.1 := by
                intro hsc
                apply ht
                have hmem : t.1.1 ∈ (orbitList B.M.φ B.d₀).filter (fun d ↦ d ≠ x ∧ d ≠ y) := by
                  rw [List.mem_filter, mem_orbitList_iff_sameCycle, decide_eq_true_iff]
                  exact ⟨hsc, t.1.2, fun h ↦ t.2 (Subtype.ext h)⟩
                rw [← zipMap_orbitList B.M x hyx hyα d₀Z, List.mem_map] at hmem
                obtain ⟨w', hw', hweq⟩ := hmem
                have : w' = t := Subtype.ext (Subtype.ext hweq)
                subst this
                exact (mem_orbitList_iff_sameCycle Z.φ d₀Z w').mp hw'
              rw [hZ_other t hnot_x]
              exact B.hinner t.1.1 hnot_d0 (fun h ↦ hnot_x (hx_sc.symm.trans h)) }
        have hZF' : Z.numFaces + 1 = B.M.numFaces := hZF
        exact ⟨Δ', by change Z.numFaces < B.M.numFaces; omega,
          hZ_other d₀Z (fun h ↦ hx_ne_d0 h.symm)⟩
      · -- General zip (`B.M.φ y ≠ x`): restrict `Z` to `d₀Z`'s component `M'`.
        set M' := Z.restrictComp d₀Z
        obtain ⟨hP', hC'⟩ := Z.isPlanar_restrictComp hZP d₀Z
        have hZF := hZ_gen h2gon
        have hcardZ : Fintype.card Z.D + 2 = Fintype.card B.M.D := zipMap_card B.M x hyx hyα
        have hcardM' : Fintype.card M'.D ≤ Fintype.card Z.D :=
          Fintype.card_le_of_injective (fun t : M'.D ↦ t.1) Subtype.val_injective
        have hcard_lt : Fintype.card M'.D < m := by omega
        have horb_M' : ∀ z : M'.D, (orbitList M'.φ z).map (fun t : M'.D ↦ t.1) =
            orbitList Z.φ z.1 := by
          intro z
          have hpow : ∀ k : ℕ, ((M'.φ ^ k) z).1 = (Z.φ ^ k) z.1 := by
            intro k; induction k with
            | zero => rfl
            | succ k ih => rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, ← ih]; rfl
          have hlen : orbitLen M'.φ z = orbitLen Z.φ z.1 := by
            apply le_antisymm
            · exact orbitLen_le_of_pow_eq _ _ (orbitLen_pos Z.φ z.1)
                (Subtype.ext (by rw [hpow, pow_orbitLen_eq]))
            · exact orbitLen_le_of_pow_eq _ _ (orbitLen_pos _ _)
                (by rw [← hpow, pow_orbitLen_eq])
          apply List.ext_getElem
          · rw [List.length_map, orbitList_length, orbitList_length, hlen]
          · intro i _ _; rw [List.getElem_map, orbitList_getElem, orbitList_getElem, hpow]
        let f_face : Quotient (Perm.SameCycle.setoid M'.φ) → Quotient (Perm.SameCycle.setoid Z.φ) :=
          Quotient.lift (fun z : M'.D ↦ Quotient.mk _ z.1) (fun a b h ↦ by
            apply Quotient.sound
            obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
            have hpow : ∀ k : ℕ, ((M'.φ ^ k) a).1 = (Z.φ ^ k) a.1 := by
              intro k; induction k with
              | zero => rfl
              | succ k ih => rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, ← ih]; rfl
            exact ⟨(k : ℤ), by rw [zpow_natCast, ← hpow, hk]⟩)
        have hf_inj : Function.Injective f_face := by
          intro q₁ q₂ h
          refine Quotient.inductionOn₂ q₁ q₂ (fun a b hab ↦ ?_) h
          have hscZ : Z.φ.SameCycle a.1 b.1 := Quotient.exact hab
          have hmem : b.1 ∈ orbitList Z.φ a.1 := (mem_orbitList_iff_sameCycle Z.φ a.1 b.1).mpr hscZ
          rw [← horb_M' a, List.mem_map] at hmem
          obtain ⟨w', hw', hweq⟩ := hmem
          have : w' = b := Subtype.ext hweq
          subst this
          exact Quotient.sound ((mem_orbitList_iff_sameCycle M'.φ a w').mp hw')
        have hZF' : Z.numFaces = B.M.numFaces := hZF
        have hF_le : M'.numFaces ≤ B.M.numFaces := by
          classical
          have : M'.numFaces ≤ Z.numFaces := Fintype.card_le_of_injective f_face hf_inj
          omega
        set d_next := B.M.φ y
        have hdn_ne_y : d_next ≠ y := fun h ↦ hyx (B.M.φ.injective h)
        let d_nextZ : Z.D := ⟨⟨d_next, h2gon⟩, fun h ↦ hdn_ne_y (congrArg Subtype.val h)⟩
        let d₀' : M'.D := ⟨d₀Z, Relation.EqvGen.refl _⟩
        have houter_M' : (orbitList M'.φ d₀').map (fun t ↦ labZ t.1) =
            (orbitList B.M.φ B.d₀).map B.lab := by
          calc (orbitList M'.φ d₀').map (fun t ↦ labZ t.1)
              = ((orbitList M'.φ d₀').map (fun t : M'.D ↦ t.1)).map labZ := by
                  rw [List.map_map]; rfl
            _ = (orbitList Z.φ d₀Z).map labZ := by rw [horb_M' d₀']
            _ = (orbitList B.M.φ B.d₀).map B.lab := hZ_other d₀Z (fun h ↦ hx_ne_d0 h.symm)
        by_cases hsame : Z.SameComp d₀Z d_nextZ
        · -- `d_nextZ` survives in `M'`: recurse with `B'` on `M'`!
          let d_bad' : M'.D := ⟨d_nextZ, hsame⟩
          have hdn_sc : B.M.φ.SameCycle x d_next := ⟨(2 : ℤ), by rw [zpow_two, Perm.mul_apply]⟩
          have hbad_triv' : FreeGroup.mk ((orbitList M'.φ d_bad').map (fun t ↦ labZ t.1)) = 1 := by
            have h1 : (orbitList M'.φ d_bad').map (fun t ↦ labZ t.1) =
                ((orbitList B.M.φ d_next).filter (fun d ↦ d ≠ x ∧ d ≠ y)).map B.lab := by
              calc (orbitList M'.φ d_bad').map (fun t ↦ labZ t.1)
                  = ((orbitList M'.φ d_bad').map (fun t : M'.D ↦ t.1)).map labZ := by
                      rw [List.map_map]; rfl
                _ = (orbitList Z.φ d_nextZ).map labZ := by rw [horb_M' d_bad']
                _ = ((orbitList Z.φ d_nextZ).map (fun s ↦ s.1.1)).map B.lab := by
                      rw [List.map_map]; rfl
                _ = ((orbitList B.M.φ d_next).filter (fun d ↦ d ≠ x ∧ d ≠ y)).map B.lab := by
                      rw [zipMap_orbitList]
            rw [h1]
            obtain ⟨g, hg⟩ := freeGroup_conj_filter_pair B.M.φ B.lab x d_next hyx hlab_inv
              hdn_sc h2gon hdn_ne_y
            rw [hg]
            obtain ⟨k, hk⟩ := (hx_sc.trans hdn_sc).exists_nat_pow_eq
            have hrot : (orbitList B.M.φ d_next).map B.lab =
                rotateList ((orbitList B.M.φ B.d_bad).map B.lab) k := by
              rw [← hk, orbitList_pow_eq_rotateList, ← rotateList_map]
            rw [hrot]; unfold rotateList
            set u := (orbitList B.M.φ B.d_bad).map B.lab
            have hu_ne : u.isEmpty = false := by simp [u, orbitList_ne_nil]
            simp only [hu_ne, Bool.false_eq_true, ↓reduceIte]
            set t := k % u.length
            have hsp : FreeGroup.mk u = FreeGroup.mk (u.take t) * FreeGroup.mk (u.drop t) := by
              rw [FreeGroup.mul_mk, List.take_append_drop]
            have htriv : FreeGroup.mk (u.drop t ++ u.take t) = 1 := by
              rw [← FreeGroup.mul_mk]
              have h2 : FreeGroup.mk (u.take t) * FreeGroup.mk (u.drop t) = 1 := by
                rw [← hsp]; exact B.hbad_triv
              rw [eq_inv_of_mul_eq_one_right h2, inv_mul_cancel]
            rw [htriv]; group
          let B' : BadFaceDiagram R :=
            { M := M'
              hP := hP'
              hC := hC'
              d₀ := d₀'
              d_bad := d_bad'
              hbad_ne := by
                intro hsc
                have hmem := (mem_orbitList_iff_sameCycle M'.φ d₀' d_bad').mpr hsc
                have hmem' : d_next ∈ (orbitList Z.φ d₀Z).map (fun t ↦ t.1.1) := by
                  rw [← horb_M' d₀', List.map_map]
                  exact List.mem_map_of_mem hmem
                rw [zipMap_orbitList, List.mem_filter, mem_orbitList_iff_sameCycle] at hmem'
                exact hx_ne_d0 (hmem'.1.trans hdn_sc.symm)
              lab := fun t ↦ labZ t.1
              hlab_α := fun t ↦ hlabZ_α t.1
              hbad_triv := hbad_triv'
              hinner := by
                intro z hz0 hzbad
                have hnot_x : ¬ B.M.φ.SameCycle x z.1.1.1 := by
                  intro hsc
                  apply hzbad
                  have hmem : z.1.1.1 ∈ (orbitList B.M.φ d_next).filter
                      (fun d ↦ d ≠ x ∧ d ≠ y) := by
                    rw [List.mem_filter, mem_orbitList_iff_sameCycle, decide_eq_true_iff]
                    exact ⟨hdn_sc.symm.trans hsc, z.1.1.2, fun h ↦ z.1.2 (Subtype.ext h)⟩
                  rw [← zipMap_orbitList B.M x hyx hyα d_nextZ, List.mem_map] at hmem
                  obtain ⟨wZ, hwZ, hwZeq⟩ := hmem
                  have : wZ = z.1 := Subtype.ext (Subtype.ext hwZeq)
                  subst this
                  rw [← horb_M' d_bad', List.mem_map] at hwZ
                  obtain ⟨wM, hwM, hwMeq⟩ := hwZ
                  have : wM = z := Subtype.ext hwMeq
                  subst this
                  exact (mem_orbitList_iff_sameCycle M'.φ d_bad' wM).mp hwM
                have hnot_d0 : ¬ B.M.φ.SameCycle B.d₀ z.1.1.1 := by
                  intro hsc
                  apply hz0
                  have hmem : z.1.1.1 ∈ (orbitList B.M.φ B.d₀).filter (fun d ↦ d ≠ x ∧ d ≠ y) := by
                    rw [List.mem_filter, mem_orbitList_iff_sameCycle, decide_eq_true_iff]
                    exact ⟨hsc, z.1.1.2, fun h ↦ z.1.2 (Subtype.ext h)⟩
                  rw [← zipMap_orbitList B.M x hyx hyα d₀Z, List.mem_map] at hmem
                  obtain ⟨wZ, hwZ, hwZeq⟩ := hmem
                  have : wZ = z.1 := Subtype.ext (Subtype.ext hwZeq)
                  subst this
                  rw [← horb_M' d₀', List.mem_map] at hwZ
                  obtain ⟨wM, hwM, hwMeq⟩ := hwZ
                  have : wM = z := Subtype.ext hwMeq
                  subst this
                  exact (mem_orbitList_iff_sameCycle M'.φ d₀' wM).mp hwM
                have hmap : (orbitList M'.φ z).map (fun t ↦ labZ t.1) =
                    (orbitList B.M.φ z.1.1.1).map B.lab := by
                  calc (orbitList M'.φ z).map (fun t ↦ labZ t.1)
                      = ((orbitList M'.φ z).map (fun t : M'.D ↦ t.1)).map labZ := by
                          rw [List.map_map]; rfl
                    _ = (orbitList Z.φ z.1).map labZ := by rw [horb_M' z]
                    _ = (orbitList B.M.φ z.1.1.1).map B.lab := hZ_other z.1 hnot_x
                rw [hmap]
                exact B.hinner z.1.1.1 hnot_d0 (fun h ↦ hnot_x (hx_sc.symm.trans h)) }
          obtain ⟨Δ', hF'', houter''⟩ := ih (Fintype.card B'.M.D) hcard_lt B' rfl
          have hBF : B'.M.numFaces = M'.numFaces := rfl
          exact ⟨Δ', by omega, by rw [houter'', houter_M']⟩
        · -- `d_nextZ` fell into the OTHER component of `Z`! So `M'` ALREADY has no bad face and
          -- strictly fewer faces (`f_face` misses `d_nextZ`'s face)!
          have hF_lt : M'.numFaces < B.M.numFaces := by
            have hnot_surj :
                Quotient.mk (Perm.SameCycle.setoid Z.φ) d_nextZ ∉ Set.range f_face := by
              rintro ⟨q, hq⟩
              refine Quotient.inductionOn q (fun a ha ↦ ?_) hq
              have hscZ : Z.φ.SameCycle a.1 d_nextZ := Quotient.exact ha
              have hcompZ : Z.SameComp a.1 d_nextZ := by
                obtain ⟨k, hk⟩ := hscZ.exists_nat_pow_eq
                rw [← hk]; clear hk hscZ
                induction k with
                | zero => exact Relation.EqvGen.refl _
                | succ k ihk =>
                  rw [pow_succ', Perm.mul_apply]
                  exact Relation.EqvGen.trans _ _ _ ihk (Z.sameComp_φ _)
              exact hsame (Relation.EqvGen.trans _ _ _ a.2 hcompZ)
            have hlt_Z : M'.numFaces < Z.numFaces := by
              classical
              unfold CombMap.numFaces numOrbits
              have hcard_lt_f : (Finset.univ.image f_face).card <
                  (Finset.univ : Finset (Quotient (Perm.SameCycle.setoid Z.φ))).card := by
                apply Finset.card_lt_card
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨Finset.subset_univ _, fun heq ↦ hnot_surj ?_⟩
                have hm := heq ▸ Finset.mem_univ (Quotient.mk (Perm.SameCycle.setoid Z.φ) d_nextZ)
                rw [Finset.mem_image] at hm
                obtain ⟨q, _, hq⟩ := hm
                exact ⟨q, hq⟩
              rw [Finset.card_image_of_injective _ hf_inj] at hcard_lt_f
              exact hcard_lt_f
            omega
          let Δ' : VKDiagram R :=
            { M := M'
              hP := hP'
              hC := hC'
              d₀ := d₀'
              lab := fun t ↦ labZ t.1
              hlab_α := fun t ↦ hlabZ_α t.1
              hinner := by
                intro z hz0
                have hdn_sc : B.M.φ.SameCycle x d_next :=
                  ⟨(2 : ℤ), by rw [zpow_two, Perm.mul_apply]⟩
                have hnot_x : ¬ B.M.φ.SameCycle x z.1.1.1 := by
                  intro hsc
                  have hmem : z.1.1.1 ∈
                      (orbitList B.M.φ d_next).filter (fun d ↦ d ≠ x ∧ d ≠ y) := by
                    rw [List.mem_filter, mem_orbitList_iff_sameCycle, decide_eq_true_iff]
                    exact ⟨hdn_sc.symm.trans hsc, z.1.1.2, fun h ↦ z.1.2 (Subtype.ext h)⟩
                  rw [← zipMap_orbitList B.M x hyx hyα d_nextZ, List.mem_map] at hmem
                  obtain ⟨wZ, hwZ, hwZeq⟩ := hmem
                  have : wZ = z.1 := Subtype.ext (Subtype.ext hwZeq)
                  subst this
                  have hscZ := (mem_orbitList_iff_sameCycle Z.φ d_nextZ z.1).mp hwZ
                  have hcompZ : Z.SameComp d_nextZ z.1 := by
                    obtain ⟨k, hk⟩ := hscZ.exists_nat_pow_eq
                    rw [← hk]; clear hk hscZ
                    induction k with
                    | zero => exact Relation.EqvGen.refl _
                    | succ k ihk =>
                      rw [pow_succ', Perm.mul_apply]
                      exact Relation.EqvGen.trans _ _ _ ihk (Z.sameComp_φ _)
                  exact hsame (Relation.EqvGen.trans _ _ _ z.2 (Relation.EqvGen.symm _ _ hcompZ))
                have hnot_d0 : ¬ B.M.φ.SameCycle B.d₀ z.1.1.1 := by
                  intro hsc
                  apply hz0
                  have hmem : z.1.1.1 ∈
                      (orbitList B.M.φ B.d₀).filter (fun d ↦ d ≠ x ∧ d ≠ y) := by
                    rw [List.mem_filter, mem_orbitList_iff_sameCycle, decide_eq_true_iff]
                    exact ⟨hsc, z.1.1.2, fun h ↦ z.1.2 (Subtype.ext h)⟩
                  rw [← zipMap_orbitList B.M x hyx hyα d₀Z, List.mem_map] at hmem
                  obtain ⟨wZ, hwZ, hwZeq⟩ := hmem
                  have : wZ = z.1 := Subtype.ext (Subtype.ext hwZeq)
                  subst this
                  rw [← horb_M' d₀', List.mem_map] at hwZ
                  obtain ⟨wM, hwM, hwMeq⟩ := hwZ
                  have : wM = z := Subtype.ext hwMeq
                  subst this
                  exact (mem_orbitList_iff_sameCycle M'.φ d₀' wM).mp hwM
                have hmap : (orbitList M'.φ z).map (fun t ↦ labZ t.1) =
                    (orbitList B.M.φ z.1.1.1).map B.lab := by
                  calc (orbitList M'.φ z).map (fun t ↦ labZ t.1)
                      = ((orbitList M'.φ z).map (fun t : M'.D ↦ t.1)).map labZ := by
                          rw [List.map_map]; rfl
                    _ = (orbitList Z.φ z.1).map labZ := by rw [horb_M' z]
                    _ = (orbitList B.M.φ z.1.1.1).map B.lab := hZ_other z.1 hnot_x
                rw [hmap]
                exact B.hinner z.1.1.1 hnot_d0 (fun h ↦ hnot_x (hx_sc.symm.trans h)) }
          exact ⟨Δ', hF_lt, houter_M'⟩

/-- Cancelling two distinct inner faces across an interior edge `{e, Δ.M.α e}` whose boundary words
are mutually inverse strictly decreases `numFaces` while preserving `outerWord` verbatim! -/
theorem cancel_inner_faces {n : ℕ} {R : List (Word n)} (Δ : VKDiagram R) (e : Δ.M.D)
    (he_in : ¬ Δ.M.φ.SameCycle Δ.d₀ e)
    (hαe_in : ¬ Δ.M.φ.SameCycle Δ.d₀ (Δ.M.α e))
    (hdiff : ¬ Δ.M.φ.SameCycle e (Δ.M.α e))
    (hinv_face : Δ.faceWord e = wordInv (Δ.faceWord (Δ.M.φ (Δ.M.α e)))) :
    ∃ Δ' : VKDiagram R,
      Δ'.M.numFaces < Δ.M.numFaces ∧ Δ'.outerWord = Δ.outerWord := by
  classical
  set M₁ := Δ.M.deleteEdge e
  have hd0_ne_e : Δ.d₀ ≠ e := fun h ↦ he_in (h ▸ Perm.SameCycle.rfl)
  have hd0_ne_αe : Δ.d₀ ≠ Δ.M.α e := fun h ↦ hαe_in (h ▸ Perm.SameCycle.rfl)
  let d₀₁ : M₁.D := ⟨⟨Δ.d₀, hd0_ne_e⟩, fun h ↦ hd0_ne_αe (congrArg Subtype.val h)⟩
  -- Since `¬ Δ.M.φ.SameCycle e (Δ.M.α e)`, `e` is not a bridge (`sameCycle_φ_of_disconnected_ends`)
  -- and NOT an isolated component (`d₀₁` exists), so `M₁` is connected!
  obtain ⟨_, hc_nonbridge, _⟩ := Δ.M.numComps_deleteEdge_cases e
  have hM₁_C : M₁.numComps = 1 := by
    have hnot_dis : ∀ u v : M₁.D, Δ.M.σ.SameCycle e u.1.1 → Δ.M.σ.SameCycle (Δ.M.α e) v.1.1 →
        M₁.SameComp u v := by
      intro u v hu hv
      by_contra hdis
      exact hdiff (Δ.M.sameCycle_φ_of_disconnected_ends e hu hv hdis)
    have hVd_or : (∃ u : M₁.D, Δ.M.σ.SameCycle e u.1.1) ∨
        (∃ v : M₁.D, Δ.M.σ.SameCycle (Δ.M.α e) v.1.1) := by
      obtain ⟨q0, hq0⟩ := Fintype.card_eq_one_iff.mp Δ.hC
      have hMd0 : Δ.M.SameComp e Δ.d₀ := Quotient.exact ((hq0 _).trans (hq0 _).symm)
      obtain ⟨u, hu, _⟩ := Δ.M.mem_deleteEdge_sameComp_d_or e d₀₁ hMd0
      rcases hu with h1 | h2
      · exact Or.inl ⟨u, h1⟩
      · exact Or.inr ⟨u, h2⟩
    exact (hc_nonbridge hVd_or hnot_dis).trans Δ.hC
  -- Compute `M₁.numVerts`, `M₁.numFaces`, and prove `M₁.IsPlanar`!
  set e' : { t : Δ.M.D // t ≠ e } := ⟨Δ.M.α e, Δ.M.α_ne e⟩
  set ψ : Perm Δ.M.D := Δ.M.φ * swap e (Δ.M.α e)
  have hψ_e : ψ e = Δ.M.σ e := by simp [ψ, CombMap.φ, Perm.mul_apply, swap_apply_left, Δ.M.α_invol]
  have hψ_αe : ψ (Δ.M.α e) = Δ.M.σ (Δ.M.α e) := by
    simp [ψ, CombMap.φ, Perm.mul_apply, swap_apply_right]
  have hψ_orbits : numOrbits ψ + 1 = Δ.M.numFaces :=
    numOrbits_mul_swap_not_sameCycle Δ.M.φ (Δ.M.α_ne e).symm hdiff
  have hM₁_F_eq : M₁.numFaces = numOrbits (deletePerm (deletePerm ψ e) e') := by
    unfold CombMap.numFaces; rw [Δ.M.deleteEdge_φ_eq e]; rfl
  have hM₁_V_eq : M₁.numVerts = numOrbits (deletePerm (deletePerm Δ.M.σ e) e') := rfl
  have hcard : Fintype.card M₁.D + 2 = Fintype.card Δ.M.D := Δ.M.deleteEdge_card e
  -- Notice `ψ` merges `e`'s face and `Δ.M.α e`'s face into one cycle:
  -- `orbitList ψ (Δ.M.φ e) = orbitList Δ.M.φ (Δ.M.φ e) ++ orbitList Δ.M.φ (Δ.M.φ (Δ.M.α e))`.
  have hmerge := orbitList_mul_swap_merge Δ.M.φ hdiff
  have hM₁_other : ∀ z : M₁.D, ¬ Δ.M.φ.SameCycle e z.1.1 → ¬ Δ.M.φ.SameCycle (Δ.M.α e) z.1.1 →
      (orbitList M₁.φ z).map (fun t ↦ t.1.1) = orbitList Δ.M.φ z.1.1 := by
    intro z h1 h2
    rw [Δ.M.deleteEdge_φ_eq e]
    have ha := orbitList_deletePerm_map_val (deletePerm ψ e) e' z
    have hb := orbitList_deletePerm_map_val ψ e z.1
    have hψ_eq : orbitList ψ z.1.1 = orbitList Δ.M.φ z.1.1 :=
      orbitList_mul_swap_other Δ.M.φ h1 h2
    calc (orbitList (deletePerm (deletePerm ψ e) e') z).map (fun t ↦ t.1.1)
        = ((orbitList (deletePerm (deletePerm ψ e) e') z).map Subtype.val).map Subtype.val := by
            rw [List.map_map]; rfl
      _ = ((orbitList (deletePerm ψ e) z.1).filter (· ≠ e')).map Subtype.val := by rw [ha]
      _ = ((orbitList (deletePerm ψ e) z.1).map Subtype.val).filter (· ≠ Δ.M.α e) := by
            rw [List.filter_map]; congr 1
            exact List.filter_congr (fun a _ ↦ by
              simp only [Function.comp_apply, ne_eq, decide_not, Subtype.ext_iff, e'])
      _ = ((orbitList ψ z.1.1).filter (· ≠ e)).filter (· ≠ Δ.M.α e) := by rw [hb]
      _ = ((orbitList Δ.M.φ z.1.1).filter (· ≠ e)).filter (· ≠ Δ.M.α e) := by rw [hψ_eq]
      _ = orbitList Δ.M.φ z.1.1 := by
            have hf1 : (orbitList Δ.M.φ z.1.1).filter (· ≠ e) = orbitList Δ.M.φ z.1.1 :=
              List.filter_eq_self.mpr fun a ha ↦ by
                rw [decide_eq_true_iff]; intro hae; rw [hae] at ha
                exact h1 ((mem_orbitList_iff_sameCycle Δ.M.φ z.1.1 e).mp ha).symm
            rw [hf1]
            exact List.filter_eq_self.mpr fun a ha ↦ by
              rw [decide_eq_true_iff]; intro haα; rw [haα] at ha
              exact h2 ((mem_orbitList_iff_sameCycle Δ.M.φ z.1.1 (Δ.M.α e)).mp ha).symm
  -- Observe `orbitLen Δ.M.φ e = orbitLen Δ.M.φ (Δ.M.α e)` from `hinv_face`!
  have hlen_eq : orbitLen Δ.M.φ e = orbitLen Δ.M.φ (Δ.M.α e) := by
    have := congrArg List.length hinv_face
    simp only [faceWord, List.length_map, wordInv_length, orbitList_length, orbitLen_apply] at this
    exact this
  by_cases hlen1 : orbitLen Δ.M.φ e = 1
  · -- Both inner faces are 1-gons (`Δ.M.φ e = e` and `Δ.M.φ (Δ.M.α e) = Δ.M.α e`)!
    -- Wait: then `Δ.M.σ e = Δ.M.α e` and `Δ.M.σ (Δ.M.α e) = e`, so `{e, Δ.M.α e}` is an isolated
    -- loop, contradicting `Δ.hC = 1` and `d₀ ∉ {e, Δ.M.α e}`!
    exfalso
    have hφe : Δ.M.φ e = e := (orbitLen_eq_one_iff _ _).mp hlen1
    have hφαe : Δ.M.φ (Δ.M.α e) = Δ.M.α e := (orbitLen_eq_one_iff _ _).mp (hlen_eq ▸ hlen1)
    have hσ_αe : Δ.M.σ (Δ.M.α e) = e := hφe
    have hσ_e : Δ.M.σ e = Δ.M.α e := by
      have : Δ.M.σ (Δ.M.α (Δ.M.α e)) = Δ.M.α e := hφαe
      rwa [Δ.M.α_invol] at this
    have hcomp_eq : ∀ a, Δ.M.SameComp e a → a = e ∨ a = Δ.M.α e := by
      intro a ha
      have hP : ∀ u v, Δ.M.SameComp u v → ((u = e ∨ u = Δ.M.α e) ↔ (v = e ∨ v = Δ.M.α e)) := by
        intro u v huv; induction huv with
        | rel p q hpq =>
          rcases hpq with rfl | rfl
          · constructor
            · rintro (rfl | rfl)
              · exact Or.inr rfl
              · exact Or.inl (Δ.M.α_invol e)
            · rintro (h | h)
              · exact Or.inr (Δ.M.α.injective (h.trans (Δ.M.α_invol e).symm))
              · exact Or.inl (Δ.M.α.injective h)
          · constructor
            · rintro (rfl | rfl)
              · exact Or.inr hσ_e
              · exact Or.inl hσ_αe
            · rintro (h | h)
              · exact Or.inr (Δ.M.σ.injective (h.trans hσ_αe.symm))
              · exact Or.inl (Δ.M.σ.injective (h.trans hσ_e.symm))
        | refl _ => exact Iff.rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      exact (hP e a ha).mp (Or.inl rfl)
    obtain ⟨q0, hq0⟩ := Fintype.card_eq_one_iff.mp Δ.hC
    have hsc0 : Δ.M.SameComp e Δ.d₀ := Quotient.exact ((hq0 _).trans (hq0 _).symm)
    rcases hcomp_eq Δ.d₀ hsc0 with h1 | h2
    · exact hd0_ne_e h1
    · exact hd0_ne_αe h2
  · -- `orbitLen Δ.M.φ e ≥ 2`: both endpoints `e` and `Δ.M.α e` have degree `≥ 2` (else one is a
    -- spur, contradicting `¬ SameCycle e (Δ.M.α e)`!), so `V₁ = V`, `F₁ = F - 1`, `|D₁| = |D| - 2`,
    -- `M₁` is connected and planar, and the merged face `Δ.M.φ e` has `FreeGroup.mk = 1`!
    have hlen_ge2 : 2 ≤ orbitLen Δ.M.φ e := by have := orbitLen_pos Δ.M.φ e; omega
    have hσe_ne_e : Δ.M.σ e ≠ e := fun h ↦
      hdiff (Perm.SameCycle.symm ⟨(1 : ℤ), by
        rw [zpow_one]; change Δ.M.σ (Δ.M.α (Δ.M.α e)) = e; rw [Δ.M.α_invol]; exact h⟩)
    have hσαe_ne_αe : Δ.M.σ (Δ.M.α e) ≠ Δ.M.α e := fun h ↦
      hdiff ⟨(1 : ℤ), by rw [zpow_one]; exact h⟩
    have hσ1_ne : deletePerm Δ.M.σ e e' ≠ e' := by
      intro hfix
      have hv := congrArg Subtype.val hfix
      rw [deletePerm_val] at hv
      change (if Δ.M.σ (Δ.M.α e) = e then Δ.M.σ e else Δ.M.σ (Δ.M.α e)) = Δ.M.α e at hv
      split_ifs at hv with h1
      · -- `Δ.M.σ (Δ.M.α e) = e` implies `Δ.M.φ e = e`, contradicting `hlen_ge2`!
        exact hlen1 ((orbitLen_eq_one_iff Δ.M.φ e).mpr h1)
      · exact hσαe_ne_αe hv
    have hV₁ : M₁.numVerts = Δ.M.numVerts := by
      rw [hM₁_V_eq, numOrbits_deletePerm_not_fixed _ hσ1_ne,
        numOrbits_deletePerm_not_fixed Δ.M.σ hσe_ne_e]; rfl
    have hψe_ne : ψ e ≠ e := by rw [hψ_e]; exact hσe_ne_e
    have hψ1_ne : deletePerm ψ e e' ≠ e' := by
      intro hfix
      have hv := congrArg Subtype.val hfix
      rw [deletePerm_val] at hv
      change (if ψ (Δ.M.α e) = e then ψ e else ψ (Δ.M.α e)) = Δ.M.α e at hv
      rw [hψ_αe, hψ_e] at hv
      split_ifs at hv with h1
      · exact hlen1 ((orbitLen_eq_one_iff Δ.M.φ e).mpr h1)
      · exact hσαe_ne_αe hv
    have hF₁ : M₁.numFaces + 1 = Δ.M.numFaces := by
      rw [hM₁_F_eq, numOrbits_deletePerm_not_fixed _ hψ1_ne,
        numOrbits_deletePerm_not_fixed ψ hψe_ne]
      exact hψ_orbits
    have hP₁ : M₁.IsPlanar := by
      have hΔP := Δ.hP
      have hΔC := Δ.hC
      unfold CombMap.IsPlanar CombMap.eulerChar at hΔP ⊢
      have hV' : (M₁.numVerts : ℤ) = Δ.M.numVerts := by exact_mod_cast hV₁
      have hD' : (Fintype.card M₁.D : ℤ) + 2 = Fintype.card Δ.M.D := by exact_mod_cast hcard
      have hF' : (M₁.numFaces : ℤ) + 1 = Δ.M.numFaces := by exact_mod_cast hF₁
      rw [hM₁_C]
      rw [hΔC] at hΔP
      linarith
    -- Construct `d_bad := Δ.M.φ e ∈ M₁.D` and verify its face word has `FreeGroup.mk = 1`!
    have hφe_ne_e : Δ.M.φ e ≠ e := fun h ↦ hlen1 ((orbitLen_eq_one_iff _ _).mpr h)
    have hφe_ne_αe : Δ.M.φ e ≠ Δ.M.α e := fun h ↦
      hdiff ⟨(1 : ℤ), by rw [zpow_one]; exact h⟩
    let d_bad : M₁.D := ⟨⟨Δ.M.φ e, hφe_ne_e⟩, fun h ↦ hφe_ne_αe (congrArg Subtype.val h)⟩
    have horb_bad : (orbitList M₁.φ d_bad).map (fun t ↦ t.1.1) =
        (orbitList Δ.M.φ (Δ.M.φ e)).filter (· ≠ e) ++
          (orbitList Δ.M.φ (Δ.M.φ (Δ.M.α e))).filter (· ≠ Δ.M.α e) := by
      rw [Δ.M.deleteEdge_φ_eq e]
      have ha := orbitList_deletePerm_map_val (deletePerm ψ e) e' d_bad
      have hb := orbitList_deletePerm_map_val ψ e d_bad.1
      have h1 : (orbitList (deletePerm (deletePerm ψ e) e') d_bad).map (fun t ↦ t.1.1) =
          ((orbitList ψ (Δ.M.φ e)).filter (· ≠ e)).filter (· ≠ Δ.M.α e) := by
        calc (orbitList (deletePerm (deletePerm ψ e) e') d_bad).map (fun t ↦ t.1.1)
            = ((orbitList (deletePerm (deletePerm ψ e) e') d_bad).map Subtype.val).map
                Subtype.val := by
                rw [List.map_map]; rfl
          _ = ((orbitList (deletePerm ψ e) d_bad.1).filter (· ≠ e')).map Subtype.val := by rw [ha]
          _ = ((orbitList (deletePerm ψ e) d_bad.1).map Subtype.val).filter (· ≠ Δ.M.α e) := by
                rw [List.filter_map]; congr 1
                exact List.filter_congr (fun a _ ↦ by
                  simp only [Function.comp_apply, ne_eq, decide_not, Subtype.ext_iff, e'])
          _ = ((orbitList ψ (Δ.M.φ e)).filter (· ≠ e)).filter (· ≠ Δ.M.α e) := by rw [hb]
      change (orbitList (deletePerm (deletePerm ψ e) e') d_bad).map (fun t ↦ t.1.1) = _
      rw [h1, hmerge, List.filter_append, List.filter_append]
      have hno_αe_1 : ((orbitList Δ.M.φ (Δ.M.φ e)).filter (· ≠ e)).filter (· ≠ Δ.M.α e) =
          (orbitList Δ.M.φ (Δ.M.φ e)).filter (· ≠ e) :=
        List.filter_eq_self.mpr fun a ha ↦ by
          rw [List.mem_filter, mem_orbitList_iff_sameCycle] at ha
          rw [decide_eq_true_iff]; intro haα; rw [haα] at ha
          exact hdiff ((Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl).trans ha.1)
      have hno_e_2 : (orbitList Δ.M.φ (Δ.M.φ (Δ.M.α e))).filter (· ≠ e) =
          orbitList Δ.M.φ (Δ.M.φ (Δ.M.α e)) :=
        List.filter_eq_self.mpr fun a ha ↦ by
          rw [mem_orbitList_iff_sameCycle] at ha
          rw [decide_eq_true_iff]; intro hae; rw [hae] at ha
          exact hdiff ((Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl).trans ha).symm
      rw [hno_αe_1, hno_e_2]
    have hbad_triv : FreeGroup.mk ((orbitList M₁.φ d_bad).map (fun t ↦ Δ.lab t.1.1)) = 1 := by
      have htail1 : ((orbitList Δ.M.φ (Δ.M.φ e)).filter (· ≠ e)).map Δ.lab =
          (Δ.faceWord e).tail := by
        have hox : orbitList Δ.M.φ e = e :: (orbitList Δ.M.φ e).tail := by
          rcases h : orbitList Δ.M.φ e with _ | ⟨a, rest⟩
          · exact absurd h (orbitList_ne_nil _ _)
          · have ha : a = e := by
              have := orbitList_getElem Δ.M.φ e 0 (by rw [h]; simp); simpa [h] using this
            subst ha; rfl
        have hrot : orbitList Δ.M.φ (Δ.M.φ e) = (orbitList Δ.M.φ e).tail ++ [e] := by
          rw [orbitList_apply_eq_rotateList, hox]; unfold rotateList
          have h1 : 1 % (e :: (orbitList Δ.M.φ e).tail).length = 1 :=
            Nat.mod_eq_of_lt (by rw [← hox, orbitList_length]; exact hlen_ge2)
          rw [h1]; simp
        have he_nt : e ∉ (orbitList Δ.M.φ e).tail := by
          have hnd := orbitList_nodup Δ.M.φ e; rw [hox, List.nodup_cons] at hnd; exact hnd.1
        rw [hrot, List.filter_append]
        have hf : ((orbitList Δ.M.φ e).tail).filter (· ≠ e) = (orbitList Δ.M.φ e).tail :=
          List.filter_eq_self.mpr fun a ha ↦ by
            rw [decide_eq_true_iff]; intro h; exact he_nt (h ▸ ha)
        rw [hf]
        have hnil : ([e] : List Δ.M.D).filter (· ≠ e) = [] := by simp
        rw [hnil, List.append_nil]
        unfold faceWord
        conv_rhs => rw [hox]
        rfl
      have htail2 : ((orbitList Δ.M.φ (Δ.M.φ (Δ.M.α e))).filter (· ≠ Δ.M.α e)).map Δ.lab =
          wordInv (Δ.faceWord e).tail := by
        have hox2 : orbitList Δ.M.φ (Δ.M.α e) = Δ.M.α e :: (orbitList Δ.M.φ (Δ.M.α e)).tail := by
          rcases h : orbitList Δ.M.φ (Δ.M.α e) with _ | ⟨a, rest⟩
          · exact absurd h (orbitList_ne_nil _ _)
          · have ha : a = Δ.M.α e := by
              have := orbitList_getElem Δ.M.φ (Δ.M.α e) 0 (by rw [h]; simp)
              simpa [h] using this
            subst ha; rfl
        have hrot2 : orbitList Δ.M.φ (Δ.M.φ (Δ.M.α e)) =
            (orbitList Δ.M.φ (Δ.M.α e)).tail ++ [Δ.M.α e] := by
          rw [orbitList_apply_eq_rotateList, hox2]; unfold rotateList
          have h1 : 1 % (Δ.M.α e :: (orbitList Δ.M.φ (Δ.M.α e)).tail).length = 1 :=
            Nat.mod_eq_of_lt (by rw [← hox2, orbitList_length, ← hlen_eq]; exact hlen_ge2)
          rw [h1]; simp
        have hαe_nt : Δ.M.α e ∉ (orbitList Δ.M.φ (Δ.M.α e)).tail := by
          have hnd := orbitList_nodup Δ.M.φ (Δ.M.α e)
          rw [hox2, List.nodup_cons] at hnd; exact hnd.1
        have hfilt2 : (orbitList Δ.M.φ (Δ.M.φ (Δ.M.α e))).filter (· ≠ Δ.M.α e) =
            (orbitList Δ.M.φ (Δ.M.α e)).tail := by
          rw [hrot2, List.filter_append]
          have hf : ((orbitList Δ.M.φ (Δ.M.α e)).tail).filter (· ≠ Δ.M.α e) =
              (orbitList Δ.M.φ (Δ.M.α e)).tail :=
            List.filter_eq_self.mpr fun a ha ↦ by
              rw [decide_eq_true_iff]; intro h; exact hαe_nt (h ▸ ha)
          rw [hf]; simp
        rw [hfilt2]
        have hinv2 : Δ.faceWord e =
            invLetter (Δ.lab (Δ.M.α e)) ::
              wordInv ((orbitList Δ.M.φ (Δ.M.α e)).tail.map Δ.lab) := by
          rw [hinv_face]; unfold faceWord
          rw [hrot2, List.map_append, List.map_singleton, wordInv_append]
          simp [wordInv, invLetter]
        have htail_eq : (Δ.faceWord e).tail =
            wordInv ((orbitList Δ.M.φ (Δ.M.α e)).tail.map Δ.lab) := by
          rw [hinv2]; rfl
        rw [htail_eq, wordInv_wordInv]
      calc FreeGroup.mk ((orbitList M₁.φ d_bad).map (fun t ↦ Δ.lab t.1.1))
          = FreeGroup.mk (((orbitList M₁.φ d_bad).map (fun t ↦ t.1.1)).map Δ.lab) := by
              rw [List.map_map]; rfl
        _ = FreeGroup.mk (((Δ.faceWord e).tail) ++ wordInv (Δ.faceWord e).tail) := by
              rw [horb_bad, List.map_append, htail1, htail2]
        _ = 1 := by
              rw [← FreeGroup.mul_mk, freeGroup_mk_wordInv, mul_inv_cancel]
    let B : BadFaceDiagram R :=
      { M := M₁
        hP := hP₁
        hC := hM₁_C
        d₀ := d₀₁
        d_bad := d_bad
        hbad_ne := by
          intro hsc
          have hmem := (mem_orbitList_iff_sameCycle M₁.φ d₀₁ d_bad).mpr hsc
          have hmem' : Δ.M.φ e ∈ (orbitList M₁.φ d₀₁).map (fun t ↦ t.1.1) :=
            List.mem_map_of_mem hmem
          rw [hM₁_other d₀₁ (fun h ↦ he_in h.symm) (fun h ↦ hαe_in h.symm),
            mem_orbitList_iff_sameCycle] at hmem'
          exact he_in (hmem'.trans
            (Perm.SameCycle.symm (Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl)))
        lab := fun t ↦ Δ.lab t.1.1
        hlab_α := fun t ↦ Δ.hlab_α t.1.1
        hbad_triv := hbad_triv
        hinner := by
          intro z hz0 hzbad
          have hnot_e : ¬ Δ.M.φ.SameCycle e z.1.1 := by
            intro hsc
            apply hzbad
            have hmem : z.1.1 ∈ (orbitList Δ.M.φ (Δ.M.φ e)).filter (· ≠ e) ++
                (orbitList Δ.M.φ (Δ.M.φ (Δ.M.α e))).filter (· ≠ Δ.M.α e) := by
              rw [List.mem_append]; left
              rw [List.mem_filter, mem_orbitList_iff_sameCycle, decide_eq_true_iff]
              exact ⟨(Perm.SameCycle.symm
                (Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl)).trans hsc, z.1.2⟩
            rw [← horb_bad, List.mem_map] at hmem
            obtain ⟨w', hw', hweq⟩ := hmem
            have : w' = z := Subtype.ext (Subtype.ext hweq)
            subst this
            exact (mem_orbitList_iff_sameCycle M₁.φ d_bad w').mp hw'
          have hnot_αe : ¬ Δ.M.φ.SameCycle (Δ.M.α e) z.1.1 := by
            intro hsc
            apply hzbad
            have hmem : z.1.1 ∈ (orbitList Δ.M.φ (Δ.M.φ e)).filter (· ≠ e) ++
                (orbitList Δ.M.φ (Δ.M.φ (Δ.M.α e))).filter (· ≠ Δ.M.α e) := by
              rw [List.mem_append]; right
              rw [List.mem_filter, mem_orbitList_iff_sameCycle, decide_eq_true_iff]
              exact ⟨(Perm.SameCycle.symm
                (Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl)).trans hsc,
                fun h ↦ z.2 (Subtype.ext h)⟩
            rw [← horb_bad, List.mem_map] at hmem
            obtain ⟨w', hw', hweq⟩ := hmem
            have : w' = z := Subtype.ext (Subtype.ext hweq)
            subst this
            exact (mem_orbitList_iff_sameCycle M₁.φ d_bad w').mp hw'
          have hnot_d0 : ¬ Δ.M.φ.SameCycle Δ.d₀ z.1.1 := by
            intro hsc
            apply hz0
            have hmem : z.1.1 ∈ orbitList Δ.M.φ Δ.d₀ :=
              (mem_orbitList_iff_sameCycle Δ.M.φ Δ.d₀ z.1.1).mpr hsc
            rw [← hM₁_other d₀₁ (fun h ↦ he_in h.symm) (fun h ↦ hαe_in h.symm),
              List.mem_map] at hmem
            obtain ⟨w', hw', hweq⟩ := hmem
            have : w' = z := Subtype.ext (Subtype.ext hweq)
            subst this
            exact (mem_orbitList_iff_sameCycle M₁.φ d₀₁ w').mp hw'
          have hmap : (orbitList M₁.φ z).map (fun t : M₁.D ↦ Δ.lab t.1.1) =
              (orbitList Δ.M.φ z.1.1).map Δ.lab := by
            calc (orbitList M₁.φ z).map (fun t : M₁.D ↦ Δ.lab t.1.1)
                = ((orbitList M₁.φ z).map (fun t : M₁.D ↦ t.1.1)).map Δ.lab := by
                    rw [List.map_map]; rfl
              _ = (orbitList Δ.M.φ z.1.1).map Δ.lab := by rw [hM₁_other z hnot_e hnot_αe]
          rw [hmap]
          exact Δ.hinner z.1.1 hnot_d0 }
    obtain ⟨Δ', hF'', houter''⟩ := fold_bad_face_shut (Fintype.card B.M.D) B rfl
    have hBF : B.M.numFaces = M₁.numFaces := rfl
    refine ⟨Δ', by omega, ?_⟩
    rw [houter'']
    calc (orbitList B.M.φ B.d₀).map B.lab
        = ((orbitList M₁.φ d₀₁).map (fun t : M₁.D ↦ t.1.1)).map Δ.lab := by
            change (orbitList M₁.φ d₀₁).map (fun t : M₁.D ↦ Δ.lab t.1.1) = _
            rw [List.map_map]; rfl
      _ = Δ.outerWord := by
            rw [hM₁_other d₀₁ (fun h ↦ he_in h.symm) (fun h ↦ hαe_in h.symm)]; rfl

/-! ### Section 5: Existence of a Reduced van Kampen Diagram -/

/-- A reduced van Kampen diagram: no vertex has degree `1`, and every interior edge separates
distinct symmetrized relators. -/
def IsReduced {n : ℕ} {R : List (Word n)} (Δ : VKDiagram R) : Prop :=
  (∀ d : Δ.M.D, 2 ≤ orbitLen Δ.M.σ d) ∧
  (∀ e : Δ.M.D, ¬ Δ.M.φ.SameCycle Δ.d₀ e → ¬ Δ.M.φ.SameCycle Δ.d₀ (Δ.M.α e) →
    Δ.faceWord e ≠ wordInv (Δ.faceWord (Δ.M.φ (Δ.M.α e))))

/-- Every nontrivial cyclically reduced word `w` evaluating to `1` in `PresGroup R` (where every
relator in `R` is nonempty and cyclically reduced) bounds a reduced planar van Kampen diagram
whose outer word is a cyclic rotation of `w`. -/
theorem exists_reduced_vkDiagram {n : ℕ} {R : List (Word n)}
    (hR : ∀ r ∈ R, r ≠ [] ∧ IsCyclicallyReduced r)
    {w : Word n} (hw_ne : w ≠ []) (hw_cr : IsCyclicallyReduced w)
    (heval : evalWord R w = 1) :
    ∃ Δ : VKDiagram R, Δ.IsReduced ∧ ∃ k : ℕ, Δ.outerWord = rotateWord w k := by
  classical
  -- First obtain some diagram whose outer word is a rotation of `w`.
  obtain ⟨Δ₀, hmk0⟩ := exists_bouquet_vkDiagram (fun r hr ↦ (hR r hr).1) hw_ne hw_cr heval
  obtain ⟨Δ₁, _, _, hrot1⟩ := fold_boundary_to_cyclicallyReduced hw_ne hw_cr
    (Fintype.card Δ₀.M.D) Δ₀ rfl ⟨1, by simpa using hmk0⟩
  -- Minimize `numFaces` among all `VKDiagram R` whose outer word is a rotation of `w`!
  have hexF : ∃ F : ℕ, ∃ Δ : VKDiagram R,
      Δ.M.numFaces = F ∧ ∃ k : ℕ, Δ.outerWord = rotateWord w k :=
    ⟨Δ₁.M.numFaces, Δ₁, rfl, hrot1⟩
  let Fmin := Nat.find hexF
  obtain ⟨Δ, hΔF, k, hk⟩ := Nat.find_spec hexF
  have hFmin : ∀ Δ' : VKDiagram R, (∃ k', Δ'.outerWord = rotateWord w k') →
      Fmin ≤ Δ'.M.numFaces := fun Δ' h' ↦ Nat.find_min' hexF ⟨Δ', rfl, h'⟩
  refine ⟨Δ, ⟨?_, ?_⟩, k, hk⟩
  · -- Every vertex has degree `≥ 2` (since both outer and inner faces are cyclically reduced!).
    intro d
    by_contra hlt
    have hpos := orbitLen_pos Δ.M.σ d
    have h1 : orbitLen Δ.M.σ d = 1 := by omega
    have hfix : Δ.M.σ d = d := (orbitLen_eq_one_iff _ _).mp h1
    have hφ_αd : Δ.M.φ (Δ.M.α d) = d := by
      change Δ.M.σ (Δ.M.α (Δ.M.α d)) = d; rw [Δ.M.α_invol]; exact hfix
    have hcr_f : IsCyclicallyReduced (Δ.faceWord (Δ.M.α d)) := by
      by_cases h0 : Δ.M.φ.SameCycle Δ.d₀ (Δ.M.α d)
      · obtain ⟨j, hj⟩ := Δ.faceWord_sameCycle_rotate h0
        rw [hj]
        change IsCyclicallyReduced (rotateWord Δ.outerWord j)
        rw [hk, rotateWord_eq_rotateList, rotateWord_eq_rotateList, rotateList_rotateList,
          ← rotateWord_eq_rotateList]
        exact isCyclicallyReduced_rotateWord hw_cr _
      · exact isCyclicallyReduced_of_mem_symmetrized (fun r hr ↦ (hR r hr).2)
          (Δ.hinner (Δ.M.α d) h0)
    have hlen_ge2 : 2 ≤ (Δ.faceWord (Δ.M.α d)).length := by
      unfold faceWord; rw [List.length_map, orbitList_length]
      by_contra hlt2
      have hpos2 := orbitLen_pos Δ.M.φ (Δ.M.α d)
      have h1' : orbitLen Δ.M.φ (Δ.M.α d) = 1 := by omega
      have hfix2 := (orbitLen_eq_one_iff _ _).mp h1'
      rw [hφ_αd] at hfix2
      exact Δ.M.α_ne d hfix2.symm
    have hinv0 := (isFreelyReduced_of_isCyclicallyReduced hcr_f) 0 (by omega)
    unfold faceWord at hinv0
    rw [List.getElem_map, List.getElem_map, orbitList_getElem, orbitList_getElem] at hinv0
    simp only [pow_zero, Perm.coe_one, id_eq, zero_add, pow_one, hφ_αd] at hinv0
    have htr : isInvLetter (Δ.lab (Δ.M.α d)) (Δ.lab d) = true := by
      rw [isInvLetter_iff, Δ.hlab_α d, invLetter_invol]
    rw [htr] at hinv0
    exact Bool.false_ne_true hinv0.symm
  · -- Every interior edge separates distinct symmetrized relators!
    intro e he_in hαe_in heq
    by_cases hsame : Δ.M.φ.SameCycle e (Δ.M.α e)
    · -- Same inner face: impossible by `self_adjacent_relator_ne`!
      obtain ⟨s, hs⟩ := Δ.faceWord_sameCycle_rotate
        (hsame.trans (Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl))
      rw [hs, rotateWord_wordInv] at heq
      have hfr_e : IsFreelyReduced (Δ.faceWord e) :=
        isFreelyReduced_of_isCyclicallyReduced
          (isCyclicallyReduced_of_mem_symmetrized (fun r hr ↦ (hR r hr).2) (Δ.hinner e he_in))
      exact self_adjacent_relator_ne (Δ.faceWord_ne_nil e) hfr_e _ heq
    · -- Distinct inner faces: `cancel_inner_faces` contradicts `Fmin`!
      obtain ⟨Δ', hF_lt, houter'⟩ := Δ.cancel_inner_faces e he_in hαe_in hsame heq
      have hge := hFmin Δ' ⟨k, by rw [houter', hk]⟩
      omega

end VKDiagram

end Ivanov.Proof
