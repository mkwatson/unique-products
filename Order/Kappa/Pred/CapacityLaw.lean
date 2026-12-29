/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Kappa.Pred.TraceGram

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exact capacity law (`κ = τ`) on `PSL₂(K)`, `SL₂(K)`, and non-Euclidean Bianchi lattices

Proves Theorems 2–6 of `KappaPred/Statement.lean` together with sharpened capacity bounds when
`Q₈` or `Dic₃` pairs are absent (used in Parts 3–4).
-/

@[expose] public section

namespace KappaPred.TraceGram

open Collision Finset Matrix SL2FiniteGroups TraceGramData BianchiRing
open scoped Pointwise
/-! ### Section 5: Theorems 2, 3, 4, 5, 6 and sharpened capacity bounds -/

/-- For any subgroup `G ≤ PSL₂(K)` over a rigid trace field with integral sub-2 traces, every
`HasMinMult A B m` pair in `G` yields a projective clique `T ⊆ SL₂(K)` with `m ≤ T.card` and
`projPSL K '' T ⊆ G`. -/
lemma exists_projective_clique_of_hasMinMult_psl2 {K : Subfield ℂ}
    (G : Subgroup (PSL2 K)) (htr : HasIntegralSubTwoTracesPSL K G)
    {A B : Finset G} {m : ℕ} (hAB : HasMinMult A B m) :
    ∃ T : Finset (SL2 K),
      m ≤ T.card ∧ (1 : SL2 K) ∈ T ∧ (∀ t ∈ T, projPSL K t ∈ G) ∧
      ∀ u ∈ T, ∀ v ∈ T, u ≠ v → Matrix.trace (u * v⁻¹).1 ∈ ({(-1 : K), 0, 1} : Set K) := by
  classical
  have hABne : (A * B).Nonempty := hAB.1.mul hAB.2.1
  obtain ⟨g₀, hg₀_mem, hg₀_max⟩ :=
    Finset.exists_max_image (A * B) (fun g : G ↦ frobNormSqPSL K g.1) hABne
  let S : Finset G := A.filter fun a ↦ ∃ b ∈ B, a * b = g₀
  have hrep_le : repCount A B g₀ ≤ S.card := by
    rw [repCount_eq_card_filter]
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · rintro ⟨a, b⟩ hp
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hp.1.1, b, hp.1.2, hp.2⟩)
    · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ hfeq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      dsimp only at hfeq
      exact Prod.ext hfeq (mul_left_cancel (hfeq ▸ hp₁.2.trans hp₂.2.symm))
  have hm_le : m ≤ S.card := (hAB.2.2 g₀ (by convert hg₀_mem)).trans hrep_le
  have hSne : S.Nonempty := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_mul.mp hg₀_mem
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, b, hb, hab⟩⟩
  obtain ⟨a₀, ha₀⟩ := hSne
  let S' : Finset G := S.image (· * a₀⁻¹)
  have hS'_card : S'.card = S.card :=
    Finset.card_image_of_injective S fun _ _ h ↦ mul_right_cancel h
  have h1S' : (1 : G) ∈ S' := Finset.mem_image.mpr ⟨a₀, ha₀, mul_inv_cancel a₀⟩
  -- Pick a lift `lift : G → SL2 K` with `lift 1 = 1` and `projPSL K (lift x) = x.1`.
  let lift : G → SL2 K := fun x ↦
    if x = 1 then 1 else (QuotientGroup.mk_surjective x.1).choose
  have hlift_proj : ∀ x : G, projPSL K (lift x) = x.1 := fun x ↦ by
    by_cases hx : x = 1
    · subst hx; simp [lift]
    · simp only [lift, hx, ↓reduceIte]
      exact (QuotientGroup.mk_surjective x.1).choose_spec
  have hlift_inj : Function.Injective lift := fun x y h ↦
    Subtype.ext (by rw [← hlift_proj x, ← hlift_proj y, h])
  let T : Finset (SL2 K) := S'.image lift
  have hT_card : T.card = S.card := by
    rw [Finset.card_image_of_injective S' hlift_inj, hS'_card]
  refine ⟨T, hT_card ▸ hm_le, Finset.mem_image.mpr ⟨1, h1S', by simp [lift]⟩, ?_, ?_⟩
  · intro t ht
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ht
    rw [hlift_proj]; exact x.2
  · intro u hu v hv huv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.mp hy
    have ha₁' := Finset.mem_filter.mp ha₁
    have ha₂' := Finset.mem_filter.mp ha₂
    obtain ⟨b₁, hb₁, h1eq⟩ := ha₁'.2
    obtain ⟨b₂, hb₂, h2eq⟩ := ha₂'.2
    have ha12_ne : a₁ ≠ a₂ := fun heq ↦ huv (by rw [heq])
    let h := lift (a₁ * a₀⁻¹) * (lift (a₂ * a₀⁻¹))⁻¹
    have hproj_h : projPSL K h = (a₁ * a₂⁻¹ : G).1 := by
      simp [h, hlift_proj]
    have hne1 : h ≠ 1 := by
      intro h1
      have : (a₁ * a₂⁻¹ : G) = 1 := Subtype.ext (by rw [← hproj_h, h1, map_one]; rfl)
      exact ha12_ne (mul_inv_eq_one.mp this)
    have hneneg : h ≠ negOneSL2 K := by
      intro hm1
      have hq1 : projPSL K (negOneSL2 K) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)
      have : (a₁ * a₂⁻¹ : G) = 1 := Subtype.ext (by rw [← hproj_h, hm1, hq1]; rfl)
      exact ha12_ne (mul_inv_eq_one.mp this)
    obtain ⟨g0_lift, hg0_lift⟩ := QuotientGroup.mk_surjective g₀.1
    have hle1 : frobNormSq K (h * g0_lift) ≤ frobNormSq K g0_lift := by
      rw [← frobNormSqPSL_mk K (h * g0_lift), ← frobNormSqPSL_mk K g0_lift, map_mul, hproj_h]
      have hmem : a₁ * b₂ ∈ A * B := Finset.mul_mem_mul ha₁'.1 hb₂
      have heq : (a₁ * a₂⁻¹ : G).1 * projPSL K g0_lift = (a₁ * b₂ : G).1 := by
        change (a₁ * a₂⁻¹ : G).1 * QuotientGroup.mk g0_lift = (a₁ * b₂ : G).1
        rw [hg0_lift, ← h2eq]
        have : (a₁ * a₂⁻¹) * (a₂ * b₂) = a₁ * b₂ := by group
        exact congrArg Subtype.val this
      rw [heq]
      have hmax := hg₀_max (a₁ * b₂) hmem
      rwa [show projPSL K g0_lift = g₀.1 from hg0_lift]
    have hle2 : frobNormSq K (h⁻¹ * g0_lift) ≤ frobNormSq K g0_lift := by
      rw [← frobNormSqPSL_mk K (h⁻¹ * g0_lift), ← frobNormSqPSL_mk K g0_lift, map_mul, map_inv,
        hproj_h]
      have hmem : a₂ * b₁ ∈ A * B := Finset.mul_mem_mul ha₂'.1 hb₁
      have heq : ((a₁ * a₂⁻¹ : G).1)⁻¹ * projPSL K g0_lift = (a₂ * b₁ : G).1 := by
        change ((a₁ * a₂⁻¹ : G).1)⁻¹ * QuotientGroup.mk g0_lift = (a₂ * b₁ : G).1
        rw [hg0_lift, ← h1eq]
        have : (a₁ * a₂⁻¹)⁻¹ * (a₁ * b₁) = a₂ * b₁ := by group
        exact congrArg Subtype.val this
      rw [heq]
      have hmax := hg₀_max (a₂ * b₁) hmem
      rwa [show projPSL K g0_lift = g₀.1 from hg0_lift]
    rcases sl2K_extremal_dichotomy K h g0_lift hle1 hle2 with h1 | h2 | hlt
    · exact (hne1 h1).elim
    · exact (hneneg h2).elim
    · exact htr h
        (by rw [show QuotientGroup.mk h = (a₁ * a₂⁻¹ : G).1 from hproj_h]; exact (a₁ * a₂⁻¹).2) hlt

/-- **Theorem 2 (Trace-Gram exact capacity law for `PSL₂(K)`)**: over any rigid trace field
`K ⊆ ℂ`, every subgroup `G ≤ PSL₂(K)` with integral sub-2 traces satisfies
`κ(G) = τ(G) ≤ 12`. -/
theorem collisionCapacity_eq_finiteSubgroupCeiling_psl2 (K : Subfield ℂ) (hK : IsRigidTraceField K)
    (G : Subgroup (PSL2 K)) (htr : HasIntegralSubTwoTracesPSL K G) :
    Collision.collisionCapacity G = finiteSubgroupCeiling G ∧ finiteSubgroupCeiling G ≤ 12 := by
  have hle_both : Collision.collisionCapacity G ≤ finiteSubgroupCeiling G ∧
      Collision.collisionCapacity G ≤ 12 := by
    suffices h : ∀ m : ℕ, m2 G m ≠ ⊤ →
        (m : ℕ∞) ≤ finiteSubgroupCeiling G ∧ (m : ℕ∞) ≤ 12 by
      exact ⟨sSup_le fun _ ⟨m, hc, hm⟩ ↦ by rw [← hc]; exact (h m hm).1,
        sSup_le fun _ ⟨m, hc, hm⟩ ↦ by rw [← hc]; exact (h m hm).2⟩
    intro m hm
    obtain ⟨A, B, hAB⟩ := m2_ne_top_iff.mp hm
    obtain ⟨T, hmT, h1T, hTG, hclique⟩ := exists_projective_clique_of_hasMinMult_psl2 G htr hAB
    have hmap_le : (Subgroup.closure (T : Set (SL2 K))).map (projPSL K) ≤ G := by
      rintro _ ⟨x, hx, rfl⟩
      exact Subgroup.closure_induction (p := fun y _ ↦ projPSL K y ∈ G)
        (fun y hy ↦ hTG y hy) (by rw [map_one]; exact G.one_mem)
        (fun y z _ _ hy hz ↦ by rw [map_mul]; exact G.mul_mem hy hz)
        (fun y _ hy ↦ by rw [map_inv]; exact G.inv_mem hy) hx
    -- Helper: lift a finite subgroup `F ≤ G` of cardinality `c` with `m ≤ c ≤ 12`.
    have lift_sub : ∀ (F : Subgroup (PSL2 K)) [Finite F], F ≤ G → m ≤ Nat.card F → Nat.card F ≤ 12 →
        (m : ℕ∞) ≤ finiteSubgroupCeiling G ∧ (m : ℕ∞) ≤ 12 := by
      intro F hfin hFG hmF hF12
      let F' : Subgroup G := F.comap G.subtype
      let e : F' ≃* F :=
        { toFun := fun x ↦ ⟨x.1.1, x.2⟩
          invFun := fun x ↦ ⟨⟨x.1, hFG x.2⟩, x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl }
      have _ : Finite F' := Finite.of_equiv F e.symm.toEquiv
      have hcard : Nat.card F' = Nat.card F := Nat.card_congr e.toEquiv
      exact ⟨(Nat.cast_le.mpr (hcard ▸ hmF)).trans (card_le_finiteSubgroupCeiling F'),
        by exact_mod_cast hmF.trans hF12⟩
    rcases master_trace_clique_rigidity hK T h1T hclique with
      h1 | ⟨h2, g, hgT, hg0⟩ | ⟨h3, g, hgT, hgm1 | hg1⟩ |
      ⟨h4, u, hu, v, hv, hu0, hv0, huv0⟩ |
      ⟨h6, u, hu, v, hv, hu1, hv0, huv0⟩ |
      ⟨h12, u, hu, v, hv, hu1, hv1, huv0⟩
    · refine lift_sub ⊥ bot_le ?_ (by simp)
      have : Nat.card (⊥ : Subgroup (PSL2 K)) = 1 := by simp
      omega
    · have ho := order_of_trace_zero hg0
      have _ := ho.2.2.2.1
      have hle : (Subgroup.zpowers g).map (projPSL K) ≤ G :=
        le_trans (Subgroup.map_mono (Subgroup.zpowers_le.mpr (Subgroup.subset_closure hgT))) hmap_le
      exact lift_sub _ hle (by omega) (by omega)
    · have ho := order_of_trace_neg_one hgm1
      have _ := ho.2.2.2.1
      have hle : (Subgroup.zpowers g).map (projPSL K) ≤ G :=
        le_trans (Subgroup.map_mono (Subgroup.zpowers_le.mpr (Subgroup.subset_closure hgT))) hmap_le
      exact lift_sub _ hle (by omega) (by omega)
    · have ho := order_of_trace_one hg1
      have _ := ho.2.2.2.1
      have hle : (Subgroup.zpowers g).map (projPSL K) ≤ G :=
        le_trans (Subgroup.map_mono (Subgroup.zpowers_le.mpr (Subgroup.subset_closure hgT))) hmap_le
      exact lift_sub _ hle (by omega) (by omega)
    · have ho := q8_card_of_traces hu0 hv0 huv0
      have _ := ho.2.2.1
      have hle : (Subgroup.closure ({u, v} : Set (SL2 K))).map (projPSL K) ≤ G :=
        le_trans (Subgroup.map_mono ((Subgroup.closure_le _).2 (by
          rintro _ (rfl | rfl)
          · exact hu
          · exact hv))) hmap_le
      exact lift_sub _ hle (by omega) (by omega)
    · have ho := dic3_card_of_traces hu1 hv0 huv0
      have _ := ho.2.2.1
      have hle : (Subgroup.closure ({u, v} : Set (SL2 K))).map (projPSL K) ≤ G :=
        le_trans (Subgroup.map_mono ((Subgroup.closure_le _).2 (by
          rintro _ (rfl | rfl)
          · exact hu
          · exact hv))) hmap_le
      exact lift_sub _ hle (by omega) (by omega)
    · have ho := a4_card_of_traces hu1 hv1 huv0
      have _ := ho.2.2.1
      have hle : (Subgroup.closure ({u, v} : Set (SL2 K))).map (projPSL K) ≤ G :=
        le_trans (Subgroup.map_mono ((Subgroup.closure_le _).2 (by
          rintro _ (rfl | rfl)
          · exact hu
          · exact hv))) hmap_le
      exact lift_sub _ hle (by omega) (by omega)
  have heq : Collision.collisionCapacity G = finiteSubgroupCeiling G :=
    le_antisymm hle_both.1 (finiteSubgroupCeiling_le_collisionCapacity G)
  exact ⟨heq, heq ▸ hle_both.2⟩

/-- Sharpened `PSL₂(K)` upper bounds when `Q₈` (and optionally `Dic₃`) pairs are absent. -/
theorem psl2_capacity_le_of_no_subgroups {K : Subfield ℂ} (hK : IsRigidTraceField K)
    (G : Subgroup (PSL2 K)) (htr : HasIntegralSubTwoTracesPSL K G) :
    ((¬ ∃ u v : SL2 K, projPSL K u ∈ G ∧ projPSL K v ∈ G ∧
        Matrix.trace u.1 = 0 ∧ Matrix.trace v.1 = 0 ∧ Matrix.trace (u * v⁻¹).1 = 0) →
      Collision.collisionCapacity G ≤ 6) ∧
    ((¬ ∃ u v : SL2 K, projPSL K u ∈ G ∧ projPSL K v ∈ G ∧
        Matrix.trace u.1 = 0 ∧ Matrix.trace v.1 = 0 ∧ Matrix.trace (u * v⁻¹).1 = 0) →
     (¬ ∃ u v : SL2 K, projPSL K u ∈ G ∧ projPSL K v ∈ G ∧
        Matrix.trace u.1 = 1 ∧ Matrix.trace v.1 = 0 ∧ Matrix.trace (u * v⁻¹).1 = 0) →
      Collision.collisionCapacity G ≤ 3) := by
  have hstep : ∀ (m : ℕ), m2 G m ≠ ⊤ →
      ((¬ ∃ u v : SL2 K, projPSL K u ∈ G ∧ projPSL K v ∈ G ∧
          Matrix.trace u.1 = 0 ∧ Matrix.trace v.1 = 0 ∧ Matrix.trace (u * v⁻¹).1 = 0) → m ≤ 6) ∧
      ((¬ ∃ u v : SL2 K, projPSL K u ∈ G ∧ projPSL K v ∈ G ∧
          Matrix.trace u.1 = 0 ∧ Matrix.trace v.1 = 0 ∧ Matrix.trace (u * v⁻¹).1 = 0) →
       (¬ ∃ u v : SL2 K, projPSL K u ∈ G ∧ projPSL K v ∈ G ∧
          Matrix.trace u.1 = 1 ∧ Matrix.trace v.1 = 0 ∧ Matrix.trace (u * v⁻¹).1 = 0) → m ≤ 3) := by
    intro m hm
    obtain ⟨A, B, hAB⟩ := m2_ne_top_iff.mp hm
    obtain ⟨T, hmT, h1T, hTG, hclique⟩ := exists_projective_clique_of_hasMinMult_psl2 G htr hAB
    have hmap_le : ∀ x ∈ Subgroup.closure (T : Set (SL2 K)), projPSL K x ∈ G :=
      fun x hx ↦ Subgroup.closure_induction (p := fun y _ ↦ projPSL K y ∈ G)
        (fun y hy ↦ hTG y hy) (by rw [map_one]; exact G.one_mem)
        (fun y z _ _ hy hz ↦ by rw [map_mul]; exact G.mul_mem hy hz)
        (fun y _ hy ↦ by rw [map_inv]; exact G.inv_mem hy) hx
    rcases master_trace_clique_rigidity hK T h1T hclique with
      h1 | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h4, u, hu, v, hv, hu0, hv0, huv0⟩ |
      ⟨h6, u, hu, v, hv, hu1, hv0, huv0⟩ | ⟨h12, u, hu, v, hv, hu1, hv1, huv0⟩
    · exact ⟨fun _ ↦ by omega, fun _ _ ↦ by omega⟩
    · exact ⟨fun _ ↦ by omega, fun _ _ ↦ by omega⟩
    · exact ⟨fun _ ↦ by omega, fun _ _ ↦ by omega⟩
    · exact ⟨fun hnoQ ↦ (hnoQ ⟨u, v, hmap_le u hu, hmap_le v hv, hu0, hv0, huv0⟩).elim,
        fun hnoQ _ ↦ (hnoQ ⟨u, v, hmap_le u hu, hmap_le v hv, hu0, hv0, huv0⟩).elim⟩
    · exact ⟨fun _ ↦ by omega,
        fun _ hnoD ↦ (hnoD ⟨u, v, hmap_le u hu, hmap_le v hv, hu1, hv0, huv0⟩).elim⟩
    · obtain ⟨_, _, _, _, x, hx, y, hy, hx0, hy0, hxy0⟩ := a4_card_of_traces hu1 hv1 huv0
      have hF_le : Subgroup.closure ({u, v} : Set (SL2 K)) ≤ Subgroup.closure (T : Set (SL2 K)) :=
        (Subgroup.closure_le _).2 (by
          rintro _ (rfl | rfl)
          · exact hu
          · exact hv)
      exact ⟨fun hnoQ ↦ (hnoQ ⟨x, y, hmap_le x (hF_le hx), hmap_le y (hF_le hy),
          hx0, hy0, hxy0⟩).elim,
        fun hnoQ _ ↦ (hnoQ ⟨x, y, hmap_le x (hF_le hx), hmap_le y (hF_le hy),
          hx0, hy0, hxy0⟩).elim⟩
  exact ⟨fun hnoQ ↦ sSup_le fun _ ⟨m, hc, hm⟩ ↦ by
      rw [← hc]; exact_mod_cast (hstep m hm).1 hnoQ,
    fun hnoQ hnoD ↦ sSup_le fun _ ⟨m, hc, hm⟩ ↦ by
      rw [← hc]; exact_mod_cast (hstep m hm).2 hnoQ hnoD⟩

/-- **Theorem 3 (Trace-Gram exact capacity law for `SL₂(K)`)**: over any rigid trace field
`K ⊆ ℂ`, every subgroup `G ≤ SL₂(K)` with integral sub-2 traces satisfies
`κ(G) = τ(G) ≤ 24`. -/
theorem collisionCapacity_eq_finiteSubgroupCeiling_sl2 (K : Subfield ℂ) (hK : IsRigidTraceField K)
    (G : Subgroup (SL2 K)) (htr : HasIntegralSubTwoTraces K G) :
    Collision.collisionCapacity G = finiteSubgroupCeiling G ∧ finiteSubgroupCeiling G ≤ 24 := by
  classical
  have hle_both : Collision.collisionCapacity G ≤ finiteSubgroupCeiling G ∧
      Collision.collisionCapacity G ≤ 24 := by
    suffices h : ∀ m : ℕ, m2 G m ≠ ⊤ →
        (m : ℕ∞) ≤ finiteSubgroupCeiling G ∧ (m : ℕ∞) ≤ 24 by
      exact ⟨sSup_le fun _ ⟨m, hc, hm⟩ ↦ by rw [← hc]; exact (h m hm).1,
        sSup_le fun _ ⟨m, hc, hm⟩ ↦ by rw [← hc]; exact (h m hm).2⟩
    intro m hm
    obtain ⟨A, B, hAB⟩ := m2_ne_top_iff.mp hm
    have hABne : (A * B).Nonempty := hAB.1.mul hAB.2.1
    obtain ⟨g₀, hg₀_mem, hg₀_max⟩ :=
      Finset.exists_max_image (A * B) (fun g : G ↦ frobNormSq K g.1) hABne
    let S : Finset G := A.filter fun a ↦ ∃ b ∈ B, a * b = g₀
    have hrep_le : repCount A B g₀ ≤ S.card := by
      rw [repCount_eq_card_filter]
      refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
      · rintro ⟨a, b⟩ hp
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hp.1.1, b, hp.1.2, hp.2⟩)
      · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ hfeq
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
        dsimp only at hfeq
        exact Prod.ext hfeq (mul_left_cancel (hfeq ▸ hp₁.2.trans hp₂.2.symm))
    have hm_le : m ≤ S.card := (hAB.2.2 g₀ (by convert hg₀_mem)).trans hrep_le
    have hSne : S.Nonempty := by
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_mul.mp hg₀_mem
      exact ⟨a, Finset.mem_filter.mpr ⟨ha, b, hb, hab⟩⟩
    obtain ⟨a₀, ha₀⟩ := hSne
    let S' : Finset (SL2 K) := S.image fun a ↦ (a * a₀⁻¹ : G).1
    have hS'_card : S'.card = S.card :=
      Finset.card_image_of_injective S fun _ _ h ↦ mul_right_cancel (Subtype.ext h)
    have h1S' : (1 : SL2 K) ∈ S' :=
      Finset.mem_image.mpr ⟨a₀, ha₀, by simp⟩
    have hS'_sub : ∀ u ∈ S', u ∈ G := by
      intro u hu
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
      exact (a * a₀⁻¹).2
    have hS'_ratio : ∀ u ∈ S', ∀ v ∈ S',
        u = v ∨ u * v⁻¹ = negOneSL2 K ∨ Matrix.trace (u * v⁻¹).1 ∈ ({(-1 : K), 0, 1} : Set K) := by
      intro u hu v hv
      obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.mp hv
      have ha₁' := Finset.mem_filter.mp ha₁
      have ha₂' := Finset.mem_filter.mp ha₂
      obtain ⟨b₁, hb₁, h1eq⟩ := ha₁'.2
      obtain ⟨b₂, hb₂, h2eq⟩ := ha₂'.2
      have hrat : (a₁ * a₀⁻¹ : G).1 * ((a₂ * a₀⁻¹ : G).1)⁻¹ = (a₁ * a₂⁻¹ : G).1 := by
        change (a₁.1 * a₀.1⁻¹) * (a₂.1 * a₀.1⁻¹)⁻¹ = a₁.1 * a₂.1⁻¹
        group
      rw [hrat]
      have hle1 : frobNormSq K ((a₁ * a₂⁻¹ : G).1 * g₀.1) ≤ frobNormSq K g₀.1 := by
        have heq : (a₁ * a₂⁻¹ : G) * g₀ = a₁ * b₂ := by rw [← h2eq]; group
        have hmem : a₁ * b₂ ∈ A * B := Finset.mul_mem_mul ha₁'.1 hb₂
        rw [show (a₁ * a₂⁻¹ : G).1 * g₀.1 = (a₁ * b₂ : G).1 from congrArg Subtype.val heq]
        exact hg₀_max (a₁ * b₂) hmem
      have hle2 : frobNormSq K (((a₁ * a₂⁻¹ : G).1)⁻¹ * g₀.1) ≤ frobNormSq K g₀.1 := by
        have heq : (a₁ * a₂⁻¹ : G)⁻¹ * g₀ = a₂ * b₁ := by rw [← h1eq]; group
        have hmem : a₂ * b₁ ∈ A * B := Finset.mul_mem_mul ha₂'.1 hb₁
        rw [show ((a₁ * a₂⁻¹ : G).1)⁻¹ * g₀.1 = (a₂ * b₁ : G).1 from congrArg Subtype.val heq]
        exact hg₀_max (a₂ * b₁) hmem
      rcases sl2K_extremal_dichotomy K (a₁ * a₂⁻¹ : G).1 g₀.1 hle1 hle2 with h1 | h2 | hlt
      · left
        have ha12 : a₁ = a₂ := mul_inv_eq_one.mp (Subtype.ext h1)
        rw [ha12]
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (htr (a₁ * a₂⁻¹) hlt))
    -- Pick one representative `T ⊆ S'` per `projPSL K` image class, with `1 ∈ T`.
    let Q : Finset (PSL2 K) := S'.image (projPSL K)
    let pick : PSL2 K → SL2 K := fun q ↦
      if q = 1 then 1 else
      if h : ∃ u ∈ S', projPSL K u = q then h.choose else 1
    have hpick_mem : ∀ q ∈ Q, pick q ∈ S' ∧ projPSL K (pick q) = q := by
      intro q hq
      by_cases hq1 : q = 1
      · subst hq1; exact ⟨by simp [pick, h1S'], by simp [pick]⟩
      · have hex : ∃ u ∈ S', projPSL K u = q := Finset.mem_image.mp hq
        simp only [pick, hq1, ↓reduceIte, hex, ↓reduceDIte]
        exact hex.choose_spec
    have hpick_inj : Set.InjOn pick Q := fun q₁ hq₁ q₂ hq₂ heq ↦ by
      rw [← (hpick_mem q₁ hq₁).2, ← (hpick_mem q₂ hq₂).2, heq]
    let T : Finset (SL2 K) := Q.image pick
    have hT_card : T.card = Q.card := Finset.card_image_of_injOn hpick_inj
    have hT_sub : T ⊆ S' := by
      intro u hu
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hu
      exact (hpick_mem q hq).1
    have h1T : (1 : SL2 K) ∈ T :=
      Finset.mem_image.mpr ⟨1, Finset.mem_image.mpr ⟨1, h1S', map_one _⟩, by simp [pick]⟩
    have hS'_le_2T : S'.card ≤ 2 * T.card := by
      rw [hT_card]
      have hfib : S'.card = ∑ q ∈ Q, (S'.filter fun u ↦ projPSL K u = q).card :=
        Finset.card_eq_sum_card_image (projPSL K) S'
      rw [hfib]
      calc ∑ q ∈ Q, (S'.filter fun u ↦ projPSL K u = q).card
          ≤ ∑ _q ∈ Q, 2 := by
            refine Finset.sum_le_sum fun q hq ↦ ?_
            obtain ⟨u₀, hu₀, hpu₀⟩ := Finset.mem_image.mp hq
            have hsub : (S'.filter fun u ↦ projPSL K u = q) ⊆ {u₀, negOneSL2 K * u₀} := by
              intro u hu
              have hpu : projPSL K u = projPSL K u₀ := by
                rw [(Finset.mem_filter.mp hu).2, hpu₀]
              rcases (projPSL_eq_iff u u₀).mp hpu with rfl | rfl <;> simp
            exact (Finset.card_le_card hsub).trans Finset.card_le_two
        _ = 2 * Q.card := by simp [mul_comm]
    have hneg_of_gt : T.card < S'.card → negOneSL2 K ∈ G := by
      intro hlt
      rw [hT_card] at hlt
      have hnot_inj : ¬ Set.InjOn (projPSL K) S' := fun hinj ↦ by
        have hcard_eq : Q.card = S'.card := Finset.card_image_of_injOn hinj
        omega
      unfold Set.InjOn at hnot_inj
      push Not at hnot_inj
      obtain ⟨u, hu, v, hv, hpu, huv⟩ := hnot_inj
      rcases (projPSL_eq_iff u v).mp hpu with heq | hneg
      · exact (huv heq).elim
      · have hmem : u * v⁻¹ ∈ G := G.mul_mem (hS'_sub u hu) (G.inv_mem (hS'_sub v hv))
        have hrat : u * v⁻¹ = negOneSL2 K := by rw [hneg]; group
        rwa [hrat] at hmem
    have hT_clique : ∀ u ∈ T, ∀ v ∈ T, u ≠ v →
        Matrix.trace (u * v⁻¹).1 ∈ ({(-1 : K), 0, 1} : Set K) := by
      intro u hu v hv huv
      rcases hS'_ratio u (hT_sub hu) v (hT_sub hv) with heq | hneg | htr'
      · exact (huv heq).elim
      · exfalso
        obtain ⟨qu, hqu, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨qv, hqv, rfl⟩ := Finset.mem_image.mp hv
        have hpu : projPSL K (pick qu) = projPSL K (pick qv) := by
          rw [projPSL_eq_iff]; right; rw [← hneg]; group
        rw [(hpick_mem qu hqu).2, (hpick_mem qv hqv).2] at hpu
        exact huv (by rw [hpu])
      · exact htr'
    have hGT_le : Subgroup.closure (T : Set (SL2 K)) ≤ G :=
      (Subgroup.closure_le _).2 fun u hu ↦ hS'_sub u (hT_sub hu)
    -- Helper: lift a finite subgroup `F ≤ G` of cardinality `c` with `m ≤ c ≤ 24`.
    have lift_sub : ∀ (F : Subgroup (SL2 K)) [Finite F], F ≤ G → m ≤ Nat.card F → Nat.card F ≤ 24 →
        (m : ℕ∞) ≤ finiteSubgroupCeiling G ∧ (m : ℕ∞) ≤ 24 := by
      intro F hfin hFG hmF hF24
      let F' : Subgroup G := F.comap G.subtype
      let e : F' ≃* F :=
        { toFun := fun x ↦ ⟨x.1.1, x.2⟩
          invFun := fun x ↦ ⟨⟨x.1, hFG x.2⟩, x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl }
      have _ : Finite F' := Finite.of_equiv F e.symm.toEquiv
      have hcard : Nat.card F' = Nat.card F := Nat.card_congr e.toEquiv
      exact ⟨(Nat.cast_le.mpr (hcard ▸ hmF)).trans (card_le_finiteSubgroupCeiling F'),
        by exact_mod_cast hmF.trans hF24⟩
    rcases master_trace_clique_rigidity hK T h1T hT_clique with
      h1 | ⟨h2, g, hgT, hg0⟩ | ⟨h3, g, hgT, hgm1 | hg1⟩ |
      ⟨h4, u, hu, v, hv, hu0, hv0, huv0⟩ |
      ⟨h6, u, hu, v, hv, hu1, hv0, huv0⟩ |
      ⟨h12, u, hu, v, hv, hu1, hv1, huv0⟩
    · by_cases hm1 : m ≤ 1
      · refine lift_sub ⊥ bot_le ?_ (by simp)
        have : Nat.card (⊥ : Subgroup (SL2 K)) = 1 := by simp
        omega
      · have hneg : negOneSL2 K ∈ G := hneg_of_gt (by omega)
        have _ : Finite (negOneSubgroup K) :=
          Nat.finite_of_card_ne_zero (by rw [card_negOneSubgroup (negOneSL2_ne_one K)]; omega)
        have hle : negOneSubgroup K ≤ G := Subgroup.zpowers_le.mpr hneg
        have hc2 : Nat.card (negOneSubgroup K) = 2 := card_negOneSubgroup (negOneSL2_ne_one K)
        exact lift_sub (negOneSubgroup K) hle (by rw [hc2]; omega) (by rw [hc2]; omega)
    · have ho := order_of_trace_zero hg0
      have _ := ho.2.1
      have hle : Subgroup.zpowers g ≤ G := Subgroup.zpowers_le.mpr (hS'_sub g (hT_sub hgT))
      exact lift_sub _ hle (by omega) (by omega)
    · have ho := order_of_trace_neg_one hgm1
      by_cases hm3 : m ≤ 3
      · have _ := ho.2.1
        have hle : Subgroup.zpowers g ≤ G := Subgroup.zpowers_le.mpr (hS'_sub g (hT_sub hgT))
        exact lift_sub _ hle (by omega) (by omega)
      · have hneg : negOneSL2 K ∈ G := hneg_of_gt (by omega)
        have _ := ho.2.2.2.2.2.1
        have hle : Subgroup.closure ({g, negOneSL2 K} : Set (SL2 K)) ≤ G :=
          (Subgroup.closure_le _).2 (by
            intro x hx
            rcases hx with hx | hx <;> rw [hx]
            · exact hS'_sub g (hT_sub hgT)
            · exact hneg)
        exact lift_sub _ hle (by omega) (by omega)
    · have ho := order_of_trace_one hg1
      have _ := ho.2.1
      have hle : Subgroup.zpowers g ≤ G := Subgroup.zpowers_le.mpr (hS'_sub g (hT_sub hgT))
      exact lift_sub _ hle (by omega) (by omega)
    · have ho := q8_card_of_traces hu0 hv0 huv0
      have _ := ho.1
      have hle : Subgroup.closure ({u, v} : Set (SL2 K)) ≤ G :=
        (Subgroup.closure_le _).2 (by
          rintro _ (rfl | rfl)
          · exact hGT_le hu
          · exact hGT_le hv)
      exact lift_sub _ hle (by omega) (by omega)
    · have ho := dic3_card_of_traces hu1 hv0 huv0
      have _ := ho.1
      have hle : Subgroup.closure ({u, v} : Set (SL2 K)) ≤ G :=
        (Subgroup.closure_le _).2 (by
          rintro _ (rfl | rfl)
          · exact hGT_le hu
          · exact hGT_le hv)
      exact lift_sub _ hle (by omega) (by omega)
    · have ho := a4_card_of_traces hu1 hv1 huv0
      have _ := ho.1
      have hle : Subgroup.closure ({u, v} : Set (SL2 K)) ≤ G :=
        (Subgroup.closure_le _).2 (by
          rintro _ (rfl | rfl)
          · exact hGT_le hu
          · exact hGT_le hv)
      exact lift_sub _ hle (by omega) (by omega)
  have heq : Collision.collisionCapacity G = finiteSubgroupCeiling G :=
    le_antisymm hle_both.1 (finiteSubgroupCeiling_le_collisionCapacity G)
  exact ⟨heq, heq ▸ hle_both.2⟩

/-! ### Specialization to Bianchi lattices (Theorems 4, 5, 6 and general `d` helper) -/

private lemma trace_map_sl2_hom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (g : SpecialLinearGroup (Fin 2) R) :
    Matrix.trace (SpecialLinearGroup.map f g).1 = f (Matrix.trace g.1) := by
  simp [Matrix.trace, Matrix.diag, map_add]

private lemma mapPSL2_mk_eq {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (g : SpecialLinearGroup (Fin 2) R) :
    mapPSL2 f (QuotientGroup.mk g) = QuotientGroup.mk (SpecialLinearGroup.map f g) := rfl

private lemma coe_subring_inclusion_subfield {A : Type*} [Field A]
    {R : Subring A} {K : Subfield A} (h : R ≤ K.toSubring) (x : R) :
    ((Subring.inclusion h x : K) : A) = (x : A) := rfl

private lemma trace_bianchiSL2ToField_val (d : ℕ) (g : BianchiSL2 d) :
    ((Matrix.trace (bianchiSL2ToField d g).1 : bianchiField d) : ℂ) =
      ((Matrix.trace g.1 : bianchiRing d) : ℂ) := by
  have h := trace_map_sl2_hom (bianchiRingToField d) g
  change ((Matrix.trace (SpecialLinearGroup.map (bianchiRingToField d) g).1 :
      bianchiField d) : ℂ) = _
  rw [h]
  exact coe_subring_inclusion_subfield (bianchiRing_le_bianchiField d) (Matrix.trace g.1)

/-- General Bianchi exact capacity law whenever `bianchiField d` is rigid and `bianchiRing d` has
sub-2 elements in `{-1, 0, 1}`. (Applies to both non-Euclidean squarefree `d` and all Part 3
families.) -/
theorem bianchi_capacity_eq_tau_of_subTwo {d : ℕ}
    (hK : IsRigidTraceField (bianchiField d))
    (hsub2 : ∀ z ∈ bianchiRing d, ‖z‖ < 2 → z ∈ ({(-1 : ℂ), 0, 1} : Set ℂ)) :
    (∀ G : Subgroup (BianchiPSL2 d),
      Collision.collisionCapacity G = finiteSubgroupCeiling G ∧ finiteSubgroupCeiling G ≤ 12) ∧
    (∀ G : Subgroup (BianchiSL2 d),
      Collision.collisionCapacity G = finiteSubgroupCeiling G ∧ finiteSubgroupCeiling G ≤ 24) := by
  have htr_sl2 : ∀ g : BianchiSL2 d,
      ‖Matrix.trace ((bianchiSL2ToField d g).1.map (bianchiField d).subtype)‖ < 2 →
      Matrix.trace (bianchiSL2ToField d g).1 ∈
        ({(-1 : bianchiField d), 0, 1} : Set (bianchiField d)) := by
    intro g hlt
    have htr_val := trace_bianchiSL2ToField_val d g
    rw [trace_map_subtype, htr_val] at hlt
    have hmem := hsub2 ((Matrix.trace g.1 : bianchiRing d) : ℂ) (Matrix.trace g.1).2 hlt
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
    rcases hmem with h | h | h
    · left; exact Subtype.ext (htr_val.trans h)
    · right; left; exact Subtype.ext (htr_val.trans h)
    · right; right; exact Subtype.ext (htr_val.trans h)
  refine ⟨fun G ↦ ?_, fun G ↦ ?_⟩
  · let G' : Subgroup (PSL2 (bianchiField d)) := G.map (bianchiPSL2ToField d)
    let e : G ≃* G' :=
      Subgroup.equivMapOfInjective G (bianchiPSL2ToField d) (bianchiPSL2ToField_injective d)
    have htr' : HasIntegralSubTwoTracesPSL (bianchiField d) G' := by
      intro g hg hlt
      obtain ⟨q, hqG, hqg⟩ := hg
      obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective q
      have hproj : projPSL (bianchiField d) (bianchiSL2ToField d g₀) =
          projPSL (bianchiField d) g :=
        (mapPSL2_mk_eq (bianchiRingToField d) g₀).symm.trans hqg
      rcases (projPSL_eq_iff (bianchiSL2ToField d g₀) g).mp hproj with h1 | h2
      · rw [← h1] at hlt ⊢
        exact htr_sl2 g₀ hlt
      · have hg_eq : g = negOneSL2 (bianchiField d) * bianchiSL2ToField d g₀ := by
          rw [h2, ← mul_assoc, negOneSL2_sq, one_mul]
        rw [hg_eq, trace_map_subtype, negOneSL2_trace, NegMemClass.coe_neg, norm_neg,
          ← trace_map_subtype] at hlt
        have hmem := htr_sl2 g₀ hlt
        rw [hg_eq, negOneSL2_trace]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
        rcases hmem with h | h | h <;> simp [h]
    have hres := collisionCapacity_eq_finiteSubgroupCeiling_psl2 (bianchiField d) hK G' htr'
    rw [collisionCapacity_congr e, finiteSubgroupCeiling_congr e]
    exact hres
  · let G' : Subgroup (SL2 (bianchiField d)) := G.map (bianchiSL2ToField d)
    let e : G ≃* G' :=
      Subgroup.equivMapOfInjective G (bianchiSL2ToField d) (bianchiSL2ToField_injective d)
    have htr' : HasIntegralSubTwoTraces (bianchiField d) G' := by
      rintro ⟨_, g₀, _, rfl⟩ hlt
      exact htr_sl2 g₀ hlt
    have hres := collisionCapacity_eq_finiteSubgroupCeiling_sl2 (bianchiField d) hK G' htr'
    rw [collisionCapacity_congr e, finiteSubgroupCeiling_congr e]
    exact hres

/-- **Theorem 4 (Exact capacity law for all subgroups of non-Euclidean `PSL₂(𝒪_d)`)**. -/
theorem bianchi_subgroup_capacity_eq_tau (d : ℕ) (hd : 1 ≤ d) (hsq : Squarefree d)
    (hne : d ∉ ({1, 2, 3, 7, 11} : Set ℕ)) (G : Subgroup (BianchiPSL2 d)) :
    Collision.collisionCapacity G = finiteSubgroupCeiling G ∧ finiteSubgroupCeiling G ≤ 12 := by
  have hd3 : d ≠ 3 := fun h3 ↦ hne (by simp [h3])
  have hK := bianchiField_isRigidTraceField hd (not_three_mul_rat_sq_of_squarefree hsq hd3)
  have hsub2 := (BianchiRing.bianchiRing_subTwo_iff_nonEuclidean d hd hsq).mpr hne
  exact (bianchi_capacity_eq_tau_of_subTwo hK hsub2).1 G

/-- **Theorem 5 (Exact capacity law for all subgroups of non-Euclidean `SL₂(𝒪_d)`)**. -/
theorem bianchi_subgroup_sl2_capacity_eq_tau (d : ℕ) (hd : 1 ≤ d) (hsq : Squarefree d)
    (hne : d ∉ ({1, 2, 3, 7, 11} : Set ℕ)) (G : Subgroup (BianchiSL2 d)) :
    Collision.collisionCapacity G = finiteSubgroupCeiling G ∧ finiteSubgroupCeiling G ≤ 24 := by
  have hd3 : d ≠ 3 := fun h3 ↦ hne (by simp [h3])
  have hK := bianchiField_isRigidTraceField hd (not_three_mul_rat_sq_of_squarefree hsq hd3)
  have hsub2 := (BianchiRing.bianchiRing_subTwo_iff_nonEuclidean d hd hsq).mpr hne
  exact (bianchi_capacity_eq_tau_of_subTwo hK hsub2).2 G

/-- **Theorem 6 (Diffuseness equals torsion-freeness in non-Euclidean `PSL₂(𝒪_d)`)**. -/
theorem bianchi_subgroup_diffuse_iff_torsionFree (d : ℕ) (hd : 1 ≤ d) (hsq : Squarefree d)
    (hne : d ∉ ({1, 2, 3, 7, 11} : Set ℕ)) (G : Subgroup (BianchiPSL2 d)) :
    Collision.Diffuse G ↔ IsMulTorsionFree G := by
  constructor
  · intro _; exact Collision.Diffuse.toIsMulTorsionFree
  · intro htf
    classical
    have hsub2 := (BianchiRing.bianchiRing_subTwo_iff_nonEuclidean d hd hsq).mpr hne
    refine ⟨fun A hA ↦ ?_⟩
    obtain ⟨a₀, ha₀_mem, ha₀_max⟩ :=
      Finset.exists_max_image A
        (fun x : G ↦ frobNormSqPSL (bianchiField d) (bianchiPSL2ToField d x.1)) hA
    refine ⟨a₀, isExtremal_iff.mpr ⟨ha₀_mem, fun g h1 h2 ↦ ?_⟩⟩
    obtain ⟨g_lift, hg_lift⟩ := QuotientGroup.mk_surjective g.1
    obtain ⟨a0_lift, ha0_lift⟩ := QuotientGroup.mk_surjective a₀.1
    let gK : SL2 (bianchiField d) := bianchiSL2ToField d g_lift
    let aK : SL2 (bianchiField d) := bianchiSL2ToField d a0_lift
    have hgK_proj : projPSL (bianchiField d) gK = bianchiPSL2ToField d g.1 := by
      rw [← hg_lift]; exact (mapPSL2_mk_eq (bianchiRingToField d) g_lift).symm
    have haK_proj : projPSL (bianchiField d) aK = bianchiPSL2ToField d a₀.1 := by
      rw [← ha0_lift]; exact (mapPSL2_mk_eq (bianchiRingToField d) a0_lift).symm
    have hle1 : frobNormSq (bianchiField d) (gK * aK) ≤ frobNormSq (bianchiField d) aK := by
      have hmax := ha₀_max (g * a₀) h1
      have hproj1 : projPSL (bianchiField d) (gK * aK) = bianchiPSL2ToField d (g * a₀).1 := by
        rw [map_mul, hgK_proj, haK_proj, Subgroup.coe_mul, map_mul]
      rw [← frobNormSqPSL_mk (bianchiField d) (gK * aK), ← frobNormSqPSL_mk (bianchiField d) aK,
        hproj1, haK_proj]
      exact hmax
    have hle2 : frobNormSq (bianchiField d) (gK⁻¹ * aK) ≤ frobNormSq (bianchiField d) aK := by
      have hmax := ha₀_max (g⁻¹ * a₀) h2
      have hproj1 : projPSL (bianchiField d) (gK⁻¹ * aK) = bianchiPSL2ToField d (g⁻¹ * a₀).1 := by
        rw [map_mul, map_inv, hgK_proj, haK_proj, Subgroup.coe_mul, Subgroup.coe_inv, map_mul,
          map_inv]
      rw [← frobNormSqPSL_mk (bianchiField d) (gK⁻¹ * aK), ← frobNormSqPSL_mk (bianchiField d) aK,
        hproj1, haK_proj]
      exact hmax
    rcases sl2K_extremal_dichotomy (bianchiField d) gK aK hle1 hle2 with h1' | h2' | hlt
    · apply Subtype.ext
      apply bianchiPSL2ToField_injective d
      rw [← hgK_proj, h1', map_one, Subgroup.coe_one, map_one]
    · apply Subtype.ext
      apply bianchiPSL2ToField_injective d
      rw [← hgK_proj, h2', Subgroup.coe_one, map_one]
      exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)
    · have htr_val := trace_bianchiSL2ToField_val d g_lift
      rw [trace_map_subtype, htr_val] at hlt
      have hmem := hsub2 ((Matrix.trace g_lift.1 : bianchiRing d) : ℂ) (Matrix.trace g_lift.1).2 hlt
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      have hpow_triv : ∀ k : ℕ, k ≠ 0 → g ^ k = 1 → g = 1 := fun k hk hgk ↦
        htf.eq_of_pow_eq_pow_of_commute hk (Commute.one_right g) (by rw [hgk, one_pow])
      rcases hmem with hm1 | h0 | hp1
      · have htrK : Matrix.trace gK.1 = -1 := Subtype.ext (htr_val.trans hm1)
        have hgK3 : gK ^ 3 = 1 := (order_of_trace_neg_one htrK).1
        refine hpow_triv 3 (by decide) (Subtype.ext (bianchiPSL2ToField_injective d ?_))
        rw [Subgroup.coe_pow, Subgroup.coe_one, map_pow, map_one, ← hgK_proj, ← map_pow,
          hgK3, map_one]
      · have htrK : Matrix.trace gK.1 = 0 := Subtype.ext (htr_val.trans h0)
        have hgK2 : gK ^ 2 = negOneSL2 (bianchiField d) := (order_of_trace_zero htrK).1
        refine hpow_triv 2 (by decide) (Subtype.ext (bianchiPSL2ToField_injective d ?_))
        rw [Subgroup.coe_pow, Subgroup.coe_one, map_pow, map_one, ← hgK_proj, ← map_pow, hgK2]
        exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)
      · have htrK : Matrix.trace gK.1 = 1 := Subtype.ext (htr_val.trans hp1)
        have hgK3 : gK ^ 3 = negOneSL2 (bianchiField d) := (order_of_trace_one htrK).1
        refine hpow_triv 3 (by decide) (Subtype.ext (bianchiPSL2ToField_injective d ?_))
        rw [Subgroup.coe_pow, Subgroup.coe_one, map_pow, map_one, ← hgK_proj, ← map_pow, hgK3]
        exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)

end KappaPred.TraceGram

