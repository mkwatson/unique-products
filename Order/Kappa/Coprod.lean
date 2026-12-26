module

public import Order.Kappa.CoprodWord
public import Order.Kappa.Extensions
public import Order.Kappa.Strojnowski
public import Mathlib.GroupTheory.Coprod.Basic

/-!
# Exact free-product law for collision capacity

This file proves the exact free-product law for collision capacity:
`collisionCapacity (Monoid.Coprod G H) = max (collisionCapacity G) (collisionCapacity H)`.
-/

@[expose] public section

namespace Kappa

open Collision Finset CoprodWord
open scoped Pointwise

section FreeProductLaw

variable {G H : Type*} [Group G] [Group H]

/-- Key reduction step for the free-product law: if `collisionCapacity G ≤ k` (with `k ≥ 1`),
`HasMinMult X Y (k + 1)` in `G ∗ H`, and all maximum-length elements of `X` end in `G` while all
maximum-length elements of `Y` start in `G`, then there is `u : G` such that translating `(X, Y)`
to `(X * inl u⁻¹, inl u * Y)` strictly reduces both maximum word lengths. -/
private lemma coprod_shrink_left {k : ℕ} (hk1 : 1 ≤ k)
    (hG : collisionCapacity G ≤ (k : ℕ∞))
    {X Y : Finset (Monoid.Coprod G H)} (hXY : HasMinMult X Y (k + 1))
    {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hXle : ∀ x ∈ X, wordLen x ≤ r) (hYle : ∀ y ∈ Y, wordLen y ≤ s)
    (hXmax_ne : ∃ x ∈ X, wordLen x = r) (hYmax_ne : ∃ y ∈ Y, wordLen y = s)
    (hXend : ∀ x ∈ X, wordLen x = r → endsWithSide false (toWord x).toList)
    (hYstart : ∀ y ∈ Y, wordLen y = s → startsWithSide false (toWord y).toList) :
    ∃ u : G,
      (∀ x ∈ X, wordLen (x * Monoid.Coprod.inl u⁻¹) ≤ r - 1) ∧
      (∀ y ∈ Y, wordLen (Monoid.Coprod.inl u * y) ≤ s - 1) := by
  classical
  have hinl : Function.Injective (@Monoid.Coprod.inl G H _ _) := Monoid.Coprod.inl_injective
  let U : ReducedWord G H → Finset G := fun x₀ ↦
    X.preimage (fun u : G ↦ ofWord x₀ * Monoid.Coprod.inl u)
      (fun _ _ _ _ h ↦ hinl (mul_left_cancel h))
  let V : ReducedWord G H → Finset G := fun y₀ ↦
    Y.preimage (fun v : G ↦ Monoid.Coprod.inl v * ofWord y₀)
      (fun _ _ _ _ h ↦ hinl (mul_right_cancel h))
  -- Core claim: for any valid `(x₀, y₀)` with `U x₀` and `V y₀` both nonempty, `U x₀ = {u}` and
  -- `V y₀ = {u⁻¹}` for some `u : G`.
  have hslice : ∀ (x₀ y₀ : ReducedWord G H),
      x₀.length = r - 1 → ¬ endsWithSide false x₀.toList →
      y₀.length = s - 1 → ¬ startsWithSide false y₀.toList →
      (U x₀).Nonempty → (V y₀).Nonempty →
      ∃ u : G, U x₀ = {u} ∧ V y₀ = {u⁻¹} := by
    intro x₀ y₀ hx₀len hx₀end hy₀len hy₀start hUne hVne
    have hlow : ∀ w ∈ U x₀ * V y₀, w ≠ 1 → k + 1 ≤ repCount (U x₀) (V y₀) w := by
      intro w hw hw1
      obtain ⟨u₀, hu₀, v₀, hv₀, rfl⟩ := mem_mul.mp hw
      have hx₀u : ofWord x₀ * Monoid.Coprod.inl u₀ ∈ X :=
        (mem_preimage (f := fun u : G ↦ ofWord x₀ * Monoid.Coprod.inl u)).mp hu₀
      have hv₀y : Monoid.Coprod.inl v₀ * ofWord y₀ ∈ Y :=
        (mem_preimage (f := fun v : G ↦ Monoid.Coprod.inl v * ofWord y₀)).mp hv₀
      let g : Monoid.Coprod G H := ofWord x₀ * Monoid.Coprod.inl (u₀ * v₀) * ofWord y₀
      have hg_mem : g ∈ X * Y := by
        have heq : g = (ofWord x₀ * Monoid.Coprod.inl u₀) * (Monoid.Coprod.inl v₀ * ofWord y₀) := by
          simp [g, map_mul, mul_assoc]
        rw [heq]
        exact mul_mem_mul hx₀u hv₀y
      have hjoin1 : ∀ a b, x₀.toList.getLast? = some a →
          ([Sum.inl (u₀ * v₀)] : List (G ⊕ H)).head? = some b → side a ≠ side b := by
        intro a b ha hb
        have hb' : b = Sum.inl (u₀ * v₀) := Option.some.inj hb.symm
        subst hb'
        intro hEq
        apply hx₀end
        rw [endsWithSide, ha]
        exact hEq
      have hjoin2 : ∀ a b, (x₀.toList ++ [Sum.inl (u₀ * v₀)]).getLast? = some a →
          y₀.toList.head? = some b → side a ≠ side b := by
        intro a b ha hb
        have ha' : a = Sum.inl (u₀ * v₀) := by simpa using ha.symm
        subst ha'
        intro hEq
        apply hy₀start
        rw [startsWithSide, hb]
        exact hEq.symm
      let wg : ReducedWord G H :=
        { toList := x₀.toList ++ Sum.inl (u₀ * v₀) :: y₀.toList
          nontriv := fun c hc ↦ by
            rcases List.mem_append.mp hc with h | h
            · exact x₀.nontriv c h
            · rcases List.mem_cons.mp h with rfl | h'
              · exact hw1
              · exact y₀.nontriv c h'
          alt := by
            have h1 := isChain_append_of_boundary x₀.alt (List.IsChain.singleton _) hjoin1
            have h2 := isChain_append_of_boundary h1 y₀.alt hjoin2
            simpa [List.append_assoc] using h2 }
      have hwg_of : ofWord wg = g := by
        simp [ofWord, wg, g, evalLetter, mul_assoc]
      have hwg_to : (toWord g).toList = x₀.toList ++ Sum.inl (u₀ * v₀) :: y₀.toList := by
        rw [← hwg_of, toWord_ofWord]
      have hglen : wordLen g = r + s - 1 := by
        change (toWord g).toList.length = r + s - 1
        rw [hwg_to, List.length_append, List.length_cons]
        change x₀.length + (y₀.length + 1) = r + s - 1
        omega
      have hge : k + 1 ≤ repCount X Y g := hXY.2.2 g (by convert hg_mem)
      refine hge.trans ?_
      rw [repCount_eq_card_filter, repCount_eq_card_filter]
      have hcard_eq :
          (((U x₀) ×ˢ (V y₀)).filter fun p ↦ p.1 * p.2 = u₀ * v₀).card =
          ((X ×ˢ Y).filter fun p ↦ p.1 * p.2 = g).card := by
        refine card_bij
          (fun p _ ↦ (ofWord x₀ * Monoid.Coprod.inl p.1, Monoid.Coprod.inl p.2 * ofWord y₀))
          ?_ ?_ ?_
        · rintro ⟨u, v⟩ hp
          rw [mem_filter, mem_product] at hp ⊢
          refine ⟨⟨(mem_preimage (f := fun u : G ↦ ofWord x₀ * Monoid.Coprod.inl u)).mp hp.1.1,
            (mem_preimage (f := fun v : G ↦ Monoid.Coprod.inl v * ofWord y₀)).mp hp.1.2⟩, ?_⟩
          calc
            (ofWord x₀ * Monoid.Coprod.inl u) * (Monoid.Coprod.inl v * ofWord y₀)
                = ofWord x₀ * Monoid.Coprod.inl (u * v) * ofWord y₀ := by
                  simp [map_mul, mul_assoc]
            _ = g := by rw [hp.2]
        · rintro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ heq
          rw [Prod.mk.injEq] at heq
          exact Prod.ext (hinl (mul_left_cancel heq.1)) (hinl (mul_right_cancel heq.2))
        · rintro ⟨x, y⟩ hp
          rw [mem_filter, mem_product] at hp
          have hxlen : (toWord x).length ≤ r := hXle x hp.1.1
          have hylen : (toWord y).length ≤ s := hYle y hp.1.2
          have hprod : ofWord (toWord x) * ofWord (toWord y) = g := by
            rw [ofWord_toWord, ofWord_toWord, hp.2]
          have hcases := prod_toList_cases (toWord x) (toWord y)
          rw [hprod] at hcases
          rcases hcases with hdrop | hconcat | hmergeG | hmergeH
          · change wordLen g + 2 ≤ (toWord x).length + (toWord y).length at hdrop
            omega
          · rw [hwg_to] at hconcat
            have hconcat := hconcat.symm
            have hsum : (toWord x).length + (toWord y).length = r + s - 1 := by
              have hlen_eq := congrArg List.length hconcat
              rw [List.length_append, List.length_append, List.length_cons] at hlen_eq
              change (toWord x).length + (toWord y).length = x₀.length + (y₀.length + 1) at hlen_eq
              omega
            have hcasesLen : (toWord x).length = r ∨ (toWord x).length = r - 1 := by omega
            rcases hcasesLen with hxr | hxr1
            · have hconcat' : (toWord x).toList ++ (toWord y).toList =
                  (x₀.toList ++ [Sum.inl (u₀ * v₀)]) ++ y₀.toList := by
                simpa [List.append_assoc] using hconcat
              have hlenL : (toWord x).toList.length =
                  (x₀.toList ++ [Sum.inl (u₀ * v₀)]).length := by
                rw [List.length_append, List.length_singleton]
                change (toWord x).length = x₀.length + 1
                omega
              obtain ⟨hxlist, hylist⟩ := List.append_inj hconcat' hlenL
              have hx_eq : x = ofWord x₀ * Monoid.Coprod.inl (u₀ * v₀) := by
                rw [← ofWord_toWord x]
                simp [ofWord, hxlist, evalLetter]
              have hy_eq : y = Monoid.Coprod.inl 1 * ofWord y₀ := by
                rw [← ofWord_toWord y, map_one, one_mul]
                simp [ofWord, hylist]
              refine ⟨(u₀ * v₀, 1), mem_filter.mpr ⟨mem_product.mpr
                ⟨mem_preimage.mpr (hx_eq ▸ hp.1.1), mem_preimage.mpr (hy_eq ▸ hp.1.2)⟩,
                mul_one _⟩, Prod.ext hx_eq.symm hy_eq.symm⟩
            · have hlenL : (toWord x).toList.length = x₀.toList.length := by
                change (toWord x).length = x₀.length
                omega
              obtain ⟨hxlist, hylist⟩ := List.append_inj hconcat hlenL
              have hx_eq : x = ofWord x₀ * Monoid.Coprod.inl 1 := by
                rw [← ofWord_toWord x, map_one, mul_one]
                simp [ofWord, hxlist]
              have hy_eq : y = Monoid.Coprod.inl (u₀ * v₀) * ofWord y₀ := by
                rw [← ofWord_toWord y]
                simp [ofWord, hylist, evalLetter]
              refine ⟨(1, u₀ * v₀), mem_filter.mpr ⟨mem_product.mpr
                ⟨mem_preimage.mpr (hx_eq ▸ hp.1.1), mem_preimage.mpr (hy_eq ▸ hp.1.2)⟩,
                one_mul _⟩, Prod.ext hx_eq.symm hy_eq.symm⟩
          · obtain ⟨p, q, u₁, u₂, _, _, _, hpx, hqy, hmerged⟩ := hmergeG
            rw [hwg_to] at hmerged
            have hplen : p.length = r - 1 := by
              have h1 := congrArg List.length hpx
              have h2 := congrArg List.length hqy
              have h3 := congrArg List.length hmerged
              simp only [List.length_append, List.length_cons] at h1 h2 h3
              change (toWord x).length = p.length + 1 at h1
              change (toWord y).length = q.length + 1 at h2
              change x₀.length + (y₀.length + 1) = p.length + (q.length + 1) at h3
              omega
            have hlenL : p.length = x₀.toList.length := by
              change p.length = x₀.length
              omega
            obtain ⟨hp_eq, hrest⟩ := List.append_inj hmerged.symm hlenL
            have hcons := List.cons.inj hrest
            have huv : u₁ * u₂ = u₀ * v₀ := Sum.inl.inj hcons.1
            have hq_eq : q = y₀.toList := hcons.2
            have hx_eq : x = ofWord x₀ * Monoid.Coprod.inl u₁ := by
              rw [← ofWord_toWord x]
              simp [ofWord, hpx, hp_eq, evalLetter]
            have hy_eq : y = Monoid.Coprod.inl u₂ * ofWord y₀ := by
              rw [← ofWord_toWord y]
              simp [ofWord, hqy, hq_eq, evalLetter]
            refine ⟨(u₁, u₂), mem_filter.mpr ⟨mem_product.mpr
              ⟨mem_preimage.mpr (hx_eq ▸ hp.1.1), mem_preimage.mpr (hy_eq ▸ hp.1.2)⟩,
              huv⟩, Prod.ext hx_eq.symm hy_eq.symm⟩
          · obtain ⟨p, q, v₁, v₂, _, _, _, hpx, hqy, hmerged⟩ := hmergeH
            rw [hwg_to] at hmerged
            have hplen : p.length = r - 1 := by
              have h1 := congrArg List.length hpx
              have h2 := congrArg List.length hqy
              have h3 := congrArg List.length hmerged
              simp only [List.length_append, List.length_cons] at h1 h2 h3
              change (toWord x).length = p.length + 1 at h1
              change (toWord y).length = q.length + 1 at h2
              change x₀.length + (y₀.length + 1) = p.length + (q.length + 1) at h3
              omega
            have hlenL : p.length = x₀.toList.length := by
              change p.length = x₀.length
              omega
            obtain ⟨_, hrest⟩ := List.append_inj hmerged.symm hlenL
            have hcontra := (List.cons.inj hrest).1
            exact (Sum.inr_ne_inl hcontra).elim
      exact hcard_eq.ge
    have hcard_lt : (U x₀ * V y₀).card < 2 := by
      by_contra hge2
      push Not at hge2
      obtain ⟨A', B', hAB', _, _⟩ :=
        exists_hasMinMult_of_at_most_one_low hUne hVne (by convert hge2)
          ⟨1, fun w hw hw1 ↦ hlow w (by convert hw) hw1⟩
      have hcap : ((k + 1 : ℕ) : ℕ∞) ≤ collisionCapacity G :=
        le_sSup ⟨k + 1, rfl, m2_ne_top_iff.mpr ⟨A', B', hAB'⟩⟩
      have hle : ((k + 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := hcap.trans hG
      have : k + 1 ≤ k := by exact_mod_cast hle
      omega
    obtain ⟨u, hu⟩ := hUne
    obtain ⟨v, hv⟩ := hVne
    have hUV_pos : 0 < (U x₀ * V y₀).card := card_pos.mpr ⟨u * v, mul_mem_mul hu hv⟩
    have hUV_one : (U x₀ * V y₀).card = 1 := by omega
    have hUcard : (U x₀).card ≤ 1 := by
      have hle : (U x₀).card ≤ (U x₀ * V y₀).card :=
        card_le_card_of_injOn (fun a ↦ a * v) (fun a ha ↦ mul_mem_mul (mem_coe.mp ha) hv)
          (fun _ _ _ _ h ↦ mul_right_cancel h)
      omega
    have hVcard : (V y₀).card ≤ 1 := by
      have hle : (V y₀).card ≤ (U x₀ * V y₀).card :=
        card_le_card_of_injOn (fun b ↦ u * b) (fun b hb ↦ mul_mem_mul hu (mem_coe.mp hb))
          (fun _ _ _ _ h ↦ mul_left_cancel h)
      omega
    have hUeq : U x₀ = {u} := by
      have hpos : 0 < (U x₀).card := card_pos.mpr ⟨u, hu⟩
      obtain ⟨a, ha⟩ := card_eq_one.mp (by omega : (U x₀).card = 1)
      have hua : u = a := mem_singleton.mp (ha ▸ hu)
      rw [ha, hua]
    have hVeq : V y₀ = {v} := by
      have hpos : 0 < (V y₀).card := card_pos.mpr ⟨v, hv⟩
      obtain ⟨b, hb⟩ := card_eq_one.mp (by omega : (V y₀).card = 1)
      have hvb : v = b := mem_singleton.mp (hb ▸ hv)
      rw [hb, hvb]
    have huv1 : u * v = 1 := by
      by_contra hne1
      have hge := hlow (u * v) (mul_mem_mul hu hv) hne1
      rw [hUeq, hVeq, repCount_singleton] at hge
      omega
    exact ⟨u, hUeq, by rw [hVeq, eq_inv_of_mul_eq_one_right huv1]⟩
  have hdecompX : ∀ x ∈ X, wordLen x = r →
      ∃ (x₀ : ReducedWord G H) (u : G), u ≠ 1 ∧ x₀.length = r - 1 ∧
        ¬ endsWithSide false x₀.toList ∧ x = ofWord x₀ * Monoid.Coprod.inl u ∧
        (toWord x).toList = x₀.toList ++ [.inl u] := by
    intro x hx hxlen
    cases hrev : (toWord x).toList.reverse with
    | nil =>
      have : (toWord x).toList = [] := List.reverse_eq_nil_iff.mp hrev
      have : wordLen x = 0 := by simp [wordLen, ReducedWord.length, this]
      omega
    | cons a pRev =>
      have hlist : (toWord x).toList = pRev.reverse ++ [a] := by
        simpa using congrArg List.reverse hrev
      have ha_end : endsWithSide false (toWord x).toList := hXend x hx hxlen
      have haside : side a = false := by simpa [endsWithSide, hlist] using ha_end
      cases a with
      | inr _ => simp [side] at haside
      | inl u =>
        have hu : u ≠ 1 := (toWord x).nontriv (.inl u) (by rw [hlist]; simp)
        let x₀ : ReducedWord G H :=
          { toList := pRev.reverse
            nontriv := fun c hc ↦
              (toWord x).nontriv c (by rw [hlist]; exact List.mem_append_left _ hc)
            alt := isChain_left_of_append (hlist ▸ (toWord x).alt) }
        have hx₀len : x₀.length = r - 1 := by
          have := congrArg List.length hlist
          simp only [List.length_append, List.length_singleton] at this
          change wordLen x = x₀.length + 1 at this
          omega
        have hx₀end : ¬ endsWithSide false x₀.toList := by
          intro hbad
          cases hlast : x₀.toList.getLast? with
          | none => simp [endsWithSide, hlast] at hbad
          | some c =>
            have hcs : side c = false := by simpa [endsWithSide, hlast] using hbad
            have hne := isChain_rel_append (hlist ▸ (toWord x).alt) hlast rfl
            rw [hcs] at hne
            exact hne rfl
        have hxeq : x = ofWord x₀ * Monoid.Coprod.inl u := by
          rw [← ofWord_toWord x]
          simp [ofWord, x₀, hlist, evalLetter]
        exact ⟨x₀, u, hu, hx₀len, hx₀end, hxeq, hlist⟩
  have hdecompY : ∀ y ∈ Y, wordLen y = s →
      ∃ (y₀ : ReducedWord G H) (v : G), v ≠ 1 ∧ y₀.length = s - 1 ∧
        ¬ startsWithSide false y₀.toList ∧ y = Monoid.Coprod.inl v * ofWord y₀ ∧
        (toWord y).toList = .inl v :: y₀.toList := by
    intro y hy hylen
    cases hlist : (toWord y).toList with
    | nil =>
      have : wordLen y = 0 := by simp [wordLen, ReducedWord.length, hlist]
      omega
    | cons b q =>
      have hb_start : startsWithSide false (toWord y).toList := hYstart y hy hylen
      have hbside : side b = false := by simpa [startsWithSide, hlist] using hb_start
      cases b with
      | inr _ => simp [side] at hbside
      | inl v =>
        have hv : v ≠ 1 := (toWord y).nontriv (.inl v) (by rw [hlist]; simp)
        let y₀ : ReducedWord G H :=
          { toList := q
            nontriv := fun c hc ↦
              (toWord y).nontriv c (by rw [hlist]; exact List.mem_cons_of_mem _ hc)
            alt := isChain_tail (hlist ▸ (toWord y).alt) }
        have hy₀len : y₀.length = s - 1 := by
          have := congrArg List.length hlist
          simp only [List.length_cons] at this
          change wordLen y = y₀.length + 1 at this
          omega
        have hy₀start : ¬ startsWithSide false y₀.toList := by
          intro hbad
          cases q with
          | nil => simp [startsWithSide, y₀] at hbad
          | cons c t =>
            have hcs : side c = false := by simpa [startsWithSide, y₀] using hbad
            have hne := (List.isChain_cons_cons.mp (hlist ▸ (toWord y).alt)).1
            rw [hcs] at hne
            exact hne rfl
        have hyeq : y = Monoid.Coprod.inl v * ofWord y₀ := by
          rw [← ofWord_toWord y]
          simp [ofWord, y₀, hlist, evalLetter]
        exact ⟨y₀, v, hv, hy₀len, hy₀start, hyeq, rfl⟩
  obtain ⟨xb, hxb, hxb_len⟩ := hXmax_ne
  obtain ⟨yb, hyb, hyb_len⟩ := hYmax_ne
  obtain ⟨x₀b, ub, hub_ne, hx₀b_len, hx₀b_end, hxb_eq, _⟩ := hdecompX xb hxb hxb_len
  obtain ⟨y₀b, vb, hvb_ne, hy₀b_len, hy₀b_start, hyb_eq, _⟩ := hdecompY yb hyb hyb_len
  have hub_mem : ub ∈ U x₀b := mem_preimage.mpr (hxb_eq ▸ hxb)
  have hvb_mem : vb ∈ V y₀b := mem_preimage.mpr (hyb_eq ▸ hyb)
  obtain ⟨u, hUbase, hVbase⟩ :=
    hslice x₀b y₀b hx₀b_len hx₀b_end hy₀b_len hy₀b_start ⟨ub, hub_mem⟩ ⟨vb, hvb_mem⟩
  have hu_eq : ub = u := mem_singleton.mp (hUbase ▸ hub_mem)
  have hu_ne : u ≠ 1 := hu_eq ▸ hub_ne
  refine ⟨u, ?_, ?_⟩
  · intro x hx
    have hle := hXle x hx
    by_cases hxr : wordLen x = r
    · obtain ⟨x₀, u', _, hx₀len, hx₀end, hxeq, _⟩ := hdecompX x hx hxr
      have hu'_mem : u' ∈ U x₀ := mem_preimage.mpr (hxeq ▸ hx)
      obtain ⟨u'', hU', hV'⟩ :=
        hslice x₀ y₀b hx₀len hx₀end hy₀b_len hy₀b_start ⟨u', hu'_mem⟩ ⟨vb, hvb_mem⟩
      have hu''_eq : u'' = u := inv_inj.mp (singleton_injective (hV'.symm.trans hVbase))
      have hu'_eq : u' = u := (mem_singleton.mp (hU' ▸ hu'_mem)).trans hu''_eq
      rw [hxeq, hu'_eq, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
      simpa [wordLen, toWord_ofWord] using hx₀len.le
    · by_cases hxr1 : wordLen x = r - 1
      · have hx_end : endsWithSide false (toWord x).toList := by
          by_contra hnot
          have h1U : (1 : G) ∈ U (toWord x) :=
            mem_preimage.mpr (by rw [ofWord_toWord, map_one, mul_one]; exact hx)
          obtain ⟨u'', hU', hV'⟩ :=
            hslice (toWord x) y₀b hxr1 hnot hy₀b_len hy₀b_start ⟨1, h1U⟩ ⟨vb, hvb_mem⟩
          have hu''_eq : u'' = u := inv_inj.mp (singleton_injective (hV'.symm.trans hVbase))
          have h1eq : (1 : G) = u := (mem_singleton.mp (hU' ▸ h1U)).trans hu''_eq
          exact hu_ne h1eq.symm
        cases hrev : (toWord x).toList.reverse with
        | nil =>
          have hnil : (toWord x).toList = [] := List.reverse_eq_nil_iff.mp hrev
          simp [endsWithSide, hnil] at hx_end
        | cons a pRev =>
          have hlist : (toWord x).toList = pRev.reverse ++ [a] := by
            simpa using congrArg List.reverse hrev
          have haside : side a = false := by simpa [endsWithSide, hlist] using hx_end
          cases a with
          | inr _ => simp [side] at haside
          | inl w =>
            let xp : ReducedWord G H :=
              { toList := pRev.reverse
                nontriv := fun c hc ↦
                  (toWord x).nontriv c (by rw [hlist]; exact List.mem_append_left _ hc)
                alt := isChain_left_of_append (hlist ▸ (toWord x).alt) }
            have hx_eq : x = ofWord xp * Monoid.Coprod.inl w := by
              rw [← ofWord_toWord x]
              simp [ofWord, xp, hlist, evalLetter]
            have hxplen : xp.length + 1 = r - 1 := by
              have := congrArg List.length hlist
              simp only [List.length_append, List.length_singleton] at this
              change wordLen x = xp.length + 1 at this
              omega
            rw [hx_eq, mul_assoc, ← map_mul]
            have hle1 := wordLen_mul_le (ofWord xp) (Monoid.Coprod.inl (w * u⁻¹))
            have hxp_wl : wordLen (ofWord xp) = xp.length := by simp [wordLen, toWord_ofWord]
            have hinl_le : wordLen (Monoid.Coprod.inl (w * u⁻¹) : Monoid.Coprod G H) ≤ 1 := by
              change (consLeft (w * u⁻¹) emptyWord).length ≤ 1
              simpa [emptyWord, ReducedWord.length] using consLeft_length_le (w * u⁻¹) emptyWord
            omega
      · have hle1 := wordLen_mul_le x (Monoid.Coprod.inl u⁻¹)
        have hinl_le : wordLen (Monoid.Coprod.inl u⁻¹ : Monoid.Coprod G H) ≤ 1 := by
          change (consLeft u⁻¹ emptyWord).length ≤ 1
          simpa [emptyWord, ReducedWord.length] using consLeft_length_le u⁻¹ emptyWord
        omega
  · intro y hy
    have hle := hYle y hy
    by_cases hys : wordLen y = s
    · obtain ⟨y₀, v', _, hy₀len, hy₀start, hyeq, _⟩ := hdecompY y hy hys
      have hv'_mem : v' ∈ V y₀ := mem_preimage.mpr (hyeq ▸ hy)
      obtain ⟨u'', hU', hV'⟩ :=
        hslice x₀b y₀ hx₀b_len hx₀b_end hy₀len hy₀start ⟨ub, hub_mem⟩ ⟨v', hv'_mem⟩
      have hu''_eq : u'' = u := singleton_injective (hU'.symm.trans hUbase)
      have hv'_eq : v' = u⁻¹ := by
        have := mem_singleton.mp (hV' ▸ hv'_mem)
        rw [this, hu''_eq]
      rw [hyeq, hv'_eq, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
      simpa [wordLen, toWord_ofWord] using hy₀len.le
    · by_cases hys1 : wordLen y = s - 1
      · have hy_start : startsWithSide false (toWord y).toList := by
          by_contra hnot
          have h1V : (1 : G) ∈ V (toWord y) :=
            mem_preimage.mpr (by rw [ofWord_toWord, map_one, one_mul]; exact hy)
          obtain ⟨u'', hU', hV'⟩ :=
            hslice x₀b (toWord y) hx₀b_len hx₀b_end hys1 hnot ⟨ub, hub_mem⟩ ⟨1, h1V⟩
          have hu''_eq : u'' = u := singleton_injective (hU'.symm.trans hUbase)
          have h1eq : (1 : G) = u⁻¹ := by
            have := mem_singleton.mp (hV' ▸ h1V)
            rw [this, hu''_eq]
          exact hu_ne (inv_eq_one.mp h1eq.symm)
        cases hlist : (toWord y).toList with
        | nil => simp [startsWithSide, hlist] at hy_start
        | cons b q =>
          have hbside : side b = false := by simpa [startsWithSide, hlist] using hy_start
          cases b with
          | inr _ => simp [side] at hbside
          | inl w =>
            rw [wordLen, toWord_mul]
            change (consLeft u (toWord y)).length ≤ s - 1
            have hcons : (consLeft u (toWord y)).length ≤ (toWord y).length := by
              change (consLeftList u (toWord y).toList).length ≤ (toWord y).toList.length
              rw [hlist]
              by_cases huw : u * w = 1
              · simp [consLeftList, hu_ne, huw]
              · simp [consLeftList, hu_ne, huw]
            change (toWord y).length = s - 1 at hys1
            omega
      · have hle1 := wordLen_mul_le (Monoid.Coprod.inl u) y
        have hinl_le : wordLen (Monoid.Coprod.inl u : Monoid.Coprod G H) ≤ 1 := by
          change (consLeft u emptyWord).length ≤ 1
          simpa [emptyWord, ReducedWord.length] using consLeft_length_le u emptyWord
        omega

/-- Translating `(X, Y)` to `(X * z⁻¹, z * Y)` preserves `HasMinMult`. -/
private lemma hasMinMult_translate_middle {M : Type*} [Group M] {X Y : Finset M} {k : ℕ}
    (hXY : HasMinMult X Y k) (z : M) :
    HasMinMult (X.map (Equiv.mulRight z⁻¹).toEmbedding)
      (Y.map (Equiv.mulLeft z).toEmbedding) k := by
  classical
  refine ⟨hXY.1.map, hXY.2.1.map, fun g hg ↦ ?_⟩
  obtain ⟨x', hx', y', hy', rfl⟩ :=
    (@mem_mul M (fun a b ↦ Classical.propDecidable (a = b)) _ _ _ _).mp hg
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hx'
  obtain ⟨y, hy, rfl⟩ := mem_map.mp hy'
  change k ≤ repCount _ _ ((x * z⁻¹) * (z * y))
  have hprod : (x * z⁻¹) * (z * y) = x * y := by rw [mul_assoc, inv_mul_cancel_left]
  rw [hprod]
  have hrep : repCount (X.map (Equiv.mulRight z⁻¹).toEmbedding)
      (Y.map (Equiv.mulLeft z).toEmbedding) (x * y) = repCount X Y (x * y) := by
    rw [repCount_eq_card_filter, repCount_eq_card_filter]
    symm
    refine card_bij (fun p _ ↦ (p.1 * z⁻¹, z * p.2)) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      rw [mem_filter, mem_product] at hp ⊢
      refine ⟨⟨(mem_map' _).mpr hp.1.1, (mem_map' _).mpr hp.1.2⟩, ?_⟩
      rw [mul_assoc, inv_mul_cancel_left, hp.2]
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
      rw [Prod.mk.injEq] at heq
      exact Prod.ext (mul_right_cancel heq.1) (mul_left_cancel heq.2)
    · rintro ⟨a', b'⟩ hp
      rw [mem_filter, mem_product] at hp
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hp.1.1
      obtain ⟨b, hb, rfl⟩ := mem_map.mp hp.1.2
      refine ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, ?_⟩, rfl⟩
      have h2 := hp.2
      change (a * z⁻¹) * (z * b) = x * y at h2
      rwa [mul_assoc, inv_mul_cancel_left] at h2
  rw [hrep]
  exact hXY.2.2 (x * y) (by convert mul_mem_mul hx hy)

/-- **Exact free-product law**: for arbitrary groups `G` and `H`, the collision capacity of the
free product `G ∗ H` equals `max (collisionCapacity G) (collisionCapacity H)`. -/
theorem collisionCapacity_coprod (G H : Type*) [Group G] [Group H] :
    collisionCapacity (Monoid.Coprod G H) = max (collisionCapacity G) (collisionCapacity H) := by
  classical
  have hinl : Function.Injective (@Monoid.Coprod.inl G H _ _) := Monoid.Coprod.inl_injective
  have hinr : Function.Injective (@Monoid.Coprod.inr G H _ _) := Monoid.Coprod.inr_injective
  have hge : max (collisionCapacity G) (collisionCapacity H) ≤
      collisionCapacity (Monoid.Coprod G H) :=
    max_le (collisionCapacity_le_of_injective Monoid.Coprod.inl.toMulHom hinl)
      (collisionCapacity_le_of_injective Monoid.Coprod.inr.toMulHom hinr)
  refine le_antisymm ?_ hge
  by_cases htop : max (collisionCapacity G) (collisionCapacity H) = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hk]
    have hGk : collisionCapacity G ≤ (k : ℕ∞) := (le_max_left _ _).trans hk.ge
    have hHk : collisionCapacity H ≤ (k : ℕ∞) := (le_max_right _ _).trans hk.ge
    have hk1 : 1 ≤ k := by
      have : (1 : ℕ∞) ≤ (k : ℕ∞) := (one_le_collisionCapacity G).trans hGk
      exact_mod_cast this
    suffices hno : ∀ n : ℕ, ∀ X Y : Finset (Monoid.Coprod G H),
        HasMinMult X Y (k + 1) →
        ∀ r s : ℕ, r + s = n →
          (∀ x ∈ X, wordLen x ≤ r) → (∀ y ∈ Y, wordLen y ≤ s) → False by
      refine sSup_le ?_
      rintro _ ⟨m, rfl, hm⟩
      have hmk : m ≤ k := by
        by_contra hgt
        obtain ⟨X, Y, hXY⟩ := m2_ne_top_iff.mp hm
        have hXYk : HasMinMult X Y (k + 1) := hXY.anti (by omega)
        exact hno (X.sup wordLen + Y.sup wordLen) X Y hXYk (X.sup wordLen) (Y.sup wordLen) rfl
          (fun x hx ↦ le_sup (f := wordLen) hx) (fun y hy ↦ le_sup (f := wordLen) hy)
      exact_mod_cast hmk
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro X Y hXY r₀ s₀ hrs₀ hXle₀ hYle₀
      let r : ℕ := X.sup wordLen
      let s : ℕ := Y.sup wordLen
      have hXle : ∀ x ∈ X, wordLen x ≤ r := fun x hx ↦ le_sup (f := wordLen) hx
      have hYle : ∀ y ∈ Y, wordLen y ≤ s := fun y hy ↦ le_sup (f := wordLen) hy
      have hr_le : r ≤ r₀ := Finset.sup_le hXle₀
      have hs_le : s ≤ s₀ := Finset.sup_le hYle₀
      obtain ⟨xmax, hxmax, hxmax_len⟩ := exists_mem_eq_sup X hXY.1 wordLen
      obtain ⟨ymax, hymax, hymax_len⟩ := exists_mem_eq_sup Y hXY.2.1 wordLen
      have hr1 : 1 ≤ r := by
        by_contra hr0
        have hr0' : r = 0 := by omega
        have hX1 : X = {1} := by
          ext x
          simp only [mem_singleton]
          constructor
          · intro hx
            exact (wordLen_eq_zero_iff x).mp (Nat.le_zero.mp (hr0' ▸ hXle x hx))
          · rintro rfl
            have hxmax1 : xmax = 1 :=
              (wordLen_eq_zero_iff xmax).mp (Nat.le_zero.mp (hr0' ▸ hxmax_len.symm.le))
            exact hxmax1 ▸ hxmax
        have hrep1 : repCount X Y (1 * ymax) = 1 := by
          rw [hX1, repCount_eq_one_iff]
          refine ⟨1, mem_singleton_self 1, ymax, hymax, rfl, fun a b ha _ hab ↦ ?_⟩
          have ha1 : a = 1 := mem_singleton.mp ha
          subst ha1
          exact ⟨rfl, mul_left_cancel hab⟩
        have h1X : (1 : Monoid.Coprod G H) ∈ X := by rw [hX1]; exact mem_singleton_self 1
        have hge := hXY.2.2 (1 * ymax) (by convert mul_mem_mul h1X hymax)
        omega
      have hs1 : 1 ≤ s := by
        by_contra hs0
        have hs0' : s = 0 := by omega
        have hY1 : Y = {1} := by
          ext y
          simp only [mem_singleton]
          constructor
          · intro hy
            exact (wordLen_eq_zero_iff y).mp (Nat.le_zero.mp (hs0' ▸ hYle y hy))
          · rintro rfl
            have hymax1 : ymax = 1 :=
              (wordLen_eq_zero_iff ymax).mp (Nat.le_zero.mp (hs0' ▸ hymax_len.symm.le))
            exact hymax1 ▸ hymax
        have hrep1 : repCount X Y (xmax * 1) = 1 := by
          rw [hY1, repCount_eq_one_iff]
          refine ⟨xmax, hxmax, 1, mem_singleton_self 1, rfl, fun a b _ hb hab ↦ ?_⟩
          have hb1 : b = 1 := mem_singleton.mp hb
          subst hb1
          exact ⟨mul_right_cancel hab, rfl⟩
        have h1Y : (1 : Monoid.Coprod G H) ∈ Y := by rw [hY1]; exact mem_singleton_self 1
        have hge := hXY.2.2 (xmax * 1) (by convert mul_mem_mul hxmax h1Y)
        omega
      have hsame_side : ∀ x ∈ X, wordLen x = r → ∀ y ∈ Y, wordLen y = s →
          ∀ a b, (toWord x).toList.getLast? = some a →
            (toWord y).toList.head? = some b → side a = side b := by
        intro x hx hxlen y hy hylen a b ha hb
        by_contra hne
        have hcat : (toWord (x * y)).toList = (toWord x).toList ++ (toWord y).toList :=
          toWord_mul_of_boundary_ne x y (fun a' b' ha' hb' ↦ by
            have h1 := Option.some.inj (ha.symm.trans ha')
            have h2 := Option.some.inj (hb.symm.trans hb')
            subst h1; subst h2; exact hne)
        have huniq : UniqueMul X Y x y := by
          intro x' y' hx' hy' hxy'
          have hlen_xy : wordLen (x * y) = r + s := by
            change (toWord (x * y)).toList.length = r + s
            rw [hcat, List.length_append]
            exact congrArg₂ (· + ·) hxlen hylen
          have hx'le := hXle x' hx'
          have hy'le := hYle y' hy'
          have hprod' : ofWord (toWord x') * ofWord (toWord y') = x * y := by
            rw [ofWord_toWord, ofWord_toWord, hxy']
          have hcases := prod_toList_cases (toWord x') (toWord y')
          rw [hprod'] at hcases
          rcases hcases with hdrop | hcat' | hmergeG | hmergeH
          · change wordLen (x * y) + 2 ≤ wordLen x' + wordLen y' at hdrop
            omega
          · have hlen_eq : wordLen x' + wordLen y' = r + s := by
              have := congrArg List.length hcat'
              rw [List.length_append] at this
              change wordLen (x * y) = wordLen x' + wordLen y' at this
              omega
            have hx'r : (toWord x').toList.length = (toWord x).toList.length := by
              change wordLen x' = wordLen x; omega
            have heq_cat : (toWord x').toList ++ (toWord y').toList =
                (toWord x).toList ++ (toWord y).toList := hcat'.symm.trans hcat
            obtain ⟨hxw, hyw⟩ := List.append_inj heq_cat hx'r
            exact ⟨toWord_injective (ReducedWord.ext hxw), toWord_injective (ReducedWord.ext hyw)⟩
          · obtain ⟨p, q, _, _, _, _, _, hpx, hqy, hm⟩ := hmergeG
            have h1 := congrArg List.length hpx
            have h2 := congrArg List.length hqy
            have h3 := congrArg List.length hm
            simp only [List.length_append, List.length_cons] at h1 h2 h3
            change wordLen x' = p.length + 1 at h1
            change wordLen y' = q.length + 1 at h2
            change wordLen (x * y) = p.length + (q.length + 1) at h3
            omega
          · obtain ⟨p, q, _, _, _, _, _, hpx, hqy, hm⟩ := hmergeH
            have h1 := congrArg List.length hpx
            have h2 := congrArg List.length hqy
            have h3 := congrArg List.length hm
            simp only [List.length_append, List.length_cons] at h1 h2 h3
            change wordLen x' = p.length + 1 at h1
            change wordLen y' = q.length + 1 at h2
            change wordLen (x * y) = p.length + (q.length + 1) at h3
            omega
        have hrep1 := repCount_eq_one_of_uniqueMul hx hy huniq
        have hge := hXY.2.2 (x * y) (by convert mul_mem_mul hx hy)
        omega
      cases hyhead : (toWord ymax).toList.head? with
      | none =>
        have hnil : (toWord ymax).toList = [] := List.head?_eq_none_iff.mp hyhead
        have : wordLen ymax = 0 := by simp [wordLen, ReducedWord.length, hnil]
        omega
      | some bmax =>
        cases hsideb : side bmax with
        | false =>
          have hXend : ∀ x ∈ X, wordLen x = r → endsWithSide false (toWord x).toList := by
            intro x hx hxlen
            cases hxlast : (toWord x).toList.getLast? with
            | none =>
              have hnil : (toWord x).toList = [] := List.getLast?_eq_none_iff.mp hxlast
              have : wordLen x = 0 := by simp [wordLen, ReducedWord.length, hnil]
              omega
            | some a =>
              have := hsame_side x hx hxlen ymax hymax hymax_len.symm a bmax hxlast hyhead
              simp [endsWithSide, hxlast, this, hsideb]
          have hYstart : ∀ y ∈ Y, wordLen y = s → startsWithSide false (toWord y).toList := by
            intro y hy hylen
            cases hxlast : (toWord xmax).toList.getLast? with
            | none =>
              have hnil : (toWord xmax).toList = [] := List.getLast?_eq_none_iff.mp hxlast
              have : wordLen xmax = 0 := by simp [wordLen, ReducedWord.length, hnil]
              omega
            | some amax =>
              cases hyl : (toWord y).toList.head? with
              | none =>
                have hnil : (toWord y).toList = [] := List.head?_eq_none_iff.mp hyl
                have : wordLen y = 0 := by simp [wordLen, ReducedWord.length, hnil]
                omega
              | some b =>
                have h1 := hsame_side xmax hxmax hxmax_len.symm ymax hymax hymax_len.symm
                  amax bmax hxlast hyhead
                have h2 := hsame_side xmax hxmax hxmax_len.symm y hy hylen amax b hxlast hyl
                simp [startsWithSide, hyl, ← h2, h1, hsideb]
          obtain ⟨u, hXu, hYu⟩ := coprod_shrink_left hk1 hGk hXY hr1 hs1 hXle hYle
            ⟨xmax, hxmax, hxmax_len.symm⟩ ⟨ymax, hymax, hymax_len.symm⟩ hXend hYstart
          have hX'Y' := hasMinMult_translate_middle hXY (Monoid.Coprod.inl u)
          refine ih ((r - 1) + (s - 1)) (by omega) _ _ hX'Y' (r - 1) (s - 1) rfl ?_ ?_
          · intro x' hx'
            obtain ⟨x, hx, rfl⟩ := mem_map.mp hx'
            change wordLen (x * (Monoid.Coprod.inl u)⁻¹) ≤ r - 1
            rw [← map_inv]
            exact hXu x hx
          · intro y' hy'
            obtain ⟨y, hy, rfl⟩ := mem_map.mp hy'
            exact hYu y hy
        | true =>
          let sw : Monoid.Coprod G H →* Monoid.Coprod H G := Monoid.Coprod.swap G H
          have hsw_inj : Function.Injective sw := Monoid.Coprod.swap_injective
          have hsw_word : ∀ z : Monoid.Coprod G H,
              (toWord (sw z)).toList = (toWord z).toList.map Sum.swap := by
            intro z
            let wz : ReducedWord H G :=
              { toList := (toWord z).toList.map Sum.swap
                nontriv := fun c hc ↦ by
                  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
                  cases a <;> exact (toWord z).nontriv _ ha
                alt := by
                  have hmap : ∀ l : List (G ⊕ H), l.IsChain (fun a b ↦ side a ≠ side b) →
                      (l.map Sum.swap).IsChain (fun a b ↦ side a ≠ side b) := by
                    intro l hl
                    induction l with
                    | nil => exact List.IsChain.nil
                    | cons a t ih =>
                      cases t with
                      | nil => exact List.IsChain.singleton _
                      | cons b u =>
                        have ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hl
                        refine List.isChain_cons_cons.mpr ⟨?_, ih hrest⟩
                        cases a <;> cases b <;> simp [side, Sum.swap] at hab ⊢
                  exact hmap _ (toWord z).alt }
            have hof : ofWord wz = sw z := by
              rw [← ofWord_toWord z]
              simp only [ofWord, wz, List.map_map, map_list_prod]
              congr 1
              apply List.map_congr_left
              intro a _
              cases a <;> simp [evalLetter, sw]
            have := congrArg ReducedWord.toList (toWord_ofWord wz)
            rw [hof] at this
            exact this
          have hsw_len : ∀ z : Monoid.Coprod G H, wordLen (sw z) = wordLen z := fun z ↦ by
            simp [wordLen, ReducedWord.length, hsw_word z]
          let Xs := X.map ⟨sw, hsw_inj⟩
          let Ys := Y.map ⟨sw, hsw_inj⟩
          have hXsYs : HasMinMult Xs Ys (k + 1) := hXY.map sw.toMulHom hsw_inj
          have hXsle : ∀ x ∈ Xs, wordLen x ≤ r := by
            intro x hx; obtain ⟨z, hz, rfl⟩ := mem_map.mp hx
            change wordLen (sw z) ≤ r; rw [hsw_len]; exact hXle z hz
          have hYsle : ∀ y ∈ Ys, wordLen y ≤ s := by
            intro y hy; obtain ⟨z, hz, rfl⟩ := mem_map.mp hy
            change wordLen (sw z) ≤ s; rw [hsw_len]; exact hYle z hz
          have hXsend : ∀ x ∈ Xs, wordLen x = r → endsWithSide false (toWord x).toList := by
            intro x hx hxlen
            obtain ⟨z, hz, rfl⟩ := mem_map.mp hx
            change wordLen (sw z) = r at hxlen
            rw [hsw_len] at hxlen
            cases hzlast : (toWord z).toList.getLast? with
            | none =>
              have hnil : (toWord z).toList = [] := List.getLast?_eq_none_iff.mp hzlast
              have : wordLen z = 0 := by simp [wordLen, ReducedWord.length, hnil]
              omega
            | some a =>
              have ha := hsame_side z hz hxlen ymax hymax hymax_len.symm a bmax hzlast hyhead
              rw [hsideb] at ha
              have hlast : (toWord (sw z)).toList.getLast? = some a.swap := by
                rw [hsw_word, List.getLast?_map, hzlast]; rfl
              cases a with
              | inl _ => simp [side] at ha
              | inr _ =>
                change endsWithSide false (toWord (sw z)).toList
                simp [endsWithSide, hlast, side]
          have hYsstart : ∀ y ∈ Ys, wordLen y = s → startsWithSide false (toWord y).toList := by
            intro y hy hylen
            obtain ⟨z, hz, rfl⟩ := mem_map.mp hy
            change wordLen (sw z) = s at hylen
            rw [hsw_len] at hylen
            cases hxlast : (toWord xmax).toList.getLast? with
            | none =>
              have hnil : (toWord xmax).toList = [] := List.getLast?_eq_none_iff.mp hxlast
              have : wordLen xmax = 0 := by simp [wordLen, ReducedWord.length, hnil]
              omega
            | some amax =>
              cases hzhead : (toWord z).toList.head? with
              | none =>
                have hnil : (toWord z).toList = [] := List.head?_eq_none_iff.mp hzhead
                have : wordLen z = 0 := by simp [wordLen, ReducedWord.length, hnil]
                omega
              | some b =>
                have h1 := hsame_side xmax hxmax hxmax_len.symm ymax hymax hymax_len.symm
                  amax bmax hxlast hyhead
                have h2 := hsame_side xmax hxmax hxmax_len.symm z hz hylen amax b hxlast hzhead
                have hb : side b = true := by rw [← h2, h1, hsideb]
                have hhd : (toWord (sw z)).toList.head? = some b.swap := by
                  rw [hsw_word, List.head?_map, hzhead]; rfl
                cases b with
                | inl _ => simp [side] at hb
                | inr _ =>
                  change startsWithSide false (toWord (sw z)).toList
                  simp [startsWithSide, hhd, side]
          obtain ⟨v, hXv, hYv⟩ := coprod_shrink_left hk1 hHk hXsYs hr1 hs1 hXsle hYsle
            ⟨sw xmax, (mem_map' _).mpr hxmax, by rw [hsw_len]; exact hxmax_len.symm⟩
            ⟨sw ymax, (mem_map' _).mpr hymax, by rw [hsw_len]; exact hymax_len.symm⟩
            hXsend hYsstart
          have hX'Y' := hasMinMult_translate_middle hXY (Monoid.Coprod.inr v)
          refine ih ((r - 1) + (s - 1)) (by omega) _ _ hX'Y' (r - 1) (s - 1) rfl ?_ ?_
          · intro x' hx'
            obtain ⟨x, hx, rfl⟩ := mem_map.mp hx'
            have h := hXv (sw x) ((mem_map' _).mpr hx)
            have hswx : sw (x * (Monoid.Coprod.inr v)⁻¹) = sw x * Monoid.Coprod.inl v⁻¹ := by
              simp [sw, map_mul, map_inv]
            change wordLen (x * (Monoid.Coprod.inr v)⁻¹) ≤ r - 1
            rwa [← hswx, hsw_len] at h
          · intro y' hy'
            obtain ⟨y, hy, rfl⟩ := mem_map.mp hy'
            have h := hYv (sw y) ((mem_map' _).mpr hy)
            have hswy : sw (Monoid.Coprod.inr v * y) = Monoid.Coprod.inl v * sw y := by
              simp [sw, map_mul]
            change wordLen (Monoid.Coprod.inr v * y) ≤ s - 1
            rwa [← hswy, hsw_len] at h

end FreeProductLaw

end Kappa
