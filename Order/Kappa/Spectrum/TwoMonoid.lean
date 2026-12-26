module

public import Order.Kappa.Spectrum.Statement
import Mathlib.Data.Finset.Prod

/-!
# Quantitative Two-Monoid Bound and Exact Inclusion-Minimality

This module proves the three two-monoid theorems from `Order.Kappa.Spectrum.Statement`:
`hasMinMult_twoMonoid`, `m2_two_le_of_twoMonoid`, and `twoMonoid_inclusion_minimal`.
-/

@[expose] public section

namespace Spectrum.Proof

open Collision Finset
open scoped Pointwise

universe u

section TwoMonoid

variable {G : Type u} [Group G]

private lemma prod_take_succ_mul {α : Type*} [Monoid α] (l : List α) {i : ℕ} (hi : i < l.length) :
    (l.take i).prod * l[i] = (l.take (i + 1)).prod := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.prod_append,
    List.prod_singleton]

private lemma prod_drop_eq_mul {α : Type*} [Monoid α] (l : List α) {i : ℕ} (hi : i < l.length) :
    l[i] * (l.drop (i + 1)).prod = (l.drop i).prod := by
  rw [← List.cons_getElem_drop_succ (h := hi), List.prod_cons]

/-- Cyclic successor on `Fin m` (`m > 0`). -/
private def finNext {m : ℕ} (hm : 0 < m) (i : Fin m) : Fin m :=
  if h : i.1 + 1 < m then ⟨i.1 + 1, h⟩ else ⟨0, hm⟩

private lemma finNext_finPrev {m : ℕ} (hm : 0 < m) (i : Fin m) :
    finNext hm (finPrev hm i) = i := by
  ext
  by_cases h0 : i.1 = 0
  · simp only [finNext, finPrev, h0, ↓reduceDIte]
    have hnot : ¬ (m - 1 + 1 < m) := by omega
    simp [hnot]
  · simp only [finNext, finPrev, h0, ↓reduceDIte]
    have hlt : i.1 - 1 + 1 < m := by omega
    simp [hlt]
    omega

private lemma finPrev_finNext {m : ℕ} (hm : 0 < m) (i : Fin m) :
    finPrev hm (finNext hm i) = i := by
  ext
  by_cases hlt : i.1 + 1 < m
  · simp [finNext, finPrev, hlt]
  · simp only [finNext, finPrev, hlt, ↓reduceDIte]
    omega

private lemma card_twoMonoidIdx (ps : List ℕ) :
    Fintype.card (TwoMonoidIdx ps) = (ps.map (· + 1)).sum := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [← List.sum_ofFn (f := fun i : Fin ps.length ↦ ps[i.1] + 1)]
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi₁ hi₂
  simp

/-- **Quantitative Two-Monoid Witness Theorem**: under the two-monoid hypotheses, the explicit
prefix/suffix pair `(twoMonoidLeft u s ps, twoMonoidRight u s qs)` satisfies
`HasMinMult _ _ 2`. -/
theorem hasMinMult_twoMonoid {u s : G}
    (hu : u ≠ 1) (hs : s ≠ 1)
    (ps qs : List ℕ) (hps_ne : ps ≠ []) (hqs_ne : qs ≠ [])
    (hps : ∀ p ∈ ps, 1 ≤ p) (hqs : ∀ q ∈ qs, 1 ≤ q)
    (hpos : (ps.map fun p ↦ u ^ p * s).prod = 1)
    (hneg : (qs.map fun q ↦ u⁻¹ ^ q * s).prod = 1) :
    Collision.HasMinMult (twoMonoidLeft u s ps) (twoMonoidRight u s qs) 2 := by
  classical
  have hm : 0 < ps.length := List.length_pos_of_ne_nil hps_ne
  have hk : 0 < qs.length := List.length_pos_of_ne_nil hqs_ne
  let Lpos : List G := ps.map fun p ↦ u ^ p * s
  let Lneg : List G := qs.map fun q ↦ u⁻¹ ^ q * s
  have hLpos_len : Lpos.length = ps.length := List.length_map _
  have hLneg_len : Lneg.length = qs.length := List.length_map _
  let x : Fin ps.length → G := fun i ↦ (Lpos.take i.1).prod
  let y : Fin qs.length → G := fun j ↦ (Lneg.drop j.1).prod
  have hx_step : ∀ i : Fin ps.length, x i * (u ^ ps[i.1] * s) = x (finNext hm i) := by
    intro i
    have hi : i.1 < Lpos.length := by simp [hLpos_len]
    have hget : Lpos[i.1]'hi = u ^ ps[i.1] * s := by simp [Lpos]
    have h1 : x i * (u ^ ps[i.1] * s) = (Lpos.take (i.1 + 1)).prod := by
      rw [← hget]
      exact prod_take_succ_mul Lpos hi
    rw [h1]
    dsimp [x, finNext]
    split_ifs with h
    · rfl
    · have heq : i.1 + 1 = Lpos.length := by omega
      rw [heq, List.take_length, hpos, List.take_zero, List.prod_nil]
  have hx_prev : ∀ i : Fin ps.length,
      x (finPrev hm i) * (u ^ ps[(finPrev hm i).1] * s) = x i := by
    intro i
    rw [hx_step (finPrev hm i), finNext_finPrev]
  have hy_step : ∀ j : Fin qs.length, u ^ qs[j.1] * y j = s * y (finNext hk j) := by
    intro j
    have hj : j.1 < Lneg.length := by simp [hLneg_len]
    have hget : Lneg[j.1]'hj = u⁻¹ ^ qs[j.1] * s := by simp [Lneg]
    have h1 : (u⁻¹ ^ qs[j.1] * s) * (Lneg.drop (j.1 + 1)).prod = y j := by
      rw [← hget]
      exact prod_drop_eq_mul Lneg hj
    have hdrop : (Lneg.drop (j.1 + 1)).prod = y (finNext hk j) := by
      dsimp [y, finNext]
      split_ifs with h
      · rfl
      · have heq : j.1 + 1 = Lneg.length := by omega
        rw [heq, List.drop_length, List.prod_nil, List.drop_zero, hneg]
    rw [← h1, hdrop, ← mul_assoc, ← mul_assoc, inv_pow, mul_inv_cancel, one_mul]
  have hy_prev : ∀ j : Fin qs.length,
      u ^ qs[(finPrev hk j).1] * y (finPrev hk j) = s * y j := by
    intro j
    rw [hy_step (finPrev hk j), finNext_finPrev]
  have hmemA : ∀ (i : Fin ps.length) {r : ℕ} (hr : r ≤ ps[i.1]),
      x i * u ^ r ∈ twoMonoidLeft u s ps := fun i r hr ↦
    mem_image.mpr ⟨⟨i, ⟨r, Nat.lt_succ_of_le hr⟩⟩, mem_univ _, rfl⟩
  have hmemB : ∀ (j : Fin qs.length) {t : ℕ} (ht : t ≤ qs[j.1]),
      u ^ t * y j ∈ twoMonoidRight u s qs := fun j t ht ↦
    mem_image.mpr ⟨⟨j, ⟨t, Nat.lt_succ_of_le ht⟩⟩, mem_univ _, rfl⟩
  refine ⟨⟨x ⟨0, hm⟩ * u ^ 0, hmemA ⟨0, hm⟩ (Nat.zero_le _)⟩,
    ⟨u ^ 0 * y ⟨0, hk⟩, hmemB ⟨0, hk⟩ (Nat.zero_le _)⟩, fun g hg ↦ ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hg
  obtain ⟨⟨i, ⟨r, hr⟩⟩, -, rfl⟩ := mem_image.mp ha
  obtain ⟨⟨j, ⟨t, ht⟩⟩, -, rfl⟩ := mem_image.mp hb
  have hr_le : r ≤ ps[i.1] := Nat.lt_succ_iff.mp hr
  have ht_le : t ≤ qs[j.1] := Nat.lt_succ_iff.mp ht
  have hpi : 1 ≤ ps[i.1] := hps ps[i.1] (List.getElem_mem i.2)
  have hqj : 1 ≤ qs[j.1] := hqs qs[j.1] (List.getElem_mem j.2)
  change 2 ≤ repCount (twoMonoidLeft u s ps) (twoMonoidRight u s qs)
    ((x i * u ^ r) * (u ^ t * y j))
  -- Constructing a second representation `(a', b')` with `a' ≠ x i * u ^ r` gives `repCount ≥ 2`.
  have mk_two (a' b' : G) (ha' : a' ∈ twoMonoidLeft u s ps) (hb' : b' ∈ twoMonoidRight u s qs)
      (hprod : a' * b' = (x i * u ^ r) * (u ^ t * y j)) (hne : a' ≠ x i * u ^ r) :
      2 ≤ repCount (twoMonoidLeft u s ps) (twoMonoidRight u s qs)
        ((x i * u ^ r) * (u ^ t * y j)) := by
    rw [repCount_eq_card_filter]
    refine one_lt_card.mpr ⟨(a', b'), ?_, (x i * u ^ r, u ^ t * y j), ?_, ?_⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨ha', hb'⟩, hprod⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨hmemA i hr_le, hmemB j ht_le⟩, rfl⟩
    · intro heq
      exact hne (congrArg Prod.fst heq)
  by_cases hr0 : r = 0
  · subst hr0
    by_cases ht0 : t = 0
    · subst ht0
      -- Case `(0, 0)`: wrap backward along both cycles using `s`.
      let i' := finPrev hm i
      let j' := finPrev hk j
      refine mk_two (x i' * u ^ ps[i'.1]) (u ^ qs[j'.1] * y j')
        (hmemA i' le_rfl) (hmemB j' le_rfl) ?_ ?_
      · rw [pow_zero, mul_one, one_mul, hy_prev j, ← mul_assoc, mul_assoc (x i'), hx_prev i]
      · intro heq
        have h1 : x i' * u ^ ps[i'.1] * s = x i' * u ^ ps[i'.1] := by
          rw [mul_assoc, hx_prev i]
          simpa using heq.symm
        exact hs (mul_left_cancel (h1.trans (mul_one _).symm))
    · -- Case `(r = 0, t > 0)`: shift one power of `u` from right to left.
      have ht_pos : 0 < t := Nat.pos_of_ne_zero ht0
      refine mk_two (x i * u ^ 1) (u ^ (t - 1) * y j)
        (hmemA i hpi) (hmemB j (by omega)) ?_ ?_
      · rw [pow_zero, mul_one, mul_assoc, ← mul_assoc (u ^ 1), ← pow_add,
          show 1 + (t - 1) = t by omega]
      · intro heq
        have : u ^ 1 = u ^ 0 := mul_left_cancel heq
        exact hu (by simpa using this)
  · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
    by_cases htq : t < qs[j.1]
    · -- Case `(r > 0, t < q_j)`: shift one power of `u` from left to right.
      refine mk_two (x i * u ^ (r - 1)) (u ^ (t + 1) * y j)
        (hmemA i (by omega)) (hmemB j (by omega)) ?_ ?_
      · rw [mul_assoc, mul_assoc, ← mul_assoc (u ^ (r - 1)), ← mul_assoc (u ^ r),
          ← pow_add, ← pow_add, show r - 1 + (t + 1) = r + t by omega]
      · intro heq
        have h1 : u ^ (r - 1) = u ^ r := mul_left_cancel heq
        have h2 : u ^ (r - 1) * 1 = u ^ (r - 1) * u := by
          rw [mul_one, ← pow_succ, show r - 1 + 1 = r by omega]
          exact h1
        exact hu (mul_left_cancel h2).symm
    · have ht_eq : t = qs[j.1] := by omega
      by_cases hrp : r < ps[i.1]
      · -- Case `(0 < r < p_i, t = q_j)`: shift one power of `u` from right to left.
        refine mk_two (x i * u ^ (r + 1)) (u ^ (t - 1) * y j)
          (hmemA i (by omega)) (hmemB j (by omega)) ?_ ?_
        · rw [mul_assoc, mul_assoc, ← mul_assoc (u ^ (r + 1)), ← mul_assoc (u ^ r),
            ← pow_add, ← pow_add, show r + 1 + (t - 1) = r + t by omega]
        · intro heq
          have h1 : u ^ (r + 1) = u ^ r := mul_left_cancel heq
          have h2 : u ^ r * u = u ^ r * 1 := by simpa [pow_succ] using h1
          exact hu (mul_left_cancel h2)
      · -- Case `(r = p_i, t = q_j)`: wrap forward along both cycles using `s`.
        have hr_eq : r = ps[i.1] := by omega
        refine mk_two (x (finNext hm i) * u ^ 0) (u ^ 0 * y (finNext hk j))
          (hmemA (finNext hm i) (Nat.zero_le _)) (hmemB (finNext hk j) (Nat.zero_le _)) ?_ ?_
        · rw [hr_eq, ht_eq, pow_zero, mul_one, one_mul, hy_step j, ← mul_assoc, mul_assoc (x i),
            hx_step i]
        · intro heq
          rw [hr_eq] at heq
          have h1 : x i * u ^ ps[i.1] * s = x i * u ^ ps[i.1] := by
            rw [mul_assoc, hx_step i]
            simpa using heq
          exact hs (mul_left_cancel (h1.trans (mul_one _).symm))

/-- **Quantitative Two-Monoid Upper Bound on `m2`**: any group admitting a two-monoid relation
pair `(ps, qs)` satisfies `m2 G 2 ≤ ∑ (pᵢ + 1) + ∑ (qⱼ + 1)`. -/
theorem m2_two_le_of_twoMonoid {u s : G}
    (hu : u ≠ 1) (hs : s ≠ 1)
    (ps qs : List ℕ) (hps_ne : ps ≠ []) (hqs_ne : qs ≠ [])
    (hps : ∀ p ∈ ps, 1 ≤ p) (hqs : ∀ q ∈ qs, 1 ≤ q)
    (hpos : (ps.map fun p ↦ u ^ p * s).prod = 1)
    (hneg : (qs.map fun q ↦ u⁻¹ ^ q * s).prod = 1) :
    Collision.m2 G 2 ≤ (((ps.map (· + 1)).sum + (qs.map (· + 1)).sum : ℕ) : ℕ∞) := by
  classical
  have hmult := hasMinMult_twoMonoid hu hs ps qs hps_ne hqs_ne hps hqs hpos hneg
  have hle := m2_le_of_hasMinMult hmult
  have hA : (twoMonoidLeft u s ps).card ≤ (ps.map (· + 1)).sum := by
    rw [twoMonoidLeft, ← card_twoMonoidIdx ps, ← card_univ]
    exact card_image_le
  have hB : (twoMonoidRight u s qs).card ≤ (qs.map (· + 1)).sum := by
    rw [twoMonoidRight, ← card_twoMonoidIdx qs, ← card_univ]
    exact card_image_le
  exact hle.trans (by exact_mod_cast Nat.add_le_add hA hB)

/-- Every index in `Fin m` is reached from any starting index by iterating `finPrev`. -/
private lemma finPrev_iterate_surj {m : ℕ} (hm : 0 < m) (i₀ i : Fin m) :
    ∃ n : ℕ, (finPrev hm)^[n] i₀ = i := by
  have hstep : ∀ d : ℕ, d < m →
      ((finPrev hm)^[d] i₀).1 = if d ≤ i₀.1 then i₀.1 - d else i₀.1 + m - d := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hlt
      rw [Function.iterate_succ_apply', finPrev]
      have hd := ih (by omega)
      set x := (finPrev hm)^[d] i₀
      by_cases hx0 : x.1 = 0
      · simp only [hx0, ↓reduceDIte]
        have hle : d ≤ i₀.1 := by
          by_contra hnot
          simp [hnot] at hd
          omega
        simp [hle] at hd
        have hnot' : ¬ d + 1 ≤ i₀.1 := by omega
        simp [hnot']
        omega
      · simp only [hx0, ↓reduceDIte]
        by_cases hle : d ≤ i₀.1
        · simp [hle] at hd
          have hle' : d + 1 ≤ i₀.1 := by omega
          simp [hle']
          omega
        · simp [hle] at hd
          have hnot' : ¬ d + 1 ≤ i₀.1 := by omega
          simp [hnot']
          omega
  let d : ℕ := if i.1 ≤ i₀.1 then i₀.1 - i.1 else i₀.1 + m - i.1
  have hd_lt : d < m := by
    dsimp [d]
    split_ifs <;> omega
  refine ⟨d, ?_⟩
  ext
  rw [hstep d hd_lt]
  dsimp [d]
  split_ifs <;> omega

/-- **Exact Inclusion-Minimality of Generic Two-Monoid Supports**: if `1 ∈ ps`, `1 ∈ qs`, and
`(u, s, ps, qs)` has only canonical collisions on the prefix/suffix grid, then no proper nonempty
sub-pair `(A', B')` of `(twoMonoidLeft u s ps, twoMonoidRight u s qs)` satisfies
`HasMinMult A' B' 2`, so `|A'| + |B'| = ∑ (pᵢ + 1) + ∑ (qⱼ + 1)`. -/
theorem twoMonoid_inclusion_minimal {u s : G}
    (ps qs : List ℕ) (hps_ne : ps ≠ []) (hqs_ne : qs ≠ [])
    (hps : ∀ p ∈ ps, 1 ≤ p) (hqs : ∀ q ∈ qs, 1 ≤ q)
    (h1p : 1 ∈ ps) (h1q : 1 ∈ qs)
    (hcan : HasOnlyCanonicalCollisions u s ps qs
      (List.length_pos_of_ne_nil hps_ne) (List.length_pos_of_ne_nil hqs_ne))
    {A' B' : Finset G}
    (hA' : A' ⊆ twoMonoidLeft u s ps) (hB' : B' ⊆ twoMonoidRight u s qs)
    (hmin : Collision.HasMinMult A' B' 2) :
    A' = twoMonoidLeft u s ps ∧ B' = twoMonoidRight u s qs ∧
      A'.card + B'.card = (ps.map (· + 1)).sum + (qs.map (· + 1)).sum := by
  classical
  have hm : 0 < ps.length := List.length_pos_of_ne_nil hps_ne
  have hk : 0 < qs.length := List.length_pos_of_ne_nil hqs_ne
  obtain ⟨hinjL, hinjR, hcoll⟩ := hcan
  let L := twoMonoidLeftElem u s ps
  let R := twoMonoidRightElem u s qs
  let IA : Finset (TwoMonoidIdx ps) := univ.filter fun α ↦ L α ∈ A'
  let IB : Finset (TwoMonoidIdx qs) := univ.filter fun β ↦ R β ∈ B'
  have hIA_iff : ∀ α, α ∈ IA ↔ L α ∈ A' := fun α ↦ by simp [IA]
  have hIB_iff : ∀ β, β ∈ IB ↔ R β ∈ B' := fun β ↦ by simp [IB]
  have hpi : ∀ i : Fin ps.length, 1 ≤ ps[i.1] := fun i ↦ hps ps[i.1] (List.getElem_mem i.2)
  have hqj : ∀ j : Fin qs.length, 1 ≤ qs[j.1] := fun j ↦ hqs qs[j.1] (List.getElem_mem j.2)
  -- Every occupied pair `(α, β) ∈ IA × IB` admits a distinct canonical collision in `IA × IB`.
  have hpair : ∀ α ∈ IA, ∀ β ∈ IB,
      ∃ α' ∈ IA, ∃ β' ∈ IB, (α', β') ≠ (α, β) ∧
        IsCanonicalTwoMonoidCollision hm hk α α' β β' := by
    intro α hα β hβ
    have ha : L α ∈ A' := (hIA_iff α).mp hα
    have hb : R β ∈ B' := (hIB_iff β).mp hβ
    have h2 : 2 ≤ repCount A' B' (L α * R β) := hmin.2.2 (L α * R β) (mul_mem_mul ha hb)
    rw [repCount_eq_card_filter] at h2
    obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two h2)
    have hneq_one : ∃ a' ∈ A', ∃ b' ∈ B', a' * b' = L α * R β ∧ (a', b') ≠ (L α, R β) := by
      by_cases hpeq : p = (L α, R β)
      · rw [mem_filter, mem_product] at hq
        exact ⟨q.1, hq.1.1, q.2, hq.1.2, hq.2, fun heq ↦ hpq (hpeq.trans heq.symm)⟩
      · rw [mem_filter, mem_product] at hp
        exact ⟨p.1, hp.1.1, p.2, hp.1.2, hp.2, hpeq⟩
    obtain ⟨a', ha', b', hb', hprod, hne⟩ := hneq_one
    obtain ⟨α', -, rfl⟩ := mem_image.mp (hA' ha')
    obtain ⟨β', -, rfl⟩ := mem_image.mp (hB' hb')
    have hne_idx : (α', β') ≠ (α, β) := fun heq ↦ by
      rw [Prod.mk.injEq] at heq
      exact hne (by rw [heq.1, heq.2])
    exact ⟨α', (hIA_iff α').mpr ha', β', (hIB_iff β').mpr hb', hne_idx,
      hcoll α α' β β' hprod.symm⟩
  -- Occupied exponent sets inside each left block `i` and right block `j`.
  let blkA (i : Fin ps.length) : Finset (Fin (ps[i.1] + 1)) :=
    univ.filter fun r ↦ (⟨i, r⟩ : TwoMonoidIdx ps) ∈ IA
  let blkB (j : Fin qs.length) : Finset (Fin (qs[j.1] + 1)) :=
    univ.filter fun t ↦ (⟨j, t⟩ : TwoMonoidIdx qs) ∈ IB
  -- Key lemma: if both `blkA i` and `blkB j` are nonempty, their minimum exponents cannot be
  -- `(0, t₀)` with `t₀ > 0` or `(r₀, 0)` with `r₀ > 0`, and in fact must be `(0, 0)`.
  have hmin_cases : ∀ (i : Fin ps.length) (j : Fin qs.length)
      (hAi : (blkA i).Nonempty) (hBj : (blkB j).Nonempty),
      let r₀ := (blkA i).min' hAi
      let t₀ := (blkB j).min' hBj
      (r₀.1 = 0 ∧ t₀.1 = 0) ∨
      (r₀.1 = ps[i.1] ∧ t₀.1 = qs[j.1] ∧
        (⟨finNext hm i, ⟨0, Nat.succ_pos _⟩⟩ : TwoMonoidIdx ps) ∈ IA ∧
        (⟨finNext hk j, ⟨0, Nat.succ_pos _⟩⟩ : TwoMonoidIdx qs) ∈ IB) := by
    intro i j hAi hBj r₀ t₀
    have hr₀ : (⟨i, r₀⟩ : TwoMonoidIdx ps) ∈ IA := (mem_filter.mp (min'_mem _ hAi)).2
    have ht₀ : (⟨j, t₀⟩ : TwoMonoidIdx qs) ∈ IB := (mem_filter.mp (min'_mem _ hBj)).2
    obtain ⟨α', hα', β', hβ', hne, hcan'⟩ := hpair ⟨i, r₀⟩ hr₀ ⟨j, t₀⟩ ht₀
    rcases hcan' with ⟨hi', hj', hsum⟩ | ⟨hr0, ht0, _, _, _, _⟩ |
        ⟨hr'0, ht'0, hi_prev, hj_prev, hr_top, ht_top⟩
    · -- Same-block collision contradicts minimality of `(r₀, t₀)`.
      exfalso
      rcases α' with ⟨i', r'⟩
      rcases β' with ⟨j', t'⟩
      dsimp only at hi' hj' hsum
      subst hi' hj'
      have hr_le : r₀.1 ≤ r'.1 := min'_le (blkA i) r' (mem_filter.mpr ⟨mem_univ _, hα'⟩)
      have ht_le : t₀.1 ≤ t'.1 := min'_le (blkB j) t' (mem_filter.mpr ⟨mem_univ _, hβ'⟩)
      have hreq : r' = r₀ := Fin.ext (by omega)
      have hteq : t' = t₀ := Fin.ext (by omega)
      exact hne (by rw [hreq, hteq])
    · exact Or.inl ⟨hr0, ht0⟩
    · dsimp only at hi_prev hj_prev
      have hi'_eq : α'.1 = finNext hm i := by
        rw [hi_prev, finNext_finPrev]
      have hj'_eq : β'.1 = finNext hk j := by
        rw [hj_prev, finNext_finPrev]
      have hα'_eq : α' = ⟨finNext hm i, ⟨0, Nat.succ_pos _⟩⟩ := by
        rcases α' with ⟨i', r'⟩
        dsimp only at hi'_eq hr'0
        subst hi'_eq
        congr 1
        exact Fin.ext hr'0
      have hβ'_eq : β' = ⟨finNext hk j, ⟨0, Nat.succ_pos _⟩⟩ := by
        rcases β' with ⟨j', t'⟩
        dsimp only at hj'_eq ht'0
        subst hj'_eq
        congr 1
        exact Fin.ext ht'0
      exact Or.inr ⟨hr_top, ht_top, hα'_eq ▸ hα', hβ'_eq ▸ hβ'⟩
  -- Eliminate the `(p_i, q_j)` branch: both minimums must be `0`.
  have hzero_both : ∀ (i : Fin ps.length) (j : Fin qs.length),
      (blkA i).Nonempty → (blkB j).Nonempty →
      (⟨i, ⟨0, Nat.succ_pos _⟩⟩ : TwoMonoidIdx ps) ∈ IA ∧
      (⟨j, ⟨0, Nat.succ_pos _⟩⟩ : TwoMonoidIdx qs) ∈ IB := by
    intro i j hAi hBj
    rcases hmin_cases i j hAi hBj with ⟨hr0, ht0⟩ | ⟨_, ht_top, hnextA, _⟩
    · have hr_eq : (blkA i).min' hAi = ⟨0, Nat.succ_pos _⟩ := Fin.ext hr0
      have ht_eq : (blkB j).min' hBj = ⟨0, Nat.succ_pos _⟩ := Fin.ext ht0
      exact ⟨hr_eq ▸ (mem_filter.mp (min'_mem _ hAi)).2,
        ht_eq ▸ (mem_filter.mp (min'_mem _ hBj)).2⟩
    · -- Look at block `(finNext hm i, j)`: its min exponents are `(0, qs[j.1])`, impossible.
      exfalso
      have hAnext : (blkA (finNext hm i)).Nonempty :=
        ⟨⟨0, Nat.succ_pos _⟩, mem_filter.mpr ⟨mem_univ _, hnextA⟩⟩
      have hmin_next_zero : ((blkA (finNext hm i)).min' hAnext).1 = 0 := by
        have hle : ((blkA (finNext hm i)).min' hAnext).1 ≤ 0 :=
          min'_le (blkA (finNext hm i)) ⟨0, Nat.succ_pos _⟩ (mem_filter.mpr ⟨mem_univ _, hnextA⟩)
        omega
      have hqj1 : 1 ≤ qs[j.1] := hqj j
      have hpi1 : 1 ≤ ps[(finNext hm i).1] := hpi (finNext hm i)
      rcases hmin_cases (finNext hm i) j hAnext hBj with ⟨_, ht0⟩ | ⟨hr_top, _, _, _⟩
      · omega
      · omega
  -- From `(i, 0) ∈ IA` and `(j, 0) ∈ IB`, the canonical wrap-around forces `(prev i, p_{prev i})`
  -- and `(prev j, q_{prev j})`.
  have hprev_step : ∀ (i : Fin ps.length) (j : Fin qs.length),
      (⟨i, ⟨0, Nat.succ_pos _⟩⟩ : TwoMonoidIdx ps) ∈ IA →
      (⟨j, ⟨0, Nat.succ_pos _⟩⟩ : TwoMonoidIdx qs) ∈ IB →
      (⟨finPrev hm i, ⟨ps[(finPrev hm i).1], Nat.lt_succ_self _⟩⟩ : TwoMonoidIdx ps) ∈ IA ∧
      (⟨finPrev hk j, ⟨qs[(finPrev hk j).1], Nat.lt_succ_self _⟩⟩ : TwoMonoidIdx qs) ∈ IB := by
    intro i j h0i h0j
    obtain ⟨α', hα', β', hβ', hne, hcan'⟩ := hpair _ h0i _ h0j
    rcases hcan' with ⟨hi', hj', hsum⟩ | ⟨_, _, hi_prev, hj_prev, hr_top, ht_top⟩ |
        ⟨_, _, _, _, hr_top, _⟩
    · exfalso
      rcases α' with ⟨i', r'⟩
      rcases β' with ⟨j', t'⟩
      dsimp only at hi' hj' hsum
      subst hi' hj'
      change 0 + 0 = r'.1 + t'.1 at hsum
      have hr0 : r' = ⟨0, Nat.succ_pos _⟩ := Fin.ext (by dsimp only; omega)
      have ht0 : t' = ⟨0, Nat.succ_pos _⟩ := Fin.ext (by dsimp only; omega)
      exact hne (by rw [hr0, ht0])
    · have hα'_eq : α' = ⟨finPrev hm i, ⟨ps[(finPrev hm i).1], Nat.lt_succ_self _⟩⟩ := by
        rcases α' with ⟨i', r'⟩
        dsimp only at hi_prev hr_top
        subst hi_prev
        congr 1
        exact Fin.ext hr_top
      have hβ'_eq : β' = ⟨finPrev hk j, ⟨qs[(finPrev hk j).1], Nat.lt_succ_self _⟩⟩ := by
        rcases β' with ⟨j', t'⟩
        dsimp only at hj_prev ht_top
        subst hj_prev
        congr 1
        exact Fin.ext ht_top
      exact ⟨hα'_eq ▸ hα', hβ'_eq ▸ hβ'⟩
    · exfalso
      have hpi1 : 1 ≤ ps[i.1] := hpi i
      dsimp only at hr_top
      omega
  -- Pick one starting occupied pair `(i₀, j₀)`.
  obtain ⟨a₀, ha₀⟩ := hmin.1
  obtain ⟨b₀, hb₀⟩ := hmin.2.1
  obtain ⟨⟨i₀, r₀⟩, -, ha₀_eq⟩ := mem_image.mp (hA' ha₀)
  obtain ⟨⟨j₀, t₀⟩, -, hb₀_eq⟩ := mem_image.mp (hB' hb₀)
  change L ⟨i₀, r₀⟩ = a₀ at ha₀_eq
  change R ⟨j₀, t₀⟩ = b₀ at hb₀_eq
  have hAi₀ : (blkA i₀).Nonempty :=
    ⟨r₀, mem_filter.mpr ⟨mem_univ _, (hIA_iff _).mpr (ha₀_eq ▸ ha₀)⟩⟩
  have hBj₀ : (blkB j₀).Nonempty :=
    ⟨t₀, mem_filter.mpr ⟨mem_univ _, (hIB_iff _).mpr (hb₀_eq ▸ hb₀)⟩⟩
  obtain ⟨h0i₀, h0j₀⟩ := hzero_both i₀ j₀ hAi₀ hBj₀
  -- Cycle `i` with `j₀` fixed to cover all `0` and top endpoints in every left block.
  have hallA_zero : ∀ i : Fin ps.length, (⟨i, ⟨0, Nat.succ_pos _⟩⟩ : TwoMonoidIdx ps) ∈ IA := by
    have hiter : ∀ n : ℕ, (⟨(finPrev hm)^[n] i₀, ⟨0, Nat.succ_pos _⟩⟩ : TwoMonoidIdx ps) ∈ IA := by
      intro n
      induction n with
      | zero => exact h0i₀
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        have htop := (hprev_step _ j₀ ih h0j₀).1
        have hAne : (blkA (finPrev hm ((finPrev hm)^[n] i₀))).Nonempty :=
          ⟨_, mem_filter.mpr ⟨mem_univ _, htop⟩⟩
        exact (hzero_both _ j₀ hAne hBj₀).1
    intro i
    obtain ⟨n, hn⟩ := finPrev_iterate_surj hm i₀ i
    exact hn ▸ hiter n
  -- Cycle `j` with `i₀` fixed to cover all `0` endpoints in every right block.
  have hallB_zero : ∀ j : Fin qs.length, (⟨j, ⟨0, Nat.succ_pos _⟩⟩ : TwoMonoidIdx qs) ∈ IB := by
    have hiter : ∀ n : ℕ, (⟨(finPrev hk)^[n] j₀, ⟨0, Nat.succ_pos _⟩⟩ : TwoMonoidIdx qs) ∈ IB := by
      intro n
      induction n with
      | zero => exact h0j₀
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        have htop := (hprev_step i₀ _ h0i₀ ih).2
        have hBne : (blkB (finPrev hk ((finPrev hk)^[n] j₀))).Nonempty :=
          ⟨_, mem_filter.mpr ⟨mem_univ _, htop⟩⟩
        exact (hzero_both i₀ _ hAi₀ hBne).2
    intro j
    obtain ⟨n, hn⟩ := finPrev_iterate_surj hk j₀ j
    exact hn ▸ hiter n
  -- Every block also contains its top endpoint.
  have hsigma_top : ∀ {l : List ℕ} {a b : Fin l.length}, a = b →
      (⟨a, ⟨l[a.1], Nat.lt_succ_self _⟩⟩ : TwoMonoidIdx l) =
        ⟨b, ⟨l[b.1], Nat.lt_succ_self _⟩⟩ := by
    intro l a b hab
    subst hab
    rfl
  have hallA_top : ∀ i : Fin ps.length,
      (⟨i, ⟨ps[i.1], Nat.lt_succ_self _⟩⟩ : TwoMonoidIdx ps) ∈ IA := by
    intro i
    have h := (hprev_step (finNext hm i) j₀ (hallA_zero (finNext hm i)) h0j₀).1
    exact hsigma_top (finPrev_finNext hm i) ▸ h
  have hallB_top : ∀ j : Fin qs.length,
      (⟨j, ⟨qs[j.1], Nat.lt_succ_self _⟩⟩ : TwoMonoidIdx qs) ∈ IB := by
    intro j
    have h := (hprev_step i₀ (finNext hk j) h0i₀ (hallB_zero (finNext hk j))).2
    exact hsigma_top (finPrev_finNext hk j) ▸ h
  -- Use a block `j₁` with `qs[j₁] = 1` to climb `r = 0, 1, ..., ps[i]` in every left block `i`.
  obtain ⟨j₁_nat, hj₁_lt, hj₁_eq⟩ := List.getElem_of_mem h1q
  let j₁ : Fin qs.length := ⟨j₁_nat, hj₁_lt⟩
  have hqj₁ : qs[j₁.1] = 1 := hj₁_eq
  have hj₁_one : (⟨j₁, ⟨1, by omega⟩⟩ : TwoMonoidIdx qs) ∈ IB := by
    have htop := hallB_top j₁
    convert htop using 2
    exact Fin.ext hqj₁.symm
  have hallA : ∀ α : TwoMonoidIdx ps, α ∈ IA := by
    rintro ⟨i, ⟨r, hr⟩⟩
    induction r with
    | zero => exact hallA_zero i
    | succ r ih =>
      have hr_lt : r < ps[i.1] := by omega
      have hprev_in : (⟨i, ⟨r, by omega⟩⟩ : TwoMonoidIdx ps) ∈ IA := ih (by omega)
      obtain ⟨α', hα', β', hβ', hne, hcan'⟩ := hpair _ hprev_in _ hj₁_one
      rcases hcan' with ⟨hi', hj', hsum⟩ | ⟨_, ht0, _, _, _, _⟩ | ⟨_, _, _, _, hr_top, _⟩
      · rcases α' with ⟨i', r'⟩
        rcases β' with ⟨j', t'⟩
        dsimp only at hi' hj' hsum
        subst hi' hj'
        have ht'_le : t'.1 ≤ 1 := by have := t'.2; omega
        have ht'0 : t'.1 = 0 := by
          by_contra htne
          have ht'1 : t'.1 = 1 := by omega
          have hr'eq : r'.1 = r := by omega
          exact hne (Prod.ext (Sigma.ext rfl (heq_of_eq (Fin.ext hr'eq)))
            (Sigma.ext rfl (heq_of_eq (Fin.ext ht'1))))
        have hr'eq : r' = ⟨r + 1, hr⟩ := Fin.ext (by dsimp only; omega)
        exact hr'eq ▸ hα'
      · dsimp only at ht0
        omega
      · dsimp only at hr_top
        omega
  -- Symmetrically, use a block `i₁` with `ps[i₁] = 1` to climb `t = 0, 1, ..., qs[j]` in every `j`.
  obtain ⟨i₁_nat, hi₁_lt, hi₁_eq⟩ := List.getElem_of_mem h1p
  let i₁ : Fin ps.length := ⟨i₁_nat, hi₁_lt⟩
  have hpi₁ : ps[i₁.1] = 1 := hi₁_eq
  have hi₁_one : (⟨i₁, ⟨1, by omega⟩⟩ : TwoMonoidIdx ps) ∈ IA := by
    have htop := hallA_top i₁
    convert htop using 2
    exact Fin.ext hpi₁.symm
  have hallB : ∀ β : TwoMonoidIdx qs, β ∈ IB := by
    rintro ⟨j, ⟨t, ht⟩⟩
    induction t with
    | zero => exact hallB_zero j
    | succ t ih =>
      have ht_lt : t < qs[j.1] := by omega
      have hprev_in : (⟨j, ⟨t, by omega⟩⟩ : TwoMonoidIdx qs) ∈ IB := ih (by omega)
      obtain ⟨α', hα', β', hβ', hne, hcan'⟩ := hpair _ hi₁_one _ hprev_in
      rcases hcan' with ⟨hi', hj', hsum⟩ | ⟨hr0, _, _, _, _, _⟩ | ⟨_, _, _, _, _, ht_top⟩
      · rcases α' with ⟨i', r'⟩
        rcases β' with ⟨j', t'⟩
        dsimp only at hi' hj' hsum
        subst hi' hj'
        have hr'_le : r'.1 ≤ 1 := by have := r'.2; omega
        have hr'0 : r'.1 = 0 := by
          by_contra hrne
          have hr'1 : r'.1 = 1 := by omega
          have ht'eq : t'.1 = t := by omega
          exact hne (Prod.ext (Sigma.ext rfl (heq_of_eq (Fin.ext hr'1)))
            (Sigma.ext rfl (heq_of_eq (Fin.ext ht'eq))))
        have ht'eq : t' = ⟨t + 1, ht⟩ := Fin.ext (by dsimp only; omega)
        exact ht'eq ▸ hβ'
      · dsimp only at hr0
        omega
      · dsimp only at ht_top
        omega
  have hA_eq : A' = twoMonoidLeft u s ps := by
    refine Subset.antisymm hA' ?_
    intro g hg
    obtain ⟨α, -, rfl⟩ := mem_image.mp hg
    exact (hIA_iff α).mp (hallA α)
  have hB_eq : B' = twoMonoidRight u s qs := by
    refine Subset.antisymm hB' ?_
    intro g hg
    obtain ⟨β, -, rfl⟩ := mem_image.mp hg
    exact (hIB_iff β).mp (hallB β)
  refine ⟨hA_eq, hB_eq, ?_⟩
  rw [hA_eq, hB_eq, twoMonoidLeft, twoMonoidRight,
    card_image_of_injective _ hinjL, card_image_of_injective _ hinjR,
    card_univ, card_univ, card_twoMonoidIdx, card_twoMonoidIdx]

end TwoMonoid

end Spectrum.Proof
end
