module

public import Order.Hyperbolic3.Criteria.Statement
import Mathlib.Data.Finset.Prod

/-!
# Two-Monoid and Orthogonal-Axes Non-UP Criteria

This module proves the four general non-`UniqueProds` criteria from Section 1 of `Order.Hyperbolic3.Criteria.Statement`:
`not_uniqueProds_of_twoMonoid`, `not_uniqueProds_of_shifted_twoMonoid`,
`not_uniqueProds_of_involution`, and `not_uniqueProds_of_orthogonalAxes`.
-/

@[expose] public section

namespace HyperbolicUP.Proof

open Finset Matrix

section TwoMonoid

variable {G : Type*} [Group G]

private lemma prod_take_succ_mul {α : Type*} [Monoid α] (l : List α) {i : ℕ} (hi : i < l.length) :
    (l.take i).prod * l[i] = (l.take (i + 1)).prod := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.prod_append,
    List.prod_singleton]

private lemma prod_drop_eq_mul {α : Type*} [Monoid α] (l : List α) {i : ℕ} (hi : i < l.length) :
    l[i] * (l.drop (i + 1)).prod = (l.drop i).prod := by
  rw [← List.cons_getElem_drop_succ (h := hi), List.prod_cons]

/-- **Two-Monoid Non-UP Theorem.** -/
theorem not_uniqueProds_of_twoMonoid {u s : G}
    (hu : u ≠ 1) (hs : s ≠ 1)
    (ps qs : List ℕ) (hps_ne : ps ≠ []) (hqs_ne : qs ≠ [])
    (hps : ∀ p ∈ ps, 1 ≤ p) (hqs : ∀ q ∈ qs, 1 ≤ q)
    (hpos : (ps.map fun p ↦ u ^ p * s).prod = 1)
    (hneg : (qs.map fun q ↦ u⁻¹ ^ q * s).prod = 1) :
    ¬ UniqueProds G := by
  classical
  have hm : 0 < ps.length := List.length_pos_of_ne_nil hps_ne
  have hk : 0 < qs.length := List.length_pos_of_ne_nil hqs_ne
  let m := ps.length
  let k := qs.length
  let Lpos : List G := ps.map fun p ↦ u ^ p * s
  let Lneg : List G := qs.map fun q ↦ u⁻¹ ^ q * s
  have hLpos_len : Lpos.length = m := List.length_map _
  have hLneg_len : Lneg.length = k := List.length_map _
  let x : Fin m → G := fun i ↦ (Lpos.take i.1).prod
  let y : Fin k → G := fun j ↦ (Lneg.drop j.1).prod
  let nextM : Fin m → Fin m := fun i ↦
    if h : i.1 + 1 < m then ⟨i.1 + 1, h⟩ else ⟨0, hm⟩
  let prevM : Fin m → Fin m := fun i ↦
    if h : i.1 = 0 then ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ else ⟨i.1 - 1, by omega⟩
  let nextK : Fin k → Fin k := fun j ↦
    if h : j.1 + 1 < k then ⟨j.1 + 1, h⟩ else ⟨0, hk⟩
  let prevK : Fin k → Fin k := fun j ↦
    if h : j.1 = 0 then ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ else ⟨j.1 - 1, by omega⟩
  have hx_step : ∀ i : Fin m, x i * (u ^ ps[i.1] * s) = x (nextM i) := by
    intro i
    have hi : i.1 < Lpos.length := by simp [hLpos_len]
    have hget : Lpos[i.1]'hi = u ^ ps[i.1] * s := by simp [Lpos]
    have h1 : x i * (u ^ ps[i.1] * s) = (Lpos.take (i.1 + 1)).prod := by
      rw [← hget]
      exact prod_take_succ_mul Lpos hi
    rw [h1]
    dsimp [x, nextM]
    split_ifs with h
    · rfl
    · have heq : i.1 + 1 = Lpos.length := by omega
      rw [heq, List.take_length, hpos, List.take_zero, List.prod_nil]
  have hx_prev : ∀ i : Fin m, x (prevM i) * (u ^ ps[(prevM i).1] * s) = x i := by
    intro i
    rw [hx_step (prevM i)]
    congr 1
    ext
    by_cases h0 : i.1 = 0
    · simp only [nextM, prevM, h0, ↓reduceDIte]
      have hnot : ¬ (m - 1 + 1 < m) := by omega
      simp [hnot]
    · simp only [nextM, prevM, h0, ↓reduceDIte]
      have hlt : i.1 - 1 + 1 < m := by omega
      simp [hlt]
      omega
  have hy_step : ∀ j : Fin k, u ^ qs[j.1] * y j = s * y (nextK j) := by
    intro j
    have hj : j.1 < Lneg.length := by simp [hLneg_len]
    have hget : Lneg[j.1]'hj = u⁻¹ ^ qs[j.1] * s := by simp [Lneg]
    have h1 : (u⁻¹ ^ qs[j.1] * s) * (Lneg.drop (j.1 + 1)).prod = y j := by
      rw [← hget]
      exact prod_drop_eq_mul Lneg hj
    have hdrop : (Lneg.drop (j.1 + 1)).prod = y (nextK j) := by
      dsimp [y, nextK]
      split_ifs with h
      · rfl
      · have heq : j.1 + 1 = Lneg.length := by omega
        rw [heq, List.drop_length, List.prod_nil, List.drop_zero, hneg]
    rw [← h1, hdrop, ← mul_assoc, ← mul_assoc, inv_pow, mul_inv_cancel, one_mul]
  have hy_prev : ∀ j : Fin k, u ^ qs[(prevK j).1] * y (prevK j) = s * y j := by
    intro j
    rw [hy_step (prevK j)]
    congr 2
    ext
    by_cases h0 : j.1 = 0
    · simp only [nextK, prevK, h0, ↓reduceDIte]
      have hnot : ¬ (k - 1 + 1 < k) := by omega
      simp [hnot]
    · simp only [nextK, prevK, h0, ↓reduceDIte]
      have hlt : j.1 - 1 + 1 < k := by omega
      simp [hlt]
      omega
  let A : Finset G :=
    Finset.univ.biUnion fun i : Fin m ↦
      (Finset.range (ps[i.1] + 1)).image fun r ↦ x i * u ^ r
  let B : Finset G :=
    Finset.univ.biUnion fun j : Fin k ↦
      (Finset.range (qs[j.1] + 1)).image fun t ↦ u ^ t * y j
  have hmemA : ∀ (i : Fin m) {r : ℕ}, r ≤ ps[i.1] → x i * u ^ r ∈ A := fun i r hr ↦
    mem_biUnion.mpr ⟨i, mem_univ i, mem_image.mpr ⟨r, mem_range.mpr (Nat.lt_succ_of_le hr), rfl⟩⟩
  have hmemB : ∀ (j : Fin k) {t : ℕ}, t ≤ qs[j.1] → u ^ t * y j ∈ B := fun j t ht ↦
    mem_biUnion.mpr ⟨j, mem_univ j, mem_image.mpr ⟨t, mem_range.mpr (Nat.lt_succ_of_le ht), rfl⟩⟩
  have hAne : A.Nonempty := ⟨x ⟨0, hm⟩ * u ^ 0, hmemA ⟨0, hm⟩ (Nat.zero_le _)⟩
  have hBne : B.Nonempty := ⟨u ^ 0 * y ⟨0, hk⟩, hmemB ⟨0, hk⟩ (Nat.zero_le _)⟩
  intro hUP
  obtain ⟨a, ha, b, hb, hunique⟩ := hUP.uniqueMul_of_nonempty hAne hBne
  obtain ⟨i, -, ha'⟩ := mem_biUnion.mp ha
  obtain ⟨r, hr, rfl⟩ := mem_image.mp ha'
  obtain ⟨j, -, hb'⟩ := mem_biUnion.mp hb
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hb'
  have hr_le : r ≤ ps[i.1] := Nat.lt_succ_iff.mp (mem_range.mp hr)
  have ht_le : t ≤ qs[j.1] := Nat.lt_succ_iff.mp (mem_range.mp ht)
  have hpi : 1 ≤ ps[i.1] := hps ps[i.1] (List.getElem_mem i.2)
  have hqj : 1 ≤ qs[j.1] := hqs qs[j.1] (List.getElem_mem j.2)
  -- Helper: a colliding pair `(a', b') ∈ A × B` with `a' ≠ a` contradicts `hunique`.
  have contra (a' b' : G) (ha' : a' ∈ A) (hb' : b' ∈ B)
      (hprod : a' * b' = (x i * u ^ r) * (u ^ t * y j)) (hne : a' ≠ x i * u ^ r) : False :=
    hne (hunique ha' hb' hprod).1
  by_cases hr0 : r = 0
  · subst hr0
    by_cases ht0 : t = 0
    · subst ht0
      -- Case (0, 0): wrap backward along both cycles using `s`.
      let i' := prevM i
      let j' := prevK j
      refine contra (x i' * u ^ ps[i'.1]) (u ^ qs[j'.1] * y j')
        (hmemA i' le_rfl) (hmemB j' le_rfl) ?_ ?_
      · rw [pow_zero, mul_one, one_mul, hy_prev j, ← mul_assoc, mul_assoc (x i'), hx_prev i]
      · intro heq
        have h1 : x i' * u ^ ps[i'.1] * s = x i' * u ^ ps[i'.1] := by
          rw [mul_assoc, hx_prev i]
          simpa using heq.symm
        exact hs (mul_left_cancel (h1.trans (mul_one _).symm))
    · -- Case (r = 0, t > 0): shift one power of `u` from `b` to `a`.
      have ht_pos : 0 < t := Nat.pos_of_ne_zero ht0
      refine contra (x i * u ^ 1) (u ^ (t - 1) * y j)
        (hmemA i hpi) (hmemB j (by omega)) ?_ ?_
      · rw [pow_zero, mul_one, mul_assoc, ← mul_assoc (u ^ 1), ← pow_add,
          show 1 + (t - 1) = t by omega]
      · intro heq
        have : u ^ 1 = u ^ 0 := mul_left_cancel heq
        exact hu (by simpa using this)
  · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
    by_cases htq : t < qs[j.1]
    · -- Case (r > 0, t < q_j): shift one power of `u` from `a` to `b`.
      refine contra (x i * u ^ (r - 1)) (u ^ (t + 1) * y j)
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
      · -- Case (0 < r < p_i, t = q_j ≥ 1): shift one power of `u` from `b` to `a`.
        refine contra (x i * u ^ (r + 1)) (u ^ (t - 1) * y j)
          (hmemA i (by omega)) (hmemB j (by omega)) ?_ ?_
        · rw [mul_assoc, mul_assoc, ← mul_assoc (u ^ (r + 1)), ← mul_assoc (u ^ r),
            ← pow_add, ← pow_add, show r + 1 + (t - 1) = r + t by omega]
        · intro heq
          have h1 : u ^ (r + 1) = u ^ r := mul_left_cancel heq
          have h2 : u ^ r * u = u ^ r * 1 := by simpa [pow_succ] using h1
          exact hu (mul_left_cancel h2)
      · -- Case (r = p_i, t = q_j): wrap forward along both cycles using `s`.
        have hr_eq : r = ps[i.1] := by omega
        refine contra (x (nextM i) * u ^ 0) (u ^ 0 * y (nextK j))
          (hmemA (nextM i) (Nat.zero_le _)) (hmemB (nextK j) (Nat.zero_le _)) ?_ ?_
        · rw [hr_eq, ht_eq, pow_zero, mul_one, one_mul, hy_step j, ← mul_assoc, mul_assoc (x i),
            hx_step i]
        · intro heq
          rw [hr_eq] at heq
          have h1 : x i * u ^ ps[i.1] * s = x i * u ^ ps[i.1] := by
            rw [mul_assoc, hx_step i]
            simpa using heq
          exact hs (mul_left_cancel (h1.trans (mul_one _).symm))

private lemma foldl_max_le (l : List ℤ) (a : ℤ) :
    a ≤ l.foldl max a ∧ ∀ r ∈ l, r ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact ⟨le_rfl, by simp⟩
  | cons b t ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (max a b)
    refine ⟨le_trans (le_max_left a b) h1, fun r hr ↦ ?_⟩
    rcases List.mem_cons.mp hr with rfl | hrt
    · exact le_trans (le_max_right a r) h1
    · exact h2 r hrt

private lemma foldl_max_mem (l : List ℤ) (a : ℤ) :
    l.foldl max a = a ∨ l.foldl max a ∈ l := by
  induction l generalizing a with
  | nil => exact Or.inl rfl
  | cons b t ih =>
    simp only [List.foldl_cons]
    rcases ih (max a b) with heq | hmem
    · rcases max_choice a b with hmax | hmax
      · exact Or.inl (heq.trans hmax)
      · exact Or.inr (by rw [heq, hmax]; exact List.mem_cons_self)
    · exact Or.inr (List.mem_cons_of_mem b hmem)

/-- **Shifted Two-Monoid Non-UP Theorem for torsion-free groups.** -/
theorem not_uniqueProds_of_shifted_twoMonoid [IsMulTorsionFree G]
    {u s : G} (hu : u ≠ 1)
    (ps rs : List ℤ) (hps_ne : ps ≠ []) (hrs_ne : rs ≠ [])
    (hgap : ∀ p ∈ ps, ∀ r ∈ rs, r + 2 ≤ p)
    (hpos : (ps.map fun p ↦ u ^ p * s).prod = 1)
    (hneg : (rs.map fun r ↦ u ^ r * s).prod = 1) :
    ¬ UniqueProds G := by
  let r0 : ℤ := rs.head hrs_ne
  let rmax : ℤ := rs.foldl max r0
  have hrmax_ge : ∀ r ∈ rs, r ≤ rmax := (foldl_max_le rs r0).2
  have hrmax_mem : rmax ∈ rs := by
    rcases foldl_max_mem rs r0 with heq | hmem
    · change List.foldl max r0 rs ∈ rs
      rw [heq]; exact List.head_mem hrs_ne
    · exact hmem
  let c : ℤ := rmax + 1
  let s' : G := u ^ c * s
  let ps' : List ℕ := ps.map fun p ↦ (p - c).toNat
  let qs' : List ℕ := rs.map fun r ↦ (c - r).toNat
  have hps'_ne : ps' ≠ [] := by simp [ps', hps_ne]
  have hqs'_ne : qs' ≠ [] := by simp [qs', hrs_ne]
  have hps'_ge : ∀ p' ∈ ps', 1 ≤ p' := by
    intro p' hp'
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
    have hle : rmax + 2 ≤ p := hgap p hp rmax hrmax_mem
    omega
  have hqs'_ge : ∀ q' ∈ qs', 1 ≤ q' := by
    intro q' hq'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq'
    have hle : r ≤ rmax := hrmax_ge r hr
    omega
  have hpos' : (ps'.map fun p' ↦ u ^ p' * s').prod = 1 := by
    rw [← hpos, List.map_map]
    congr 1
    apply List.map_congr_left
    intro p hp
    have hle : rmax + 2 ≤ p := hgap p hp rmax hrmax_mem
    have hnonneg : 0 ≤ p - c := by omega
    dsimp [Function.comp, s']
    rw [← mul_assoc, ← zpow_natCast, Int.toNat_of_nonneg hnonneg, ← zpow_add, sub_add_cancel]
  have hneg' : (qs'.map fun q' ↦ u⁻¹ ^ q' * s').prod = 1 := by
    rw [← hneg, List.map_map]
    congr 1
    apply List.map_congr_left
    intro r hr
    have hle : r ≤ rmax := hrmax_ge r hr
    have hnonneg : 0 ≤ c - r := by omega
    dsimp [Function.comp, s']
    rw [← mul_assoc, inv_pow, ← zpow_natCast, ← zpow_neg, Int.toNat_of_nonneg hnonneg,
      ← zpow_add, show -(c - r) + c = r by ring]
  have hs' : s' ≠ 1 := by
    intro hs1
    have hpow : u ^ ps'.sum = 1 := by
      have hlist : (ps'.map fun p' ↦ u ^ p').prod = 1 := by
        simpa [hs1] using hpos'
      rw [← hlist]
      clear hlist hpos' hpos hneg hneg'
      induction ps' with
      | nil => simp
      | cons a t ih => rw [List.sum_cons, pow_add, List.map_cons, List.prod_cons, ih]
    have hsum_pos : 0 < ps'.sum := by
      cases hps'_eq : ps' with
      | nil => exact (hps'_ne hps'_eq).elim
      | cons a t =>
        have ha : 1 ≤ a := hps'_ge a (by rw [hps'_eq]; exact List.mem_cons_self)
        rw [List.sum_cons]
        omega
    have hu1 : u = 1 :=
      IsMulTorsionFree.eq_of_pow_eq_pow_of_commute (Nat.ne_of_gt hsum_pos) (Commute.one_right u)
        (by rw [hpow, one_pow])
    exact hu hu1
  exact not_uniqueProds_of_twoMonoid hu hs' ps' qs' hps'_ne hqs'_ne hps'_ge hqs'_ge hpos' hneg'

/-- **Strong-Inversion / Automorphism Non-UP Criterion.** -/
theorem not_uniqueProds_of_involution
    (τ : G ≃* G) {u s : G} (hu : u ≠ 1) (hs : s ≠ 1)
    (hτu : τ u = u⁻¹) (hτs : τ s = s)
    (ps : List ℕ) (hps_ne : ps ≠ []) (hps : ∀ p ∈ ps, 1 ≤ p)
    (hpos : (ps.map fun p ↦ u ^ p * s).prod = 1) :
    ¬ UniqueProds G := by
  have hneg : (ps.map fun p ↦ u⁻¹ ^ p * s).prod = 1 := by
    have h1 := congrArg τ hpos
    rw [map_one, map_list_prod, List.map_map] at h1
    have h2 : (τ ∘ fun p ↦ u ^ p * s) = fun p ↦ u⁻¹ ^ p * s := by
      funext p
      simp [map_mul, map_pow, hτu, hτs]
    rwa [h2] at h1
  exact not_uniqueProds_of_twoMonoid hu hs ps ps hps_ne hps_ne hps hps hpos hneg

end TwoMonoid

section OrthogonalAxes

private lemma sl2_det_two_mul_sub_trace {K : Type*} [CommRing K]
    (S : Matrix (Fin 2) (Fin 2) K) (hS : S.det = 1) :
    ((2 : K) • S - Matrix.trace S • (1 : Matrix (Fin 2) (Fin 2) K)).det =
      4 - (Matrix.trace S) ^ 2 := by
  rw [Matrix.det_fin_two] at hS ⊢
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Matrix.trace_fin_two, Fin.isValue]
  norm_num
  linear_combination 4 * hS

private lemma sl2_inv_eq_trace_sub {K : Type*} [CommRing K]
    (U : Matrix.SpecialLinearGroup (Fin 2) K) :
    ((U⁻¹ : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
      Matrix.trace (U : Matrix (Fin 2) (Fin 2) K) • (1 : Matrix (Fin 2) (Fin 2) K) -
        (U : Matrix (Fin 2) (Fin 2) K) := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_inv]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_fin_two, Matrix.trace_fin_two]

private lemma sl2_ortho_conj_inv {K : Type*} [CommRing K]
    (U S : Matrix.SpecialLinearGroup (Fin 2) K)
    (hortho : 2 * Matrix.trace ((U * S : Matrix.SpecialLinearGroup (Fin 2) K) :
        Matrix (Fin 2) (Fin 2) K) =
      Matrix.trace (U : Matrix (Fin 2) (Fin 2) K) *
        Matrix.trace (S : Matrix (Fin 2) (Fin 2) K)) :
    let J : Matrix (Fin 2) (Fin 2) K :=
      (2 : K) • (S : Matrix (Fin 2) (Fin 2) K) -
        Matrix.trace (S : Matrix (Fin 2) (Fin 2) K) • (1 : Matrix (Fin 2) (Fin 2) K)
    J * (U : Matrix (Fin 2) (Fin 2) K) =
      ((U⁻¹ : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * J := by
  intro J
  rw [sl2_inv_eq_trace_sub U]
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.isValue] at hortho
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two]
  · linear_combination hortho
  · ring
  · ring
  · linear_combination hortho

private lemma sl2_conj_pow {K : Type*} [Ring K] {J A B : Matrix (Fin 2) (Fin 2) K}
    (h : J * A = B * J) (p : ℕ) : J * A ^ p = B ^ p * J := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, h, ← mul_assoc, ← pow_succ]

private lemma sl2_conj_list_prod {K : Type*} [Ring K] {J : Matrix (Fin 2) (Fin 2) K}
    {f g : ℕ → Matrix (Fin 2) (Fin 2) K} (h : ∀ p, J * f p = g p * J) (ps : List ℕ) :
    J * (ps.map f).prod = (ps.map g).prod * J := by
  induction ps with
  | nil => simp
  | cons p t ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [← mul_assoc, h p, mul_assoc, ih, ← mul_assoc]

/-- **Orthogonal-Axes Non-UP Theorem for `SL₂(K)`.** -/
theorem not_uniqueProds_of_orthogonalAxes {K : Type*} [Field K] (_h2 : (2 : K) ≠ 0)
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) K))
    {u s : Γ} (hu : u ≠ 1) (hs : s ≠ 1)
    (htr : (Matrix.trace ((s : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) ^ 2
      ≠ 4)
    (hortho :
      2 * Matrix.trace (((u * s : Γ) : Matrix.SpecialLinearGroup (Fin 2) K) :
        Matrix (Fin 2) (Fin 2) K) =
      Matrix.trace ((u : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) *
      Matrix.trace ((s : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K))
    (ps : List ℕ) (hps_ne : ps ≠ []) (hps : ∀ p ∈ ps, 1 ≤ p)
    (hpos : (ps.map fun p ↦ u ^ p * s).prod = 1) :
    ¬ UniqueProds Γ := by
  let U : Matrix.SpecialLinearGroup (Fin 2) K := u.1
  let S : Matrix.SpecialLinearGroup (Fin 2) K := s.1
  let J : Matrix (Fin 2) (Fin 2) K :=
    (2 : K) • (S : Matrix (Fin 2) (Fin 2) K) -
      Matrix.trace (S : Matrix (Fin 2) (Fin 2) K) • (1 : Matrix (Fin 2) (Fin 2) K)
  have hJdet : IsUnit J.det := by
    rw [sl2_det_two_mul_sub_trace (S : Matrix (Fin 2) (Fin 2) K) S.2]
    exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr htr.symm)
  have hJU : J * (U : Matrix (Fin 2) (Fin 2) K) =
      ((U⁻¹ : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * J :=
    sl2_ortho_conj_inv U S hortho
  have hJS : J * (S : Matrix (Fin 2) (Fin 2) K) = (S : Matrix (Fin 2) (Fin 2) K) * J := by
    simp [J, sub_mul, mul_sub]
  have hstep : ∀ p : ℕ,
      J * ((U : Matrix (Fin 2) (Fin 2) K) ^ p * (S : Matrix (Fin 2) (Fin 2) K)) =
        (((U⁻¹ : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) ^ p *
          (S : Matrix (Fin 2) (Fin 2) K)) * J := by
    intro p
    rw [← mul_assoc, sl2_conj_pow hJU p, mul_assoc, hJS, ← mul_assoc]
  have hprod :
      J * (ps.map fun p ↦ (U : Matrix (Fin 2) (Fin 2) K) ^ p * (S : Matrix (Fin 2) (Fin 2) K)).prod
        = (ps.map fun p ↦
            ((U⁻¹ : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) ^ p *
              (S : Matrix (Fin 2) (Fin 2) K)).prod * J :=
    sl2_conj_list_prod hstep ps
  let coeM : Γ →* Matrix (Fin 2) (Fin 2) K :=
    { toFun := fun x ↦ x.1.1
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hposM :
      (ps.map fun p ↦ (U : Matrix (Fin 2) (Fin 2) K) ^ p * (S : Matrix (Fin 2) (Fin 2) K)).prod
        = 1 := by
    have h1 := congrArg coeM hpos
    rw [map_one, map_list_prod, List.map_map] at h1
    have h2 : (coeM ∘ fun p ↦ u ^ p * s) =
        fun p ↦ (U : Matrix (Fin 2) (Fin 2) K) ^ p * (S : Matrix (Fin 2) (Fin 2) K) := by
      funext p
      simp [coeM, U, S]
    rwa [h2] at h1
  rw [hposM, mul_one] at hprod
  have hnegM :
      (ps.map fun p ↦
        ((U⁻¹ : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) ^ p *
          (S : Matrix (Fin 2) (Fin 2) K)).prod = 1 := by
    have hmul := congrArg (· * J⁻¹) hprod
    simp only [mul_assoc, Matrix.mul_nonsing_inv J hJdet, mul_one] at hmul
    exact hmul.symm
  have hneg : (ps.map fun p ↦ u⁻¹ ^ p * s).prod = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    change coeM (ps.map fun p ↦ u⁻¹ ^ p * s).prod = 1
    rw [map_list_prod, List.map_map]
    have h2 : (coeM ∘ fun p ↦ u⁻¹ ^ p * s) =
        fun p ↦ ((U⁻¹ : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) ^ p *
          (S : Matrix (Fin 2) (Fin 2) K) := by
      funext p
      simp [coeM, U, S]
    rw [h2]
    exact hnegM
  exact not_uniqueProds_of_twoMonoid hu hs ps ps hps_ne hps_ne hps hps hpos hneg

end OrthogonalAxes

end HyperbolicUP.Proof
end
