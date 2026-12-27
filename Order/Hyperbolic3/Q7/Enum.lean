/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.Order

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Exact 4D algebraic enumeration of `q7Group` elements by Frobenius norm

Using the off-diagonal parallelogram identity
`‖M₀₁‖² + ‖M₁₀‖² = 4 √2 * N(c₃) + N(2 c₁ + ω̄ c₃)`
and the diagonal discriminant identity
`((1 - 3ω) c₁ + (-5 - ω) c₂ + (-6 + 2ω) c₃)² = (-5 - ω) * (tr(X)² - 4 P(c₁, c₃))`
in `ℤ[ω]`, every element `X ∈ R₀` with `r0Norm X = 1`, `chi4 X = 1`, `r0Tr X ∈ traces`, and
`1000 * sl2FrobSq (r0ToMat X) ≤ B_milli` is guaranteed to lie in the computable finite list
`enumQ7ByBound B_milli traces`.
-/

@[expose] public section

namespace Depth1.Enum

open Complex Matrix Depth1 Depth1.Order

/-! ### Exact division and finite disk enumeration in `ℤ[ω]` -/

/-- Exact division in `ℤ[ω]`, returning `some q` iff `a = b * q` (`b ≠ 0`). -/
def zwDivExact (a b : ZW) : Option ZW :=
  let nb := b.normInt
  if nb = 0 then none
  else
    let cb : ZW := ⟨b.u + b.v, -b.v⟩
    let num := a * cb
    if num.u % nb = 0 ∧ num.v % nb = 0 then some ⟨num.u / nb, num.v / nb⟩
    else none

lemma zwDivExact_eq_some {a b q : ZW} (h : zwDivExact a b = some q) : a = b * q := by
  unfold zwDivExact at h
  dsimp only at h
  split_ifs at h with h0 hmod
  · simp only [Option.some.injEq] at h
    subst h
    have hnb : b.normInt ≠ 0 := h0
    have h1 : b.normInt * ((a * ⟨b.u + b.v, -b.v⟩).u / b.normInt) = (a * ⟨b.u + b.v, -b.v⟩).u := by
      have hm := Int.mul_ediv_add_emod (a * ⟨b.u + b.v, -b.v⟩).u b.normInt
      omega
    have h2 : b.normInt * ((a * ⟨b.u + b.v, -b.v⟩).v / b.normInt) = (a * ⟨b.u + b.v, -b.v⟩).v := by
      have hm := Int.mul_ediv_add_emod (a * ⟨b.u + b.v, -b.v⟩).v b.normInt
      omega
    have hcb : b * ⟨b.u + b.v, -b.v⟩ = ⟨b.normInt, 0⟩ := by
      ext <;> simp [ZW.normInt] <;> ring
    have hprod : ⟨b.normInt, 0⟩ * (b * ⟨(a * ⟨b.u + b.v, -b.v⟩).u / b.normInt,
        (a * ⟨b.u + b.v, -b.v⟩).v / b.normInt⟩) = ⟨b.normInt, 0⟩ * a := by
      calc ⟨b.normInt, 0⟩ * (b * ⟨(a * ⟨b.u + b.v, -b.v⟩).u / b.normInt,
              (a * ⟨b.u + b.v, -b.v⟩).v / b.normInt⟩)
          = b * (⟨b.normInt, 0⟩ * ⟨(a * ⟨b.u + b.v, -b.v⟩).u / b.normInt,
              (a * ⟨b.u + b.v, -b.v⟩).v / b.normInt⟩) := by ring
        _ = b * (a * ⟨b.u + b.v, -b.v⟩) := by
            congr 1; apply ZW.ext
            · change b.normInt * ((a * ⟨b.u + b.v, -b.v⟩).u / b.normInt) - 2 * 0 * _ = _
              rw [mul_zero, zero_mul, sub_zero, h1]
            · change b.normInt * ((a * ⟨b.u + b.v, -b.v⟩).v / b.normInt) + 0 * _ + 0 * _ = _
              rw [zero_mul, zero_mul, add_zero, add_zero, h2]
        _ = (b * ⟨b.u + b.v, -b.v⟩) * a := by ring
        _ = ⟨b.normInt, 0⟩ * a := by rw [hcb]
    have hsub : ⟨b.normInt, 0⟩ * (b * ⟨(a * ⟨b.u + b.v, -b.v⟩).u / b.normInt,
        (a * ⟨b.u + b.v, -b.v⟩).v / b.normInt⟩ - a) = 0 := by
      linear_combination hprod
    have hnz : (⟨b.normInt, 0⟩ : ZW) ≠ 0 := fun hz ↦ hnb (congrArg ZW.u hz)
    exact (sub_eq_zero.mp ((zw_mul_eq_zero hsub).resolve_left hnz)).symm

lemma zwDivExact_mul_left (b q : ZW) (hb : b ≠ 0) : zwDivExact (b * q) b = some q := by
  have hnb : b.normInt ≠ 0 := fun h0 ↦ hb ((zw_normInt_eq_zero b).mp h0)
  have hcb : b * q * ⟨b.u + b.v, -b.v⟩ = ⟨b.normInt * q.u, b.normInt * q.v⟩ := by
    ext <;> simp [ZW.normInt] <;> ring
  unfold zwDivExact
  dsimp only
  rw [ite_eq_right hnb, hcb]
  simp [Int.mul_emod_right, Int.mul_ediv_cancel_left _ hnb]

/-- Exact scalar division in `R₀`. -/
def r0DivExact (x : R0) (s : ZW) : Option R0 :=
  match zwDivExact x.c0 s, zwDivExact x.c1 s, zwDivExact x.c2 s, zwDivExact x.c3 s with
  | some y0, some y1, some y2, some y3 => some ⟨y0, y1, y2, y3⟩
  | _, _, _, _ => none

lemma r0DivExact_eq_some {x y : R0} {s : ZW} (h : r0DivExact x s = some y) :
    x = r0Smul s y := by
  unfold r0DivExact at h
  cases h0 : zwDivExact x.c0 s with
  | none => simp [h0] at h
  | some y0 =>
    cases h1 : zwDivExact x.c1 s with
    | none => simp [h0, h1] at h
    | some y1 =>
      cases h2 : zwDivExact x.c2 s with
      | none => simp [h0, h1, h2] at h
      | some y2 =>
        cases h3 : zwDivExact x.c3 s with
        | none => simp [h0, h1, h2, h3] at h
        | some y3 =>
          simp only [h0, h1, h2, h3, Option.some.injEq] at h
          subst h
          exact R0.ext (zwDivExact_eq_some h0) (zwDivExact_eq_some h1)
            (zwDivExact_eq_some h2) (zwDivExact_eq_some h3)

/-- Integer range `[lo, hi]` as a list. -/
def intRange (lo hi : ℤ) : List ℤ :=
  if hi < lo then []
  else (List.range (hi - lo + 1).toNat).map (fun i : ℕ ↦ lo + (i : ℤ))

lemma mem_intRange {lo hi x : ℤ} (h1 : lo ≤ x) (h2 : x ≤ hi) : x ∈ intRange lo hi := by
  unfold intRange
  rw [ite_eq_right (by omega), List.mem_map]
  exact ⟨(x - lo).toNat, List.mem_range.mpr (by omega), by omega⟩

/-! ### Kernel-reducible integer square root `isqrtNat` -/

/-- Structural binary search for `⌊√n⌋` on `[lo, hi]`. -/
def isqrtAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, lo, _ => lo
  | fuel + 1, n, lo, hi =>
    if hi ≤ lo + 1 then lo
    else
      let mid := (lo + hi) / 2
      if mid * mid ≤ n then isqrtAux fuel n mid hi
      else isqrtAux fuel n lo mid

private lemma isqrtAux_spec : ∀ fuel n lo hi,
    lo * lo ≤ n → n < hi * hi → hi - lo ≤ 2 ^ fuel →
    isqrtAux fuel n lo hi * isqrtAux fuel n lo hi ≤ n ∧
      n < (isqrtAux fuel n lo hi + 1) * (isqrtAux fuel n lo hi + 1)
  | 0, n, lo, hi, hlo, hhi, hgap => by
    simp only [isqrtAux, pow_zero] at *
    have hle : hi ≤ lo + 1 := by omega
    exact ⟨hlo, lt_of_lt_of_le hhi (Nat.mul_le_mul hle hle)⟩
  | fuel + 1, n, lo, hi, hlo, hhi, hgap => by
    simp only [isqrtAux]
    split_ifs with hdone hmid
    · exact ⟨hlo, lt_of_lt_of_le hhi (Nat.mul_le_mul hdone hdone)⟩
    · apply isqrtAux_spec fuel n ((lo + hi) / 2) hi hmid hhi
      have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
      omega
    · apply isqrtAux_spec fuel n lo ((lo + hi) / 2) hlo (by omega)
      have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
      omega

/-- Fast kernel-reducible integer square root `⌊√n⌋` (33-step binary search for `n < 2^64`). -/
def isqrtNat (n : ℕ) : ℕ :=
  if n < 18446744073709551616 then isqrtAux 33 n 0 (min (n + 1) 4294967296)
  else Nat.sqrt n

lemma isqrtNat_spec (n : ℕ) :
    isqrtNat n * isqrtNat n ≤ n ∧ n < (isqrtNat n + 1) * (isqrtNat n + 1) := by
  unfold isqrtNat
  split_ifs with h
  · apply isqrtAux_spec 33 n 0 (min (n + 1) 4294967296) (by simp) _ (by omega)
    rcases le_total (n + 1) 4294967296 with h1 | h2
    · rw [min_eq_left h1]; nlinarith
    · rw [min_eq_right h2]; omega
  · exact ⟨Nat.sqrt_le n, Nat.lt_succ_sqrt n⟩

lemma le_isqrtNat_of_sq_le {k n : ℕ} (h : k * k ≤ n) : k ≤ isqrtNat n := by
  have hlt := (isqrtNat_spec n).2
  by_contra hgt
  push Not at hgt
  have h1 : isqrtNat n + 1 ≤ k := hgt
  have h2 : (isqrtNat n + 1) * (isqrtNat n + 1) ≤ k * k := Nat.mul_le_mul h1 h1
  omega

lemma isqrtNat_mul_self (k : ℕ) : isqrtNat (k * k) = k := by
  have ⟨h1, h2⟩ := isqrtNat_spec (k * k)
  have h3 : k ≤ isqrtNat (k * k) := le_isqrtNat_of_sq_le le_rfl
  by_contra hne
  have h4 : k + 1 ≤ isqrtNat (k * k) := by omega
  have h5 : (k + 1) * (k + 1) ≤ isqrtNat (k * k) * isqrtNat (k * k) := Nat.mul_le_mul h4 h4
  nlinarith

/-- All `z ∈ ℤ[ω]` with `z.normInt ≤ N`. -/
def zwDisk (N : ℕ) : List ZW :=
  let vmax : ℤ := (isqrtNat (4 * N / 7) : ℤ)
  (intRange (-vmax) vmax).flatMap fun v ↦
    let rem : ℕ := 4 * N - (7 * v * v).toNat
    let smax : ℤ := (isqrtNat rem : ℤ)
    let ulo : ℤ := (-smax - v) / 2 - 1
    let uhi : ℤ := (smax - v) / 2 + 1
    (intRange ulo uhi).filterMap fun u ↦
      let z : ZW := ⟨u, v⟩
      if z.normInt ≤ (N : ℤ) then some z else none

lemma mem_zwDisk {N : ℕ} {z : ZW} (h : z.normInt ≤ (N : ℤ)) : z ∈ zwDisk N := by
  unfold zwDisk
  have h4 : (2 * z.u + z.v) ^ 2 + 7 * z.v ^ 2 ≤ 4 * (N : ℤ) := by
    unfold ZW.normInt at h; nlinarith
  have hvsq_nat : z.v.natAbs * z.v.natAbs ≤ 4 * N / 7 := by
    have h7 : 7 * (z.v.natAbs : ℤ) ^ 2 ≤ 4 * (N : ℤ) := by
      have : (z.v.natAbs : ℤ) ^ 2 = z.v ^ 2 := Int.natAbs_sq z.v
      rw [this]; nlinarith [sq_nonneg (2 * z.u + z.v)]
    have h7n : 7 * z.v.natAbs ^ 2 ≤ 4 * N := by exact_mod_cast h7
    have hsq : z.v.natAbs * z.v.natAbs = z.v.natAbs ^ 2 := (sq _).symm
    omega
  have hv_le : z.v.natAbs ≤ isqrtNat (4 * N / 7) := le_isqrtNat_of_sq_le hvsq_nat
  have hv_abs : -(z.v.natAbs : ℤ) ≤ z.v ∧ z.v ≤ (z.v.natAbs : ℤ) := by
    cases z.v with
    | ofNat k => simp
    | negSucc k => simp; omega
  have hv_mem : z.v ∈ intRange (-(isqrtNat (4 * N / 7) : ℤ)) (isqrtNat (4 * N / 7) : ℤ) :=
    mem_intRange (by omega) (by omega)
  refine List.mem_flatMap.mpr ⟨z.v, hv_mem, ?_⟩
  have h7v : (7 * z.v * z.v).toNat = 7 * z.v.natAbs ^ 2 := by
    have h1 : 7 * z.v * z.v = ((7 * z.v.natAbs ^ 2 : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.natAbs_sq]; ring
    rw [h1]; exact Int.toNat_natCast _
  have husq_nat : (2 * z.u + z.v).natAbs * (2 * z.u + z.v).natAbs ≤
      4 * N - (7 * z.v * z.v).toNat := by
    rw [h7v]
    have h1 : ((2 * z.u + z.v).natAbs : ℤ) ^ 2 + 7 * (z.v.natAbs : ℤ) ^ 2 ≤ 4 * (N : ℤ) := by
      rw [Int.natAbs_sq, Int.natAbs_sq]; exact h4
    have h1n : (2 * z.u + z.v).natAbs ^ 2 + 7 * z.v.natAbs ^ 2 ≤ 4 * N := by exact_mod_cast h1
    have hsq : (2 * z.u + z.v).natAbs * (2 * z.u + z.v).natAbs = (2 * z.u + z.v).natAbs ^ 2 :=
      (sq _).symm
    omega
  have hu_le : (2 * z.u + z.v).natAbs ≤ isqrtNat (4 * N - (7 * z.v * z.v).toNat) :=
    le_isqrtNat_of_sq_le husq_nat
  have huv_abs : -((2 * z.u + z.v).natAbs : ℤ) ≤ 2 * z.u + z.v ∧
      2 * z.u + z.v ≤ ((2 * z.u + z.v).natAbs : ℤ) := by
    cases (2 * z.u + z.v) with
    | ofNat k => simp
    | negSucc k => simp; omega
  set smax : ℤ := (isqrtNat (4 * N - (7 * z.v * z.v).toNat) : ℤ)
  have h2uv : -smax ≤ 2 * z.u + z.v ∧ 2 * z.u + z.v ≤ smax := by omega
  have hu_mem : z.u ∈ intRange ((-smax - z.v) / 2 - 1) ((smax - z.v) / 2 + 1) :=
    mem_intRange (by omega) (by omega)
  refine List.mem_filterMap.mpr ⟨z.u, hu_mem, ?_⟩
  simp [h]

/-- All `d ∈ ℤ[ω]` with `d.normInt = N` (`O(√N)` enumeration via `4 N = s² + 7 v²`). -/
def zwCircle (N : ℕ) : List ZW :=
  let vmax : ℤ := (isqrtNat (4 * N / 7) : ℤ)
  (intRange (-vmax) vmax).flatMap fun v ↦
    let rem : ℕ := 4 * N - (7 * v * v).toNat
    let s : ℕ := isqrtNat rem
    if s * s = rem then
      let cands : List ℤ := if s = 0 then [0] else [-(s : ℤ), (s : ℤ)]
      cands.filterMap fun sv ↦
        if (sv - v) % 2 = 0 then some ⟨(sv - v) / 2, v⟩ else none
    else []

lemma mem_zwCircle {N : ℕ} {z : ZW} (h : z.normInt = (N : ℤ)) : z ∈ zwCircle N := by
  unfold zwCircle
  have h4 : (2 * z.u + z.v) ^ 2 + 7 * z.v ^ 2 = 4 * (N : ℤ) := by
    unfold ZW.normInt at h; nlinarith
  have hvsq_nat : z.v.natAbs * z.v.natAbs ≤ 4 * N / 7 := by
    have h7 : 7 * (z.v.natAbs : ℤ) ^ 2 ≤ 4 * (N : ℤ) := by
      have : (z.v.natAbs : ℤ) ^ 2 = z.v ^ 2 := Int.natAbs_sq z.v
      rw [this]; nlinarith [sq_nonneg (2 * z.u + z.v)]
    have h7n : 7 * z.v.natAbs ^ 2 ≤ 4 * N := by exact_mod_cast h7
    have hsq : z.v.natAbs * z.v.natAbs = z.v.natAbs ^ 2 := (sq _).symm
    omega
  have hv_le : z.v.natAbs ≤ isqrtNat (4 * N / 7) := le_isqrtNat_of_sq_le hvsq_nat
  have hv_abs : -(z.v.natAbs : ℤ) ≤ z.v ∧ z.v ≤ (z.v.natAbs : ℤ) := by
    cases z.v with
    | ofNat k => simp
    | negSucc k => simp; omega
  have hv_mem : z.v ∈ intRange (-(isqrtNat (4 * N / 7) : ℤ)) (isqrtNat (4 * N / 7) : ℤ) :=
    mem_intRange (by omega) (by omega)
  refine List.mem_flatMap.mpr ⟨z.v, hv_mem, ?_⟩
  have h7v : (7 * z.v * z.v).toNat = 7 * z.v.natAbs ^ 2 := by
    have h1 : 7 * z.v * z.v = ((7 * z.v.natAbs ^ 2 : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.natAbs_sq]; ring
    rw [h1]; exact Int.toNat_natCast _
  have hrem : 4 * N - (7 * z.v * z.v).toNat = (2 * z.u + z.v).natAbs * (2 * z.u + z.v).natAbs := by
    rw [h7v]
    have h1 : ((2 * z.u + z.v).natAbs : ℤ) ^ 2 + 7 * (z.v.natAbs : ℤ) ^ 2 = 4 * (N : ℤ) := by
      rw [Int.natAbs_sq, Int.natAbs_sq]; exact h4
    have h1n : (2 * z.u + z.v).natAbs ^ 2 + 7 * z.v.natAbs ^ 2 = 4 * N := by exact_mod_cast h1
    have hsq : (2 * z.u + z.v).natAbs * (2 * z.u + z.v).natAbs = (2 * z.u + z.v).natAbs ^ 2 :=
      (sq _).symm
    omega
  have hsq_eq : isqrtNat (4 * N - (7 * z.v * z.v).toNat) = (2 * z.u + z.v).natAbs := by
    rw [hrem, isqrtNat_mul_self]
  dsimp only
  rw [hsq_eq, ite_eq_left hrem.symm]
  refine List.mem_filterMap.mpr ⟨2 * z.u + z.v, ?_, ?_⟩
  · split_ifs with hs0
    · have : 2 * z.u + z.v = 0 := Int.natAbs_eq_zero.mp hs0
      simp [this]
    · cases hcases : 2 * z.u + z.v with
      | ofNat k => simp
      | negSucc k =>
        simp only [Int.natAbs_negSucc, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one,
          neg_add_rev, Int.reduceNeg, List.mem_cons, List.not_mem_nil, or_false]
        left; omega
  · have hmod : (2 * z.u + z.v - z.v) % 2 = 0 := by
      have : 2 * z.u + z.v - z.v = 2 * z.u := by ring
      rw [this]; simp
    rw [ite_eq_left hmod]
    simp

/-- All `d ∈ ℤ[ω]` satisfying `d * d = z` (`O(√N(d))`). -/
def zwSqrts (z : ZW) : List ZW :=
  let nz := z.normInt.toNat
  let nd := isqrtNat nz
  if nd * nd = nz then (zwCircle nd).filter fun d ↦ decide (d * d = z)
  else []

lemma mem_zwSqrts {d z : ZW} (h : d * d = z) : d ∈ zwSqrts z := by
  unfold zwSqrts
  dsimp only
  have hnn : 0 ≤ d.normInt := zw_normInt_nonneg d
  have hnz : z.normInt = d.normInt * d.normInt := by rw [← h, zw_normInt_mul]
  have hto : z.normInt.toNat = d.normInt.toNat * d.normInt.toNat := by
    rw [hnz, Int.toNat_mul hnn hnn]
  have hsq : isqrtNat z.normInt.toNat = d.normInt.toNat := by
    rw [hto, isqrtNat_mul_self]
  rw [hsq, ite_eq_left hto.symm]
  refine List.mem_filter.mpr ⟨mem_zwCircle (by omega), by simp [h]⟩

/-! ### Exact parallelogram and discriminant identities for `R₀` -/

lemma r0ToMat_01 (x : R0) :
    (r0ToMat x) 0 1 = c0C * (zwToC x.c1 + muC * zwToC x.c3) := by
  simp only [r0ToMat, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    matA, matC, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.reduceEq, ↓reduceIte, mul_zero,
    add_zero, zero_add]
  ring

lemma r0ToMat_10 (x : R0) :
    (r0ToMat x) 1 0 = c0C * (zwToC x.c1 + lamC * zwToC x.c3) := by
  simp only [r0ToMat, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    matA, matC, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.reduceEq, ↓reduceIte, mul_zero,
    add_zero, zero_add]
  ring

/-- Exact off-diagonal parallelogram identity:
`‖M₀₁‖² + ‖M₁₀‖² = 4 √2 * N(c₃) + N(2 c₁ + ω̄ c₃)`. -/
lemma r0_offdiag_parallelogram (x : R0) :
    ‖(r0ToMat x) 0 1‖ ^ 2 + ‖(r0ToMat x) 1 0‖ ^ 2 =
      4 * Real.sqrt 2 * (x.c3.normInt : ℝ) +
        ((⟨2, 0⟩ * x.c1 + ZW.omegaBar * x.c3).normInt : ℝ) := by
  have hsub : (r0ToMat x) 1 0 - (r0ToMat x) 0 1 = c0C * w0 * zwToC x.c3 := by
    rw [r0ToMat_10, r0ToMat_01]
    linear_combination c0C * zwToC x.c3 * lamC_sub_muC
  have hadd : (r0ToMat x) 1 0 + (r0ToMat x) 0 1 =
      c0C * zwToC (⟨2, 0⟩ * x.c1 + ZW.omegaBar * x.c3) := by
    rw [r0ToMat_10, r0ToMat_01, map_add, map_mul, map_mul, zwToC_omegaBar]
    have h2 : zwToC ⟨2, 0⟩ = 2 := by simp [zwToC]
    rw [h2]
    linear_combination c0C * zwToC x.c3 * lamC_add_muC
  have hpar : ‖(r0ToMat x) 1 0 - (r0ToMat x) 0 1‖ ^ 2 +
      ‖(r0ToMat x) 1 0 + (r0ToMat x) 0 1‖ ^ 2 =
      2 * (‖(r0ToMat x) 0 1‖ ^ 2 + ‖(r0ToMat x) 1 0‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_add]
    ring
  have hc0 : ‖c0C‖ ^ 2 = 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [c0C, mul_zero, zero_add]
    exact Real.mul_self_sqrt (by norm_num)
  have hw0 : ‖w0‖ ^ 2 = 4 * Real.sqrt 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [w0, mul_neg, neg_mul, neg_neg]
    nlinarith [pRe_sq, pIm_sq]
  have hnorm_sub : ‖(r0ToMat x) 1 0 - (r0ToMat x) 0 1‖ ^ 2 =
      8 * Real.sqrt 2 * (x.c3.normInt : ℝ) := by
    rw [hsub, norm_mul, norm_mul, mul_pow, mul_pow, hc0, hw0, Complex.sq_norm,
      ← zw_normInt_eq_normSq]
    ring
  have hnorm_add : ‖(r0ToMat x) 1 0 + (r0ToMat x) 0 1‖ ^ 2 =
      2 * ((⟨2, 0⟩ * x.c1 + ZW.omegaBar * x.c3).normInt : ℝ) := by
    rw [hadd, norm_mul, mul_pow, hc0, Complex.sq_norm, ← zw_normInt_eq_normSq]
  linarith

/-- Off-diagonal determinant polynomial `P(c₁, c₃) = 1 - 2 (c₁² + ω̄ c₁ c₃ + c₃²)`. -/
def diagProdZW (c1 c3 : ZW) : ZW :=
  1 - ⟨2, 0⟩ * (c1 * c1 + ZW.omegaBar * c1 * c3 + c3 * c3)

lemma r0_diag_prod (x : R0) (hN : r0Norm x = 1) :
    (r0ToMat x) 0 0 * (r0ToMat x) 1 1 = zwToC (diagProdZW x.c1 x.c3) := by
  have hdet : (r0ToMat x) 0 0 * (r0ToMat x) 1 1 - (r0ToMat x) 0 1 * (r0ToMat x) 1 0 = 1 := by
    have hd := r0ToMat_det x
    rw [Matrix.det_fin_two, hN, map_one] at hd
    exact hd
  have hoff : (r0ToMat x) 0 1 * (r0ToMat x) 1 0 =
      -2 * (zwToC x.c1 ^ 2 + wbC * zwToC x.c1 * zwToC x.c3 + zwToC x.c3 ^ 2) := by
    rw [r0ToMat_01, r0ToMat_10]
    linear_combination (zwToC x.c1 + muC * zwToC x.c3) * (zwToC x.c1 + lamC * zwToC x.c3) * c0C_sq -
      2 * zwToC x.c1 * zwToC x.c3 * lamC_add_muC - 2 * zwToC x.c3 ^ 2 * lamC_mul_muC
  have h2 : zwToC ⟨2, 0⟩ = 2 := by simp [zwToC]
  simp only [diagProdZW, map_sub, map_one, map_mul, map_add, h2, zwToC_omegaBar]
  linear_combination hdet + hoff

/-- Diagonal difference `w₀ * (M₀₀ - M₁₁)` as an exact element of `ℤ[ω]`. -/
def diagDiffZW (c1 c2 c3 : ZW) : ZW :=
  ⟨1, -3⟩ * c1 + ⟨-5, -1⟩ * c2 + ⟨-6, 2⟩ * c3

lemma r0_diag_diff (x : R0) :
    w0 * ((r0ToMat x) 0 0 - (r0ToMat x) 1 1) = zwToC (diagDiffZW x.c1 x.c2 x.c3) := by
  have ha0 : w0 * a0C = -2 * wC - muC * wbC := mul_div_cancel₀ _ w0_ne_zero
  have ha3 : w0 * a3C = 2 * wC + lamC * wbC := by
    dsimp only [a3C]
    linear_combination -ha0 - wbC * lamC_sub_muC
  have hc1_coef : w0 * (a0C - a3C) = 1 - 3 * wC := by
    linear_combination ha0 - ha3 - wbC * lamC_add_muC - wbC_sq - wC_add_wbC
  have hc2_coef : w0 * (lamC - muC) = -5 - wC := by
    linear_combination w0 * lamC_sub_muC + w0_sq + wbC_sq + wC_add_wbC
  have hc3_coef : w0 * (a0C * lamC - a3C * muC) = -6 + 2 * wC := by
    linear_combination lamC * ha0 - muC * ha3 - 2 * wC * lamC_add_muC -
      2 * wbC * lamC_mul_muC - 2 * wC_mul_wbC - 2 * wC_add_wbC
  have h00 : (r0ToMat x) 0 0 =
      zwToC x.c0 + zwToC x.c1 * a0C + zwToC x.c2 * lamC + zwToC x.c3 * (a0C * lamC) := by
    simp only [r0ToMat, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      matA, matC, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte, mul_zero, add_zero]
    ring
  have h11 : (r0ToMat x) 1 1 =
      zwToC x.c0 + zwToC x.c1 * a3C + zwToC x.c2 * muC + zwToC x.c3 * (a3C * muC) := by
    simp only [r0ToMat, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      matA, matC, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte, mul_zero, zero_add]
    ring
  have hk1 : zwToC ⟨1, -3⟩ = 1 - 3 * wC := by simp [zwToC]; ring
  have hk2 : zwToC ⟨-5, -1⟩ = -5 - wC := by simp [zwToC]; ring
  have hk3 : zwToC ⟨-6, 2⟩ = -6 + 2 * wC := by simp [zwToC]
  rw [h00, h11]
  simp only [diagDiffZW, map_add, map_mul, hk1, hk2, hk3]
  linear_combination zwToC x.c1 * hc1_coef + zwToC x.c2 * hc2_coef + zwToC x.c3 * hc3_coef

/-- Exact discriminant identity in `ℤ[ω]`:
`diagDiffZW c1 c2 c3 ^ 2 = (-5 - ω) * (r0Tr x ^ 2 - 4 * diagProdZW c1 c3)`. -/
lemma r0_disc_eq (x : R0) (hN : r0Norm x = 1) :
    diagDiffZW x.c1 x.c2 x.c3 * diagDiffZW x.c1 x.c2 x.c3 =
      ⟨-5, -1⟩ * (r0Tr x * r0Tr x - ⟨4, 0⟩ * diagProdZW x.c1 x.c3) := by
  apply zwToC_injective
  have htr : zwToC (r0Tr x) = (r0ToMat x) 0 0 + (r0ToMat x) 1 1 := by
    rw [← r0ToMat_trace]; simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have hprod := r0_diag_prod x hN
  have hdiff := r0_diag_diff x
  have hw0sq : zwToC ⟨-5, -1⟩ = w0 ^ 2 := by
    have hk : zwToC ⟨-5, -1⟩ = -5 - wC := by simp [zwToC]; ring
    rw [hk]
    linear_combination -w0_sq - wbC_sq - wC_add_wbC
  have h4 : zwToC ⟨4, 0⟩ = 4 := by simp [zwToC]
  simp only [map_mul, map_sub, h4, hw0sq, ← hdiff, htr, ← hprod]
  ring

/-! ### Complete 4D enumerator `enumQ7ByBound` -/

/-- Exact 4D algebraic enumerator of all `X ∈ R₀` with `r0Norm X = 1`, `chi4 X = 1`,
`r0Tr X ∈ traces`, and `1000 * sl2FrobSq (r0ToMat X) ≤ B_milli`. -/
def enumQ7ByBound (B_milli : ℕ) (traces : List ZW) : List R0 :=
  let c3Max : ℕ := B_milli / 5656
  (zwDisk c3Max).flatMap fun c3 ↦
    let f3 : ℕ := 5656 * c3.normInt.toNat
    if B_milli < f3 then []
    else
      let sMax : ℕ := (B_milli - f3) / 1000
      let wbc3 := ZW.omegaBar * c3
      (zwDisk sMax).flatMap fun s ↦
        let d1 := s - wbc3
        if d1.u % 2 ≠ 0 ∨ d1.v % 2 ≠ 0 then []
        else
          let c1 : ZW := ⟨d1.u / 2, d1.v / 2⟩
          let fOffLo : ℕ := f3 + 1000 * s.normInt.toNat
          if B_milli < fOffLo then []
          else
            let rem : ℕ := B_milli - fOffLo
            let P := diagProdZW c1 c3
            if rem * rem < 4000000 * P.normInt.toNat then []
            else
              traces.flatMap fun t ↦
                if (rem : ℤ) * 2 < (t.normInt * 1000) then []
                else
                  let rhs := ⟨-5, -1⟩ * (t * t - ⟨4, 0⟩ * P)
                  (zwSqrts rhs).filterMap fun D ↦
                    let num2 := D - ⟨1, -3⟩ * c1 - ⟨-6, 2⟩ * c3
                    match zwDivExact num2 ⟨-5, -1⟩ with
                    | none => none
                    | some c2 =>
                      let num0 := t - ZW.omegaBar * c1 - ZW.omegaBar * c2 + ⟨0, 2⟩ * c3
                      if num0.u % 2 = 0 ∧ num0.v % 2 = 0 then
                        let X : R0 := ⟨⟨num0.u / 2, num0.v / 2⟩, c1, c2, c3⟩
                        if decide (chi4 X = 1) && decide (r0Norm X = 1) then some X else none
                      else none

/-- Soundness of `enumQ7ByBound`: every element of `R₀` satisfying the norm, character, trace,
and Frobenius bounds belongs to `enumQ7ByBound B_milli traces`. -/
theorem mem_enumQ7ByBound {B_milli : ℕ} {traces : List ZW} {x : R0}
    (hN : r0Norm x = 1) (hC : chi4 x = 1) (hT : r0Tr x ∈ traces)
    (hF : 1000 * UPMech.sl2FrobSq (r0ToMat x) ≤ (B_milli : ℝ)) :
    x ∈ enumQ7ByBound B_milli traces := by
  have h42 : (5656 : ℝ) ≤ 4000 * Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hpar := r0_offdiag_parallelogram x
  set s : ZW := ⟨2, 0⟩ * x.c1 + ZW.omegaBar * x.c3
  have hc3nn : 0 ≤ x.c3.normInt := zw_normInt_nonneg x.c3
  have hsnn : 0 ≤ s.normInt := zw_normInt_nonneg s
  have hdiag_nn : 0 ≤ ‖(r0ToMat x) 0 0‖ ^ 2 + ‖(r0ToMat x) 1 1‖ ^ 2 := by positivity
  have hoff_le : 1000 * (‖(r0ToMat x) 0 1‖ ^ 2 + ‖(r0ToMat x) 1 0‖ ^ 2) +
      1000 * (‖(r0ToMat x) 0 0‖ ^ 2 + ‖(r0ToMat x) 1 1‖ ^ 2) ≤ (B_milli : ℝ) := by
    unfold UPMech.sl2FrobSq at hF; linarith
  have hf_off_lo : (5656 : ℝ) * (x.c3.normInt : ℝ) + 1000 * (s.normInt : ℝ) ≤
      1000 * (‖(r0ToMat x) 0 1‖ ^ 2 + ‖(r0ToMat x) 1 0‖ ^ 2) := by
    rw [hpar]
    have hc3r : (0 : ℝ) ≤ (x.c3.normInt : ℝ) := by exact_mod_cast hc3nn
    nlinarith
  have hf_off_nat : 5656 * x.c3.normInt.toNat + 1000 * s.normInt.toNat ≤ B_milli := by
    have h1 : (5656 : ℝ) * (x.c3.normInt : ℝ) + 1000 * (s.normInt : ℝ) ≤ (B_milli : ℝ) := by
      linarith
    have h2 : 5656 * x.c3.normInt + 1000 * s.normInt ≤ (B_milli : ℤ) := by exact_mod_cast h1
    omega
  have hc3_mem : x.c3 ∈ zwDisk (B_milli / 5656) := by
    apply mem_zwDisk
    omega
  unfold enumQ7ByBound
  refine List.mem_flatMap.mpr ⟨x.c3, hc3_mem, ?_⟩
  rw [ite_eq_right (by omega)]
  have hs_mem : s ∈ zwDisk ((B_milli - 5656 * x.c3.normInt.toNat) / 1000) := by
    apply mem_zwDisk
    omega
  refine List.mem_flatMap.mpr ⟨s, hs_mem, ?_⟩
  have hd1 : s - ZW.omegaBar * x.c3 = ⟨2 * x.c1.u, 2 * x.c1.v⟩ := by
    dsimp only [s]; ext <;> simp
  have hd1_even : ¬ ((s - ZW.omegaBar * x.c3).u % 2 ≠ 0 ∨ (s - ZW.omegaBar * x.c3).v % 2 ≠ 0) := by
    rw [hd1]; simp
  rw [ite_eq_right hd1_even]
  have hc1_eq : (⟨(s - ZW.omegaBar * x.c3).u / 2, (s - ZW.omegaBar * x.c3).v / 2⟩ : ZW) = x.c1 := by
    rw [hd1]; ext <;> simp
  simp only [hc1_eq]
  rw [ite_eq_right (by omega)]
  -- Diagonal norm lower bound `2 √(N(P)) ≤ ‖M₀₀‖² + ‖M₁₁‖² ≤ rem / 1000`.
  set P := diagProdZW x.c1 x.c3
  set rem : ℕ := B_milli - (5656 * x.c3.normInt.toNat + 1000 * s.normInt.toNat)
  have hdiag_le : 1000 * (‖(r0ToMat x) 0 0‖ ^ 2 + ‖(r0ToMat x) 1 1‖ ^ 2) ≤ (rem : ℝ) := by
    have hcast : (rem : ℝ) = (B_milli : ℝ) -
        (5656 * (x.c3.normInt : ℝ) + 1000 * (s.normInt : ℝ)) := by
      have : (rem : ℤ) = (B_milli : ℤ) - (5656 * x.c3.normInt + 1000 * s.normInt) := by omega
      exact_mod_cast this
    linarith
  have hP_bd : ¬ (rem * rem < 4000000 * P.normInt.toNat) := by
    have hPnn : 0 ≤ P.normInt := zw_normInt_nonneg P
    have hPsq : (P.normInt : ℝ) = ‖(r0ToMat x) 0 0‖ ^ 2 * ‖(r0ToMat x) 1 1‖ ^ 2 := by
      rw [zw_normInt_eq_normSq, ← r0_diag_prod x hN, Complex.normSq_mul,
        ← Complex.sq_norm, ← Complex.sq_norm]
    have hamgm : 4 * (P.normInt : ℝ) ≤ (‖(r0ToMat x) 0 0‖ ^ 2 + ‖(r0ToMat x) 1 1‖ ^ 2) ^ 2 := by
      rw [hPsq]
      nlinarith [sq_nonneg (‖(r0ToMat x) 0 0‖ ^ 2 - ‖(r0ToMat x) 1 1‖ ^ 2)]
    have hreal : (4000000 : ℝ) * (P.normInt : ℝ) ≤ (rem : ℝ) * (rem : ℝ) := by
      have hrem_nn : (0 : ℝ) ≤ (rem : ℝ) := Nat.cast_nonneg rem
      nlinarith
    have hint : 4000000 * P.normInt ≤ (rem : ℤ) * (rem : ℤ) := by exact_mod_cast hreal
    omega
  rw [ite_eq_right hP_bd]
  refine List.mem_flatMap.mpr ⟨r0Tr x, hT, ?_⟩
  -- Trace bound `N(r0Tr x) = ‖M₀₀ + M₁₁‖² ≤ 2 (‖M₀₀‖² + ‖M₁₁‖²) ≤ 2 * rem / 1000`.
  have ht_bd : ¬ ((rem : ℤ) * 2 < (r0Tr x).normInt * 1000) := by
    have htr : zwToC (r0Tr x) = (r0ToMat x) 0 0 + (r0ToMat x) 1 1 := by
      rw [← r0ToMat_trace]; simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    have hcs : ((r0Tr x).normInt : ℝ) ≤ 2 * (‖(r0ToMat x) 0 0‖ ^ 2 + ‖(r0ToMat x) 1 1‖ ^ 2) := by
      rw [zw_normInt_eq_normSq, htr, ← Complex.sq_norm]
      have htri : ‖(r0ToMat x) 0 0 + (r0ToMat x) 1 1‖ ≤
          ‖(r0ToMat x) 0 0‖ + ‖(r0ToMat x) 1 1‖ := norm_add_le _ _
      have hsq : ‖(r0ToMat x) 0 0 + (r0ToMat x) 1 1‖ ^ 2 ≤
          (‖(r0ToMat x) 0 0‖ + ‖(r0ToMat x) 1 1‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖(r0ToMat x) 0 0‖ - ‖(r0ToMat x) 1 1‖)]
    have hreal : ((r0Tr x).normInt : ℝ) * 1000 ≤ (rem : ℝ) * 2 := by linarith
    have hint : (r0Tr x).normInt * 1000 ≤ (rem : ℤ) * 2 := by exact_mod_cast hreal
    omega
  rw [ite_eq_right ht_bd]
  set D := diagDiffZW x.c1 x.c2 x.c3
  have hD_mem : D ∈ zwSqrts (⟨-5, -1⟩ * (r0Tr x * r0Tr x - ⟨4, 0⟩ * P)) :=
    mem_zwSqrts (r0_disc_eq x hN)
  refine List.mem_filterMap.mpr ⟨D, hD_mem, ?_⟩
  have hnum2 : D - ⟨1, -3⟩ * x.c1 - ⟨-6, 2⟩ * x.c3 = ⟨-5, -1⟩ * x.c2 := by
    dsimp only [D, diagDiffZW]; ring
  rw [hnum2, zwDivExact_mul_left _ _ (by decide)]
  dsimp only
  have hnum0 : r0Tr x - ZW.omegaBar * x.c1 - ZW.omegaBar * x.c2 + ⟨0, 2⟩ * x.c3 =
      ⟨2 * x.c0.u, 2 * x.c0.v⟩ := by
    ext <;> simp [r0Tr, ZW.omegaBar] <;> ring
  rw [hnum0]
  have hx_eq : (⟨⟨2 * x.c0.u / 2, 2 * x.c0.v / 2⟩, x.c1, x.c2, x.c3⟩ : R0) = x := by
    apply R0.ext <;> first | rfl | (ext <;> simp)
  simp [hC, hN]

end Depth1.Enum
end
