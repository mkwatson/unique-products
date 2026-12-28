/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.SmallCancellation.SignLaw.CubeDeps
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Duchamp-Thibon Bi-Orderability of Right-Angled Artin Groups

This file proves that every right-angled Artin group `CubeUP.RAAG Γ` (for an arbitrary simple
graph `Γ : SimpleGraph V`) is bi-orderable (`CubeUP.RAAG.raag_isBiOrderable`) and hence
left-orderable (`CubeUP.RAAG.raag_isLeftOrderable`), via the Magnus embedding into the unit
formal power series group over the trace monoid `TraceMonoid Γ` (Duchamp and Thibon, 1992).
-/

@[expose] public section

universe u v

namespace CubeUP.RAAG

open Finset CubeUP CubeUP.SolvableBiOrder
/-! ### Trace monoid, unit formal power series, and Duchamp–Thibon RAAG bi-orderability -/

section DuchampThibon

/-- Monoid congruence generating the partially commutative trace monoid `M_Γ` of a simple graph
`Γ : SimpleGraph V`. -/
def traceCon {V : Type u} (Γ : SimpleGraph V) : Con (FreeMonoid V) :=
  conGen fun w₁ w₂ ↦ ∃ u v : V, Γ.Adj u v ∧
    w₁ = FreeMonoid.of u * FreeMonoid.of v ∧ w₂ = FreeMonoid.of v * FreeMonoid.of u

/-- The partially commutative trace monoid `M_Γ = ⟨V | uv = vu (Γ.Adj u v)⟩`. -/
abbrev TraceMonoid {V : Type u} (Γ : SimpleGraph V) : Type u :=
  (traceCon Γ).Quotient

/-- Canonical generator `v ↦ [v]` in `TraceMonoid Γ`. -/
def traceOf {V : Type u} (Γ : SimpleGraph V) (v : V) : TraceMonoid Γ :=
  (traceCon Γ).mk' (FreeMonoid.of v)

lemma traceOf_comm {V : Type u} {Γ : SimpleGraph V} {u v : V} (h : Γ.Adj u v) :
    traceOf Γ u * traceOf Γ v = traceOf Γ v * traceOf Γ u := by
  change (traceCon Γ).mk' (FreeMonoid.of u * FreeMonoid.of v) =
    (traceCon Γ).mk' (FreeMonoid.of v * FreeMonoid.of u)
  exact (Con.eq (traceCon Γ)).mpr (ConGen.Rel.of _ _ ⟨u, v, h, rfl, rfl⟩)

/-- 2-letter projection `TraceMonoid Γ →* FreeMonoid Bool` for non-adjacent `a ≠ b`: sends
`a ↦ true`, `b ↦ false`, and all other letters to `1`. -/
noncomputable def traceProj2 {V : Type u} (Γ : SimpleGraph V) (a b : V)
    (hne : a ≠ b) (hnadj : ¬ Γ.Adj a b) : TraceMonoid Γ →* FreeMonoid Bool := by
  classical
  let f : FreeMonoid V →* FreeMonoid Bool := FreeMonoid.lift fun x ↦
    if x = a then FreeMonoid.of true else if x = b then FreeMonoid.of false else 1
  exact (traceCon Γ).lift f (by
    rw [traceCon]
    refine Con.conGen_le.mpr ?_
    rintro w₁ w₂ ⟨u, v, huv, rfl, rfl⟩
    change f (FreeMonoid.of u * FreeMonoid.of v) = f (FreeMonoid.of v * FreeMonoid.of u)
    simp only [map_mul, f, FreeMonoid.lift_eval_of]
    by_cases hua : u = a
    · have hvb : v ≠ b := fun h ↦ hnadj (hua ▸ h ▸ huv)
      simp [hua, hvb]
    · by_cases hub : u = b
      · have hva : v ≠ a := fun h ↦ hnadj (hub ▸ h ▸ huv.symm)
        simp [hub, hva, hne.symm]
      · simp [hua, hub])

/-- Letter count homomorphism `TraceMonoid Γ →* Multiplicative ℕ` counting occurrences of `a`. -/
noncomputable def traceCount {V : Type u} (Γ : SimpleGraph V) (a : V) :
    TraceMonoid Γ →* Multiplicative ℕ := by
  classical
  let f : FreeMonoid V →* Multiplicative ℕ := FreeMonoid.lift fun x ↦
    if x = a then Multiplicative.ofAdd 1 else 1
  exact (traceCon Γ).lift f (by
    rw [traceCon]
    refine Con.conGen_le.mpr ?_
    rintro w₁ w₂ ⟨u, v, _, rfl, rfl⟩
    change f (FreeMonoid.of u * FreeMonoid.of v) = f (FreeMonoid.of v * FreeMonoid.of u)
    rw [map_mul, map_mul, mul_comm])

/-- Group of formal power series `1 + ∑_{n ≥ 1} f_n X^n` with constant term `1` over a ring `R`. -/
@[ext]
structure UnitSeries (R : Type u) [Ring R] : Type u where
  /-- Coefficient of `X^n`. -/
  coeff : ℕ → R
  /-- Constant term equals `1`. -/
  coeff_zero : coeff 0 = 1

namespace UnitSeries

variable {R : Type u} [Ring R]

/-- Identity series `1`. -/
def one : UnitSeries R :=
  ⟨fun n ↦ if n = 0 then 1 else 0, rfl⟩

/-- Cauchy product of unit series. -/
def mul (f g : UnitSeries R) : UnitSeries R :=
  ⟨fun n ↦ ∑ i ∈ Finset.range (n + 1), f.coeff i * g.coeff (n - i), by
    simp [f.coeff_zero, g.coeff_zero]⟩

/-- Recursive coefficients of the right-inverse series `f⁻¹`. -/
def invCoeff (f : UnitSeries R) : ℕ → R
  | 0 => 1
  | n + 1 => - ∑ i ∈ Finset.range (n + 1), f.coeff (i + 1) * invCoeff f (n - i)

/-- Multiplicative inverse of a unit series. -/
def inv (f : UnitSeries R) : UnitSeries R :=
  ⟨invCoeff f, by rw [invCoeff]⟩

lemma mul_assoc_coeff (f g h : UnitSeries R) (n : ℕ) :
    (mul (mul f g) h).coeff n = (mul f (mul g h)).coeff n := by
  dsimp only [mul]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij
    (fun (p : Σ _ : ℕ, ℕ) _ ↦ (⟨p.2, p.1 - p.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · rintro ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨rfl, hsub⟩
    have : i₁ = i₂ := by omega
    subst this; rfl
  · rintro ⟨j, k⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_range] at hq
    refine ⟨⟨j + k, j⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · simp
  · rintro ⟨i, j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have h1 : n - j - (i - j) = n - i := by omega
    rw [h1, mul_assoc]

lemma one_mul_series (f : UnitSeries R) : mul one f = f := by
  ext n
  dsimp only [mul, one]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; simp [hi]
  · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.succ_pos n))).elim

lemma mul_one_series (f : UnitSeries R) : mul f one = f := by
  ext n
  dsimp only [mul, one]
  rw [Finset.sum_eq_single n]
  · simp
  · intro i hi hne
    have hsub : n - i ≠ 0 := by rw [Finset.mem_range] at hi; omega
    simp [hsub]
  · intro hn; exact (hn (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim

lemma mul_inv_series (f : UnitSeries R) : mul f (inv f) = one := by
  ext n
  cases n with
  | zero => simp [mul, inv, invCoeff, one, f.coeff_zero]
  | succ n =>
    dsimp only [mul, inv, one]
    rw [Finset.sum_range_succ', f.coeff_zero, one_mul, Nat.sub_zero]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.succ_ne_zero, ↓reduceIte, invCoeff, add_neg_cancel]

instance : Group (UnitSeries R) where
  one := one
  mul := mul
  inv := inv
  mul_assoc f g h := by ext n; exact mul_assoc_coeff f g h n
  one_mul := one_mul_series
  mul_one := mul_one_series
  inv_mul_cancel f := by
    have h1 : mul (inv f) f = mul (mul (inv f) f) (mul (inv f) (inv (inv f))) := by
      rw [mul_inv_series, mul_one_series]
    have h2 : mul (mul (inv f) f) (mul (inv f) (inv (inv f))) =
        mul (inv f) (mul (mul f (inv f)) (inv (inv f))) := by
      ext n
      calc (mul (mul (inv f) f) (mul (inv f) (inv (inv f)))).coeff n
          = (mul (inv f) (mul f (mul (inv f) (inv (inv f))))).coeff n :=
            mul_assoc_coeff (inv f) f (mul (inv f) (inv (inv f))) n
        _ = (mul (inv f) (mul (mul f (inv f)) (inv (inv f)))).coeff n := by
            have hass : mul f (mul (inv f) (inv (inv f))) =
                mul (mul f (inv f)) (inv (inv f)) := by
              ext m; exact (mul_assoc_coeff f (inv f) (inv (inv f)) m).symm
            rw [hass]
    change mul (inv f) f = one
    rw [h1, h2, mul_inv_series, one_mul_series, mul_inv_series]

/-- Coefficient of `1 : UnitSeries R` at degree `n`. -/
lemma coeff_one (n : ℕ) : (1 : UnitSeries R).coeff n = if n = 0 then 1 else 0 := rfl

/-- Coefficient of `f * g : UnitSeries R` at degree `n`. -/
lemma coeff_mul (f g : UnitSeries R) (n : ℕ) :
    (f * g).coeff n = ∑ i ∈ Finset.range (n + 1), f.coeff i * g.coeff (n - i) := rfl

/-- Lowest nonzero positive degree of `f * g` when `f` has degree `k` and `g` has degree `l`. -/
lemma coeff_mul_of_low {f g : UnitSeries R} {k : ℕ} (hk : 1 ≤ k)
    (hf : ∀ j, 1 ≤ j → j < k → f.coeff j = 0)
    (hg : ∀ j, 1 ≤ j → j < k → g.coeff j = 0) :
    (∀ j, 1 ≤ j → j < k → (f * g).coeff j = 0) ∧
    (f * g).coeff k = f.coeff k + g.coeff k := by
  constructor
  · intro j hj1 hjk
    change ∑ i ∈ Finset.range (j + 1), f.coeff i * g.coeff (j - i) = 0
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    by_cases hi0 : i = 0
    · subst hi0; rw [Nat.sub_zero, hg j hj1 hjk, mul_zero]
    · by_cases hij : i = j
      · rw [hij, hf j hj1 hjk, zero_mul]
      · rw [hf i (by omega) (by omega), zero_mul]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    change ∑ i ∈ Finset.range (m + 1 + 1), f.coeff i * g.coeff (m + 1 - i) =
      f.coeff (m + 1) + g.coeff (m + 1)
    rw [Finset.sum_range_succ, Nat.sub_self, g.coeff_zero, mul_one,
      Finset.sum_range_succ', Nat.sub_zero, f.coeff_zero, one_mul]
    have hmid : ∑ x ∈ Finset.range m, f.coeff (x + 1) * g.coeff (m + 1 - (x + 1)) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.mem_range] at hx
      rw [hf (x + 1) (by omega) (by omega), zero_mul]
    rw [hmid, zero_add, add_comm]

/-- Lowest nonzero positive degree of a conjugate `h * f * h⁻¹` equals that of `f`. -/
lemma coeff_conj_of_low {f h : UnitSeries R} {k : ℕ} (hk : 1 ≤ k)
    (hf : ∀ j, 1 ≤ j → j < k → f.coeff j = 0) :
    (∀ j, 1 ≤ j → j < k → (h * f * h⁻¹).coeff j = 0) ∧
    (h * f * h⁻¹).coeff k = f.coeff k := by
  -- Write `f = 1 + y` with `y_j = 0` for `j < k`; expand `(h * (1 + y) * h⁻¹) n`.
  let y : ℕ → R := fun j ↦ if j = 0 then 0 else f.coeff j
  have hy_low : ∀ j < k, y j = 0 := by
    intro j hj
    by_cases hj0 : j = 0
    · simp [y, hj0]
    · simp only [y, hj0, ↓reduceIte]; exact hf j (by omega) hj
  have hf_eq : ∀ j, f.coeff j = (1 : UnitSeries R).coeff j + y j := by
    intro j
    by_cases hj0 : j = 0
    · subst hj0; simp [y, f.coeff_zero]; rfl
    · simp [y, hj0, coeff_one]
  have hlin : ∀ n : ℕ, (h * f * h⁻¹).coeff n =
      (1 : UnitSeries R).coeff n +
      ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (a + 1),
        h.coeff b * y (a - b) * (h⁻¹).coeff (n - a) := by
    intro n
    have hmul_one : (h * 1 * h⁻¹).coeff n = (1 : UnitSeries R).coeff n := by simp
    rw [← hmul_one]
    change ∑ a ∈ Finset.range (n + 1), (∑ b ∈ Finset.range (a + 1), h.coeff b * f.coeff (a - b)) *
        (h⁻¹).coeff (n - a) =
      (∑ a ∈ Finset.range (n + 1),
        (∑ b ∈ Finset.range (a + 1), h.coeff b * (1 : UnitSeries R).coeff (a - b)) *
        (h⁻¹).coeff (n - a)) +
      ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (a + 1),
        h.coeff b * y (a - b) * (h⁻¹).coeff (n - a)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hf_eq (a - b), mul_add, add_mul]
  constructor
  · intro j hj1 hjk
    rw [hlin j]
    have h1j : (1 : UnitSeries R).coeff j = 0 := by
      change (if j = 0 then (1 : R) else 0) = 0; simp [show j ≠ 0 by omega]
    rw [h1j, zero_add]
    refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ ?_
    rw [Finset.mem_range] at ha hb
    rw [hy_low (a - b) (by omega), mul_zero, zero_mul]
  · rw [hlin k]
    have h1k : (1 : UnitSeries R).coeff k = 0 := by
      change (if k = 0 then (1 : R) else 0) = 0; simp [show k ≠ 0 by omega]
    rw [h1k, zero_add, Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single 0]
      · simp [h.coeff_zero, (h⁻¹).coeff_zero, y, show k ≠ 0 by omega]
      · intro b hb hb0
        rw [Finset.mem_range] at hb
        rw [hy_low (k - b) (by omega), mul_zero, zero_mul]
      · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.succ_pos k))).elim
    · intro a ha hak
      rw [Finset.mem_range] at ha
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      rw [Finset.mem_range] at hb
      rw [hy_low (a - b) (by omega), mul_zero, zero_mul]
    · intro hk'; exact (hk' (Finset.mem_range.mpr (Nat.lt_succ_self k))).elim

/-- Every unit power series group `UnitSeries (MonoidAlgebra ℤ M)` over an arbitrary monoid `M`
is bi-orderable. -/
theorem isBiOrderable_monoidAlgebra (M : Type u) [Monoid M] :
    IsBiOrderable (UnitSeries (MonoidAlgebra ℤ M)) := by
  classical
  -- Fix an arbitrary linear order on `M` via `WellOrderingRel`.
  let ordM : LinearOrder M := linearOrderOfSTO WellOrderingRel
  let : LinearOrder M := ordM
  let toF : MonoidAlgebra ℤ M ≃+ (M →₀ ℤ) := MonoidAlgebra.coeffAddEquiv
  -- Positive cone: lowest nonzero degree `k ≥ 1` has strictly positive minimum-support coefficient.
  let isPosCoeff (c : MonoidAlgebra ℤ M) : Prop :=
    ∃ hc : toF c ≠ 0, 0 < toF c ((toF c).support.min' (Finsupp.support_nonempty_iff.mpr hc))
  let P : Set (UnitSeries (MonoidAlgebra ℤ M)) :=
    {f | ∃ k : ℕ, 1 ≤ k ∧ (∀ j, 1 ≤ j → j < k → f.coeff j = 0) ∧ isPosCoeff (f.coeff k)}
  have hpos_add : ∀ c₁ c₂ : MonoidAlgebra ℤ M,
      isPosCoeff c₁ → isPosCoeff c₂ → isPosCoeff (c₁ + c₂) := by
    rintro c₁ c₂ ⟨h1, hp1⟩ ⟨h2, hp2⟩
    let m₁ := (toF c₁).support.min' (Finsupp.support_nonempty_iff.mpr h1)
    let m₂ := (toF c₂).support.min' (Finsupp.support_nonempty_iff.mpr h2)
    have hmin_lt (c : MonoidAlgebra ℤ M) (hc : toF c ≠ 0) (x : M)
        (hx : x < (toF c).support.min' (Finsupp.support_nonempty_iff.mpr hc)) : toF c x = 0 := by
      by_contra hne
      exact hx.not_ge (Finset.min'_le _ x (Finsupp.mem_support_iff.mpr hne))
    have hsum_pos : ∀ m : M, (∀ x < m, toF (c₁ + c₂) x = 0) → 0 < toF (c₁ + c₂) m →
        isPosCoeff (c₁ + c₂) := by
      intro m hzero hmpos
      have hne : toF (c₁ + c₂) ≠ 0 := fun h0 ↦ by rw [h0] at hmpos; simp at hmpos
      refine ⟨hne, ?_⟩
      have hmin_eq : (toF (c₁ + c₂)).support.min' (Finsupp.support_nonempty_iff.mpr hne) = m := by
        apply le_antisymm
        · exact Finset.min'_le _ m (Finsupp.mem_support_iff.mpr (ne_of_gt hmpos))
        · apply Finset.le_min'
          intro x hx
          by_contra hlt
          exact (Finsupp.mem_support_iff.mp hx) (hzero x (not_le.mp hlt))
      rwa [hmin_eq]
    rcases lt_trichotomy m₁ m₂ with hlt | heq | hgt
    · refine hsum_pos m₁ (fun x hx ↦ ?_) ?_
      · rw [map_add, Finsupp.add_apply, hmin_lt c₁ h1 x hx, hmin_lt c₂ h2 x (lt_trans hx hlt),
          add_zero]
      · rw [map_add, Finsupp.add_apply, hmin_lt c₂ h2 m₁ hlt, add_zero]; exact hp1
    · refine hsum_pos m₁ (fun x hx ↦ ?_) ?_
      · have hx2 : x < (toF c₂).support.min' (Finsupp.support_nonempty_iff.mpr h2) := by
          change x < m₂; rw [← heq]; exact hx
        rw [map_add, Finsupp.add_apply, hmin_lt c₁ h1 x hx, hmin_lt c₂ h2 x hx2, add_zero]
      · have h1m : 0 < toF c₁ m₁ := hp1
        have h2m : 0 < toF c₂ m₂ := hp2
        rw [heq] at h1m
        rw [map_add, Finsupp.add_apply, heq]; omega
    · refine hsum_pos m₂ (fun x hx ↦ ?_) ?_
      · rw [map_add, Finsupp.add_apply, hmin_lt c₁ h1 x (lt_trans hx hgt), hmin_lt c₂ h2 x hx,
          add_zero]
      · rw [map_add, Finsupp.add_apply, hmin_lt c₁ h1 m₂ hgt, zero_add]; exact hp2
  have hP1 : (1 : UnitSeries (MonoidAlgebra ℤ M)) ∉ P := by
    rintro ⟨k, hk, _, ⟨hne, _⟩⟩
    have h0 : (1 : UnitSeries (MonoidAlgebra ℤ M)).coeff k = 0 := by
      rw [UnitSeries.coeff_one, ite_eq_right (by omega)]
    rw [h0, map_zero] at hne
    exact hne rfl
  have hPmul : ∀ f g, f ∈ P → g ∈ P → f * g ∈ P := by
    rintro f g ⟨k, hk, hfl, hfk⟩ ⟨l, hl, hgl, hgl'⟩
    rcases lt_trichotomy k l with hkl | rfl | hlk
    · have hlow := coeff_mul_of_low hk hfl (fun j hj1 hjk ↦ hgl j hj1 (lt_trans hjk hkl))
      refine ⟨k, hk, hlow.1, ?_⟩
      rw [hlow.2, hgl k hk hkl, add_zero]; exact hfk
    · have hlow := coeff_mul_of_low hk hfl hgl
      exact ⟨k, hk, hlow.1, by rw [hlow.2]; exact hpos_add _ _ hfk hgl'⟩
    · have hlow := coeff_mul_of_low hl (fun j hj1 hjl ↦ hfl j hj1 (lt_trans hjl hlk)) hgl
      refine ⟨l, hl, hlow.1, ?_⟩
      rw [hlow.2, hfl l hl hlk, zero_add]; exact hgl'
  have hPconj : ∀ h f, f ∈ P → h * f * h⁻¹ ∈ P := by
    rintro h f ⟨k, hk, hfl, hfk⟩
    have hlow := coeff_conj_of_low (h := h) hk hfl
    exact ⟨k, hk, hlow.1, by rw [hlow.2]; exact hfk⟩
  have hPtri : ∀ f, f ≠ 1 → f ∈ P ∨ f⁻¹ ∈ P := by
    intro f hne
    have hex : ∃ n : ℕ, 1 ≤ n ∧ f.coeff n ≠ 0 := by
      by_contra hno; push Not at hno
      apply hne; apply UnitSeries.ext; funext n
      by_cases hn0 : n = 0
      · subst hn0; exact f.coeff_zero
      · rw [UnitSeries.coeff_one, ite_eq_right hn0]; exact hno n (by omega)
    let k : ℕ := Nat.find hex
    have hk_spec := Nat.find_spec hex
    have hfk_ne : toF (f.coeff k) ≠ 0 := fun h0 ↦
      hk_spec.2 (toF.injective (h0.trans (map_zero toF).symm))
    have hfl : ∀ j, 1 ≤ j → j < k → f.coeff j = 0 := fun j hj1 hjk ↦
      by_contra fun hne0 ↦ Nat.find_min hex hjk ⟨hj1, hne0⟩
    have hval_ne : toF (f.coeff k) ((toF (f.coeff k)).support.min'
        (Finsupp.support_nonempty_iff.mpr hfk_ne)) ≠ 0 :=
      Finsupp.mem_support_iff.mp (Finset.min'_mem _ _)
    rcases lt_or_gt_of_ne hval_ne with hneg | hpos
    · right
      -- Show `(f⁻¹).coeff j = 0` for `1 ≤ j < k` and `(f⁻¹).coeff k = -f.coeff k`.
      have hinv_low : ∀ j, 1 ≤ j → j < k → (f⁻¹).coeff j = 0 := by
        intro j
        induction j using Nat.strong_induction_on with
        | h j ih =>
          intro hj1 hjk
          have hlow := coeff_mul_of_low hj1 (fun r hr1 hrj ↦ hfl r hr1 (lt_trans hrj hjk))
            (fun r hr1 hrj ↦ ih r hrj hr1 (lt_trans hrj hjk))
          have h1j : (f * f⁻¹).coeff j = 0 := by
            rw [mul_inv_cancel, UnitSeries.coeff_one, ite_eq_right (by omega)]
          rw [hlow.2, hfl j hj1 hjk, zero_add] at h1j
          exact h1j
      have hlow := coeff_mul_of_low hk_spec.1 hfl hinv_low
      have h1k : (f * f⁻¹).coeff k = 0 := by
        rw [mul_inv_cancel, UnitSeries.coeff_one, ite_eq_right (by omega)]
      rw [hlow.2] at h1k
      have hinv_k : (f⁻¹).coeff k = -f.coeff k := eq_neg_of_add_eq_zero_right h1k
      refine ⟨k, hk_spec.1, hinv_low, ?_⟩
      have hne_inv : toF ((f⁻¹).coeff k) ≠ 0 := by
        rw [hinv_k, map_neg]; exact neg_ne_zero.mpr hfk_ne
      refine ⟨hne_inv, ?_⟩
      have hsupp : (toF ((f⁻¹).coeff k)).support = (toF (f.coeff k)).support := by
        rw [hinv_k, map_neg, Finsupp.support_neg]
      have hmin_eq : (toF ((f⁻¹).coeff k)).support.min' (Finsupp.support_nonempty_iff.mpr hne_inv) =
          (toF (f.coeff k)).support.min' (Finsupp.support_nonempty_iff.mpr hfk_ne) := by
        congr 1
      rw [hmin_eq, hinv_k, map_neg, Finsupp.neg_apply]
      omega
    · left; exact ⟨k, hk_spec.1, hfl, ⟨hfk_ne, hpos⟩⟩
  obtain ⟨ord, hL, hR, _⟩ := biOrderOfPosCone P hP1 hPmul hPconj hPtri
  exact ⟨ord, hL, hR⟩

end UnitSeries

/-- Elementary Magnus generator `1 + X · [v]` in `UnitSeries (MonoidAlgebra ℤ (TraceMonoid Γ))`. -/
noncomputable def magnusGen {V : Type u} (Γ : SimpleGraph V) (v : V) :
    UnitSeries (MonoidAlgebra ℤ (TraceMonoid Γ)) :=
  ⟨fun n ↦ match n with
    | 0 => 1
    | 1 => MonoidAlgebra.single (traceOf Γ v) 1
    | _ + 2 => 0, rfl⟩

/-- Explicit integer binomial-type coefficient for `(1 + X)^e` (`e : ℤ`, `d : ℕ`). -/
def magnusBinom (e : ℤ) : ℕ → ℤ
  | 0 => 1
  | d + 1 => if 0 ≤ e then (Nat.choose e.toNat (d + 1) : ℤ)
      else (-1 : ℤ) ^ (d + 1) * (Nat.choose ((-e).toNat + d) (d + 1) : ℤ)

private lemma magnusBinom_one (e : ℤ) : magnusBinom e 1 = e := by
  dsimp only [magnusBinom]
  split_ifs with h
  · simp [Int.toNat_of_nonneg h]
  · have hpos : 0 ≤ -e := by omega
    simp [Int.toNat_of_nonneg hpos]

private lemma magnusGen_zpow_coeff {V : Type u} (Γ : SimpleGraph V) (v : V) (e : ℤ) (d : ℕ) :
    (magnusGen Γ v ^ e).coeff d =
      MonoidAlgebra.single (traceOf Γ v ^ d) (magnusBinom e d) := by
  -- Any single-variable series `n ↦ single (t^n) (c n)` multiplies via scalar Cauchy product.
  have hsingle_mul (c₁ c₂ : ℕ → ℤ) (n : ℕ) :
      ∑ i ∈ Finset.range (n + 1),
        MonoidAlgebra.single (traceOf Γ v ^ i) (c₁ i) *
          MonoidAlgebra.single (traceOf Γ v ^ (n - i)) (c₂ (n - i)) =
      MonoidAlgebra.single (traceOf Γ v ^ n)
        (∑ i ∈ Finset.range (n + 1), c₁ i * c₂ (n - i)) := by
    let φ : ℤ →+ MonoidAlgebra ℤ (TraceMonoid Γ) :=
      ⟨⟨MonoidAlgebra.single (traceOf Γ v ^ n), MonoidAlgebra.single_zero _⟩,
        fun a b ↦ MonoidAlgebra.single_add _ a b⟩
    change _ = φ _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [MonoidAlgebra.single_mul_single, ← pow_add, show i + (n - i) = n by omega]
    rfl
  -- Prove for `e ≥ 0` by induction on `k : ℕ`.
  have hnat : ∀ k : ℕ, ∀ d : ℕ,
      (magnusGen Γ v ^ k).coeff d =
        MonoidAlgebra.single (traceOf Γ v ^ d) (Nat.choose k d : ℤ) := by
    intro k
    induction k with
    | zero =>
      intro d; cases d with
      | zero =>
        rw [pow_zero, UnitSeries.coeff_one, ite_eq_left rfl, pow_zero, Nat.choose_self]
        exact MonoidAlgebra.one_def
      | succ d =>
        rw [pow_zero, UnitSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero d),
          Nat.choose_zero_succ, Nat.cast_zero, MonoidAlgebra.single_zero]
    | succ k ih =>
      intro d
      rw [pow_succ, UnitSeries.coeff_mul]
      cases d with
      | zero =>
        rw [Finset.sum_range_one, Nat.sub_zero, UnitSeries.coeff_zero, UnitSeries.coeff_zero,
          mul_one, pow_zero, Nat.choose_zero_right]
        exact MonoidAlgebra.one_def
      | succ d =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hrest : ∑ i ∈ Finset.range d,
            (magnusGen Γ v ^ k).coeff i * (magnusGen Γ v).coeff (d + 1 - i) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          have hge2 : ∃ m, d + 1 - i = m + 2 := ⟨d - 1 - i, by omega⟩
          rcases hge2 with ⟨m, hm⟩
          rw [hm]; simp [magnusGen]
        rw [hrest, zero_add, show d + 1 - d = 1 by omega, Nat.sub_self, ih d, ih (d + 1)]
        change MonoidAlgebra.single (traceOf Γ v ^ d) (Nat.choose k d : ℤ) *
            MonoidAlgebra.single (traceOf Γ v) 1 +
            MonoidAlgebra.single (traceOf Γ v ^ (d + 1)) (Nat.choose k (d + 1) : ℤ) * 1 = _
        rw [mul_one, MonoidAlgebra.single_mul_single, ← pow_succ, mul_one,
          ← MonoidAlgebra.single_add, Nat.choose_succ_succ, Nat.cast_add]
  -- Prove `(magnusGen Γ v)⁻¹` has coefficient `(-1)^d * single (t^d) 1`.
  have hinv1 : ∀ d : ℕ, ((magnusGen Γ v)⁻¹).coeff d =
      MonoidAlgebra.single (traceOf Γ v ^ d) ((-1 : ℤ) ^ d) := by
    let g : UnitSeries (MonoidAlgebra ℤ (TraceMonoid Γ)) :=
      ⟨fun d ↦ MonoidAlgebra.single (traceOf Γ v ^ d) ((-1 : ℤ) ^ d), by
        rw [pow_zero, pow_zero]; exact MonoidAlgebra.one_def.symm⟩
    have hmg : magnusGen Γ v * g = 1 := by
      apply UnitSeries.ext
      funext n
      cases n with
      | zero => simp [UnitSeries.coeff_zero]
      | succ n =>
        rw [UnitSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n), UnitSeries.coeff_mul]
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have htail : ∑ x ∈ Finset.range n,
            (magnusGen Γ v).coeff (x + 2) * g.coeff (n + 1 - (x + 2)) = 0 :=
          Finset.sum_eq_zero fun x _ ↦ by simp [magnusGen]
        rw [htail, zero_add, Nat.sub_zero, show n + 1 - 1 = n by omega]
        change MonoidAlgebra.single (traceOf Γ v) 1 *
            MonoidAlgebra.single (traceOf Γ v ^ n) ((-1 : ℤ) ^ n) +
            1 * MonoidAlgebra.single (traceOf Γ v ^ (n + 1)) ((-1 : ℤ) ^ (n + 1)) = 0
        rw [one_mul, MonoidAlgebra.single_mul_single, ← pow_succ', one_mul,
          ← MonoidAlgebra.single_add]
        have : (-1 : ℤ) ^ n + (-1 : ℤ) ^ (n + 1) = 0 := by rw [pow_succ]; ring
        rw [this, MonoidAlgebra.single_zero]
    have heq : (magnusGen Γ v)⁻¹ = g := by
      calc (magnusGen Γ v)⁻¹ = (magnusGen Γ v)⁻¹ * (magnusGen Γ v * g) := by rw [hmg, mul_one]
        _ = g := by rw [← mul_assoc, inv_mul_cancel, one_mul]
    intro d; rw [heq]
  -- Prove for `e = -(k + 1) < 0` by induction on `k : ℕ`.
  have hneg : ∀ k : ℕ, ∀ d : ℕ,
      ((magnusGen Γ v)⁻¹ ^ (k + 1)).coeff d =
        MonoidAlgebra.single (traceOf Γ v ^ d)
          ((-1 : ℤ) ^ d * (Nat.choose (k + d) d : ℤ)) := by
    intro k
    induction k with
    | zero =>
      intro d; rw [pow_one, hinv1 d]; simp
    | succ k ih =>
      intro d
      rw [pow_succ, UnitSeries.coeff_mul]
      have hsum : ∑ i ∈ Finset.range (d + 1),
          ((magnusGen Γ v)⁻¹ ^ (k + 1)).coeff i * ((magnusGen Γ v)⁻¹).coeff (d - i) =
          MonoidAlgebra.single (traceOf Γ v ^ d)
            (∑ i ∈ Finset.range (d + 1),
              ((-1 : ℤ) ^ i * (Nat.choose (k + i) i : ℤ)) * (-1 : ℤ) ^ (d - i)) := by
        rw [Finset.sum_congr rfl fun i _ ↦ by rw [ih i, hinv1 (d - i)]]
        exact hsingle_mul (fun i ↦ (-1 : ℤ) ^ i * (Nat.choose (k + i) i : ℤ))
          (fun j ↦ (-1 : ℤ) ^ j) d
      rw [hsum]
      congr 1
      -- Hockey-stick identity `∑_{i=0}^d C(k + i, i) = C(k + 1 + d, d)`!
      have hpow_m1 : ∀ i ∈ Finset.range (d + 1),
          ((-1 : ℤ) ^ i * (Nat.choose (k + i) i : ℤ)) * (-1 : ℤ) ^ (d - i) =
          (-1 : ℤ) ^ d * (Nat.choose (k + i) i : ℤ) := by
        intro i hi
        rw [Finset.mem_range] at hi
        rw [mul_right_comm, ← pow_add, show i + (d - i) = d by omega, mul_comm]
      rw [Finset.sum_congr rfl hpow_m1, ← Finset.mul_sum]
      congr 1
      have hstick : ∀ m : ℕ, ∑ i ∈ Finset.range (m + 1), Nat.choose (k + i) i =
          Nat.choose (k + 1 + m) m := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, ihm,
            show k + 1 + (m + 1) = (k + 1 + m) + 1 by omega,
            show k + (m + 1) = k + 1 + m by omega,
            Nat.choose_succ_succ, add_comm]
      exact_mod_cast hstick d
  -- Combine `e ≥ 0` and `e < 0`.
  cases d with
  | zero =>
    rw [UnitSeries.coeff_zero, pow_zero]
    exact MonoidAlgebra.one_def
  | succ d =>
    by_cases he : 0 ≤ e
    · lift e to ℕ using he
      rw [zpow_natCast, hnat e (d + 1)]
      simp [magnusBinom]
    · have hpos : 0 < -e := by omega
      obtain ⟨k, hk⟩ : ∃ k : ℕ, -e = (k + 1 : ℕ) := ⟨(-e).toNat - 1, by omega⟩
      have he_eq : e = -((k + 1 : ℕ) : ℤ) := by omega
      have hneg_lt : ¬ (0 : ℤ) ≤ -((k + 1 : ℕ) : ℤ) := by omega
      rw [he_eq, zpow_neg, zpow_natCast, ← inv_pow, hneg k (d + 1)]
      simp only [magnusBinom, hneg_lt, ↓reduceIte, neg_neg, Int.toNat_natCast]
      congr 1
      have hch : k + (d + 1) = k + 1 + d := by omega
      rw [hch]

/-- The Magnus group homomorphism `RAAG Γ →* UnitSeries (MonoidAlgebra ℤ (TraceMonoid Γ))`. -/
noncomputable def magnusHom {V : Type u} (Γ : SimpleGraph V) :
    RAAG Γ →* UnitSeries (MonoidAlgebra ℤ (TraceMonoid Γ)) :=
  PresentedGroup.toGroup (f := magnusGen Γ) (by
    rintro _ ⟨u, v, huv, rfl⟩
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    have hcomm : magnusGen Γ u * magnusGen Γ v = magnusGen Γ v * magnusGen Γ u := by
      apply UnitSeries.ext
      funext n
      cases n with
      | zero => simp [UnitSeries.coeff_zero]
      | succ n =>
        cases n with
        | zero =>
          rw [UnitSeries.coeff_mul, UnitSeries.coeff_mul]
          simp [Finset.sum_range_succ, magnusGen, add_comm]
        | succ n =>
          cases n with
          | zero =>
            rw [UnitSeries.coeff_mul, UnitSeries.coeff_mul]
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
              Nat.sub_self, Nat.sub_zero, show (1 : ℕ) + 1 - 1 = 1 by rfl,
              show (1 : ℕ) + 1 = 2 by rfl, magnusGen, mul_zero, zero_mul, add_zero]
            rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
              traceOf_comm huv]
          | succ n =>
            rw [UnitSeries.coeff_mul, UnitSeries.coeff_mul]
            have hzero (a b : V) : ∑ i ∈ Finset.range (n + 4),
                (magnusGen Γ a).coeff i * (magnusGen Γ b).coeff (n + 3 - i) = 0 := by
              refine Finset.sum_eq_zero fun i hi ↦ ?_
              rw [Finset.mem_range] at hi
              by_cases hi2 : i ≤ 1
              · have hge2 : ∃ m, n + 3 - i = m + 2 := ⟨n + 1 - i, by omega⟩
                rcases hge2 with ⟨m, hm⟩
                rw [hm]; simp [magnusGen]
              · have hge2 : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
                rcases hge2 with ⟨m, hm⟩
                rw [hm]; simp [magnusGen]
            rw [hzero u v, hzero v u]
    rw [hcomm]; group)

/-- Evaluation of a syllable list `List (V × ℤ)` inside `RAAG Γ`. -/
def evalSyl {V : Type u} (Γ : SimpleGraph V) : List (V × ℤ) → RAAG Γ
  | [] => 1
  | (v, e) :: rest => PresentedGroup.of v ^ e * evalSyl Γ rest

private lemma evalSyl_append {V : Type u} (Γ : SimpleGraph V) (L₁ L₂ : List (V × ℤ)) :
    evalSyl Γ (L₁ ++ L₂) = evalSyl Γ L₁ * evalSyl Γ L₂ := by
  induction L₁ with
  | nil => simp [evalSyl]
  | cons p rest ih =>
    rcases p with ⟨v, e⟩
    simp [evalSyl, ih, mul_assoc]

private lemma raag_of_comm {V : Type u} {Γ : SimpleGraph V} {u v : V} (h : Γ.Adj u v) :
    (PresentedGroup.of u : RAAG Γ) * PresentedGroup.of v =
      PresentedGroup.of v * PresentedGroup.of u := by
  have hrel : PresentedGroup.mk (raagRels Γ)
      (FreeGroup.of u * FreeGroup.of v * (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹) = 1 :=
    QuotientGroup.eq_one_iff _ |>.mpr (Subgroup.subset_normalClosure ⟨u, v, h, rfl⟩)
  simp only [map_mul, map_inv] at hrel
  have : (PresentedGroup.of u : RAAG Γ) * PresentedGroup.of v *
      (PresentedGroup.of u)⁻¹ * (PresentedGroup.of v)⁻¹ = 1 := hrel
  calc (PresentedGroup.of u : RAAG Γ) * PresentedGroup.of v
      = ((PresentedGroup.of u : RAAG Γ) * PresentedGroup.of v *
          (PresentedGroup.of u)⁻¹ * (PresentedGroup.of v)⁻¹) *
          (PresentedGroup.of v * PresentedGroup.of u) := by group
    _ = PresentedGroup.of v * PresentedGroup.of u := by rw [this, one_mul]

/-- Every element of `RAAG Γ` is represented by a list of nonzero-exponent syllables. -/
private lemma exists_evalSyl {V : Type u} (Γ : SimpleGraph V) (g : RAAG Γ) :
    ∃ L : List (V × ℤ), (∀ p ∈ L, p.2 ≠ 0) ∧ evalSyl Γ L = g := by
  have hsurj : Function.Surjective (PresentedGroup.mk (raagRels Γ)) :=
    QuotientGroup.mk'_surjective _
  obtain ⟨w, rfl⟩ := hsurj g
  refine FreeGroup.induction_on w ⟨[], by simp, by simp [evalSyl]⟩
    (fun v ↦ ⟨[(v, 1)], by simp, by simp [evalSyl]; rfl⟩)
    (fun v _ ↦ ⟨[(v, -1)], by simp, by simp [evalSyl]; rfl⟩) ?_
  rintro x y ⟨L₁, hL₁, he₁⟩ ⟨L₂, hL₂, he₂⟩
  refine ⟨L₁ ++ L₂, fun p hp ↦ (List.mem_append.mp hp).elim (hL₁ p) (hL₂ p), ?_⟩
  rw [evalSyl_append, he₁, he₂, map_mul]

/-- Product of the `r`-th coefficient of a product of `UnitSeries` expanded over `d : Fin r → ℕ`
with `∑ i, d i = r`, specialized to `magnusGen`. -/
private lemma magnus_evalSyl_coeff {V : Type u} (Γ : SimpleGraph V) (L : List (V × ℤ)) (n : ℕ) :
    (magnusHom Γ (evalSyl Γ L)).coeff n =
      ∑ d ∈ (Fintype.piFinset fun _ : Fin L.length ↦ Finset.range (n + 1)).filter
          (fun d ↦ ∑ i : Fin L.length, d i = n),
        MonoidAlgebra.single
          ((List.ofFn fun i : Fin L.length ↦ traceOf Γ (L.get i).1 ^ d i).prod)
          (∏ i : Fin L.length, magnusBinom (L.get i).2 (d i)) := by
  induction L generalizing n with
  | nil =>
    simp only [evalSyl, map_one, List.length_nil]
    cases n with
    | zero =>
      simp only [UnitSeries.coeff_zero, List.ofFn_zero, List.prod_nil]
      have hcard : (Fintype.piFinset fun _ : Fin 0 ↦ Finset.range 1) = {Fin.elim0} := by
        ext f
        simp only [Fintype.mem_piFinset, Finset.mem_singleton]
        exact ⟨fun _ ↦ Subsingleton.elim _ _, fun _ i ↦ i.elim0⟩
      rw [hcard, Finset.filter_true_of_mem (by simp), Finset.sum_singleton]
      simp [MonoidAlgebra.one_def]
    | succ n =>
      have hemp : ((Fintype.piFinset fun _ : Fin 0 ↦ Finset.range (n + 2)).filter
          (fun d ↦ ∑ i : Fin 0, d i = n + 1)) = ∅ := by
        ext f; simp
      rw [hemp, Finset.sum_empty, UnitSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n)]
  | cons p rest ih =>
    rcases p with ⟨v, e⟩
    simp only [evalSyl, map_mul, map_zpow, List.length_cons]
    have hgen : magnusHom Γ (PresentedGroup.of v) = magnusGen Γ v :=
      PresentedGroup.toGroup.of _
    rw [hgen, UnitSeries.coeff_mul]
    simp_rw [magnusGen_zpow_coeff, ih]
    simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij
      (fun (q : Σ _ : ℕ, Fin rest.length → ℕ) _ ↦ Fin.cons q.1 q.2) ?_ ?_ ?_ ?_
    · rintro ⟨k, d⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
        Fintype.mem_piFinset] at hq ⊢
      refine ⟨fun i ↦ Fin.cases (by simpa using hq.1)
        (fun j ↦ by simp only [Fin.cons_succ]; have := hq.2.1 j; omega) i, ?_⟩
      rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hq.2.2]; omega
    · rintro ⟨k₁, d₁⟩ _ ⟨k₂, d₂⟩ _ heq
      have hk : k₁ = k₂ := by simpa using congrFun heq 0
      have hd : d₁ = d₂ := by
        funext j; simpa using congrFun heq j.succ
      subst hk; subst hd; rfl
    · intro f hf
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hf
      refine ⟨⟨f 0, fun j ↦ f j.succ⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Fintype.mem_piFinset]
        have hsum : f 0 + ∑ j : Fin rest.length, f j.succ = n := by
          simpa [Fin.sum_univ_succ] using hf.2
        refine ⟨hf.1 0, ⟨fun j ↦ by
          have := Finset.single_le_sum (fun x _ ↦ Nat.zero_le (f x.succ)) (Finset.mem_univ j)
          omega, by omega⟩⟩
      · dsimp only; funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
    · rintro ⟨k, d⟩ _
      simp only [List.length_cons, List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ,
        List.get_eq_getElem, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
        List.getElem_cons_succ, Fin.cons_zero, Fin.cons_succ]

/-- In `FreeMonoid Bool` (i.e. `List Bool`), counting `false`s strictly between the `k`-th and
`(k + 1)`-st occurrence of `true`: helper predicate `HasAdjTruesAt k w` saying the `k`-th and
`(k + 1)`-st `true` in `w : List Bool` are adjacent (no `false` between them). -/
private def countBeforeTrue (k : ℕ) : List Bool → ℕ
  | [] => 0
  | true :: rest => if k = 0 then 0 else countBeforeTrue (k - 1) rest
  | false :: rest => 1 + countBeforeTrue k rest

private lemma countBeforeTrue_append_true (w₁ w₂ : List Bool) (k : ℕ)
    (hk : k < w₁.count true) :
    countBeforeTrue k (w₁ ++ w₂) = countBeforeTrue k w₁ := by
  induction w₁ generalizing k with
  | nil => simp at hk
  | cons b rest ih =>
    cases b
    · simp only [List.cons_append, countBeforeTrue]
      rw [ih k (by simpa using hk)]
    · simp only [List.cons_append, countBeforeTrue]
      by_cases hk0 : k = 0
      · simp [hk0]
      · simp only [hk0, ↓reduceIte]
        have hlt : k - 1 < rest.count true := by simp at hk; omega
        exact ih (k - 1) hlt

private lemma countBeforeTrue_append_right (w₁ w₂ : List Bool) (k : ℕ)
    (hk : w₁.count true ≤ k) :
    countBeforeTrue k (w₁ ++ w₂) = w₁.count false + countBeforeTrue (k - w₁.count true) w₂ := by
  induction w₁ generalizing k with
  | nil => simp
  | cons b rest ih =>
    cases b
    · simp only [List.cons_append, countBeforeTrue, List.count_cons_self, List.count_cons_of_ne
        (by decide : (false : Bool) ≠ true)] at hk ⊢
      rw [ih k hk]; omega
    · simp only [List.cons_append, countBeforeTrue, List.count_cons_self, List.count_cons_of_ne
        (by decide : (true : Bool) ≠ false)] at hk ⊢
      have hk0 : k ≠ 0 := by omega
      simp only [hk0, ↓reduceIte]
      rw [ih (k - 1) (by omega), show k - 1 - rest.count true = k - (rest.count true + 1) by omega]

/-- Key combinatorial lemma: for a minimal-syllable-length representation `L` of `g : RAAG Γ`,
the ONLY tuple `d : Fin L.length → ℕ` with `∑ d i = L.length` producing the same trace as `L` is
the all-ones tuple `d = fun _ ↦ 1`. -/
private lemma unique_ones_of_minimal_syl {V : Type u} (Γ : SimpleGraph V) (L : List (V × ℤ))
    (hLnz : ∀ p ∈ L, p.2 ≠ 0)
    (hmin : ∀ L' : List (V × ℤ), (∀ p ∈ L', p.2 ≠ 0) → evalSyl Γ L' = evalSyl Γ L →
      L.length ≤ L'.length)
    (d : Fin L.length → ℕ) (hsum : ∑ i : Fin L.length, d i = L.length)
    (htrace : (List.ofFn fun i : Fin L.length ↦ traceOf Γ (L.get i).1 ^ d i).prod =
      (List.ofFn fun i : Fin L.length ↦ traceOf Γ (L.get i).1).prod) :
    ∀ i : Fin L.length, d i = 1 := by
  classical
  by_contra hnot
  push Not at hnot
  -- Since `∑ d i = L.length` and not all `d i = 1`, some index `i₀` has `2 ≤ d i₀`.
  have hex2 : ∃ i₀ : Fin L.length, 2 ≤ d i₀ := by
    by_contra hle1; push Not at hle1
    have hlt_ex : ∃ j : Fin L.length, d j = 0 := by
      obtain ⟨j, hj⟩ := hnot
      exact ⟨j, by have := hle1 j; omega⟩
    obtain ⟨j₀, hj₀⟩ := hlt_ex
    have hsum_lt : ∑ i : Fin L.length, d i < L.length := by
      have hle : ∑ i : Fin L.length, d i ≤ ∑ i : Fin L.length, (if i = j₀ then 0 else 1) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        split_ifs with hi
        · subst hi; exact le_of_eq hj₀
        · have := hle1 i; omega
      have hcard : ∑ i : Fin L.length, (if i = j₀ then 0 else 1) = L.length - 1 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul,
          mul_one]
        have hfilt : (Finset.univ.filter fun i : Fin L.length ↦ ¬ i = j₀) =
            Finset.univ.erase j₀ := by ext i; simp [eq_comm]
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin]
      have hpos : 0 < L.length := j₀.pos
      omega
    omega
  obtain ⟨i₀, hi₀⟩ := hex2
  let a : V := (L.get i₀).1
  -- Count `a` before `i₀` under `d`: `k = ∑_{j < i₀} (if L[j].1 = a then d j else 0)`.
  let k : ℕ := ∑ j : Fin L.length, if j < i₀ ∧ (L.get j).1 = a then d j else 0
  -- Total count of `a` in `L` equals total count under `d` (via `traceCount Γ a`), `≥ k + 2`.
  have hcount_eq : ∀ (f : Fin L.length → ℕ),
      (traceCount Γ a (List.ofFn fun i : Fin L.length ↦ traceOf Γ (L.get i).1 ^ f i).prod).toAdd =
        ∑ i : Fin L.length, if (L.get i).1 = a then f i else 0 := by
    intro f
    rw [map_list_prod]
    have hmap : ∀ (m : ℕ) (g : Fin m → ℕ) (v : Fin m → V),
        ((List.ofFn fun i : Fin m ↦ traceCount Γ a (traceOf Γ (v i) ^ g i)).prod).toAdd =
          ∑ i : Fin m, if v i = a then g i else 0 := by
      intro m
      induction m with
      | zero => intro _ _; simp
      | succ m ihm =>
        intro g v
        rw [List.ofFn_succ, List.prod_cons, toAdd_mul, Fin.sum_univ_succ, ihm]
        congr 1
        rw [map_pow, toAdd_pow, smul_eq_mul]
        have htc : traceCount Γ a (traceOf Γ (v 0)) =
            if v 0 = a then Multiplicative.ofAdd 1 else 1 := by
          dsimp only [traceCount, traceOf]
          change FreeMonoid.lift (fun x ↦ if x = a then Multiplicative.ofAdd 1 else 1)
            (FreeMonoid.of (v 0)) = _
          rw [FreeMonoid.lift_eval_of]
        rw [htc]
        split_ifs <;> simp
    rw [List.map_ofFn]
    exact hmap L.length f (fun i ↦ (L.get i).1)
  have hcnt := congrArg (fun t ↦ (traceCount Γ a t).toAdd) htrace
  have hcntL : (∑ i : Fin L.length, if (L.get i).1 = a then (1 : ℕ) else 0) =
      ∑ i : Fin L.length, if (L.get i).1 = a then d i else 0 := by
    have h1 := hcount_eq (fun _ ↦ 1)
    have h2 := hcount_eq d
    simp only [pow_one] at h1
    omega
  have hk2_le : k + 2 ≤ ∑ i : Fin L.length, if (L.get i).1 = a then (1 : ℕ) else 0 := by
    rw [hcntL]
    have hle : k + d i₀ ≤ ∑ i : Fin L.length, if (L.get i).1 = a then d i else 0 := by
      have hsplit : ∑ i : Fin L.length, (if i ≤ i₀ ∧ (L.get i).1 = a then d i else 0) ≤
          ∑ i : Fin L.length, if (L.get i).1 = a then d i else 0 :=
        Finset.sum_le_sum fun i _ ↦ by
          split_ifs with h1 h2
          · exact le_rfl
          · exact (h2 h1.2).elim
          · exact Nat.zero_le _
          · exact le_rfl
      have heq : ∑ i : Fin L.length, (if i ≤ i₀ ∧ (L.get i).1 = a then d i else 0) =
          k + d i₀ := by
        dsimp only [k]
        have : ∀ i : Fin L.length, (if i ≤ i₀ ∧ (L.get i).1 = a then d i else 0) =
            (if i < i₀ ∧ (L.get i).1 = a then d i else 0) + (if i = i₀ then d i₀ else 0) := by
          intro i
          by_cases he : i = i₀
          · subst he; simp [a]
          · simp only [he, ↓reduceIte, add_zero, le_iff_lt_or_eq, or_false]
        simp_rw [this, Finset.sum_add_distrib]
        simp
      omega
    omega
  -- Find the `k`-th and `(k + 1)`-st indices `p < q` of `a` in `L`.
  let prefixA (m : ℕ) : ℕ := ∑ i : Fin L.length, if i.val < m ∧ (L.get i).1 = a then 1 else 0
  have hpref0 : prefixA 0 = 0 := by simp [prefixA]
  have hpref_end : prefixA L.length = ∑ i : Fin L.length, if (L.get i).1 = a then 1 else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
  have hpref_step : ∀ m (hm : m < L.length),
      prefixA (m + 1) = prefixA m + if (L.get ⟨m, hm⟩).1 = a then 1 else 0 := by
    intro m hm
    dsimp only [prefixA]
    have hsplit : ∀ i : Fin L.length,
        (if i.val < m + 1 ∧ (L.get i).1 = a then (1 : ℕ) else 0) =
        (if i.val < m ∧ (L.get i).1 = a then 1 else 0) +
        (if i = ⟨m, hm⟩ then (if (L.get ⟨m, hm⟩).1 = a then 1 else 0) else 0) := by
      intro i
      by_cases he : i = ⟨m, hm⟩
      · subst he; simp
      · have hne : i.val ≠ m := fun h ↦ he (Fin.ext h)
        have hiff : i.val < m + 1 ↔ i.val < m := by omega
        simp [he, hiff]
    simp_rw [hsplit, Finset.sum_add_distrib]
    simp
  have hex_idx : ∀ t : ℕ, t < prefixA L.length →
      ∃ idx : Fin L.length, (L.get idx).1 = a ∧ prefixA idx.val = t := by
    intro t ht
    have hex_ge : ∃ m : ℕ, t + 1 ≤ prefixA m := ⟨L.length, by omega⟩
    let m := Nat.find hex_ge
    have hm_ge : t + 1 ≤ prefixA m := Nat.find_spec hex_ge
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      have hge0 : t + 1 ≤ prefixA 0 := hm0 ▸ hm_ge
      rw [hpref0] at hge0; omega
    have hm_lt : m - 1 < L.length := by
      by_contra hge
      have hmin := Nat.find_min' hex_ge (show t + 1 ≤ prefixA L.length by omega)
      omega
    have hprev : prefixA (m - 1) < t + 1 :=
      Nat.lt_of_not_ge (Nat.find_min hex_ge (by omega : m - 1 < m))
    have hstep := hpref_step (m - 1) hm_lt
    rw [Nat.sub_add_cancel hm_pos] at hstep
    have ha_eq : (L.get ⟨m - 1, hm_lt⟩).1 = a := by
      by_contra hne; simp only [hne, ↓reduceIte, add_zero] at hstep; omega
    simp only [ha_eq, ↓reduceIte] at hstep
    exact ⟨⟨m - 1, hm_lt⟩, ha_eq, by change prefixA (m - 1) = t; omega⟩
  obtain ⟨p, hp_a, hp_pref⟩ := hex_idx k (by rw [hpref_end]; omega)
  obtain ⟨q, hq_a, hq_pref⟩ := hex_idx (k + 1) (by rw [hpref_end]; omega)
  have hprefix_mono : ∀ m₁ m₂ : ℕ, m₁ ≤ m₂ → prefixA m₁ ≤ prefixA m₂ := by
    intro m₁ m₂ hle
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact (h2 ⟨by omega, h1.2⟩).elim
    · exact Nat.zero_le _
    · exact le_rfl
  have hpq : p < q := by
    by_contra hge
    have hmono := hprefix_mono q.val p.val (by omega)
    omega
  have hno_a_between : ∀ j : Fin L.length, p < j → j < q → (L.get j).1 ≠ a := by
    intro j hpj hjq hja
    have h1 := hprefix_mono (p.val + 1) j.val (by change p.val < j.val at hpj; omega)
    have h2 := hprefix_mono (j.val + 1) q.val (by change j.val < q.val at hjq; omega)
    rw [hpref_step p.val p.isLt] at h1; simp only [hp_a, ↓reduceIte] at h1
    rw [hpref_step j.val j.isLt] at h2; simp only [hja, ↓reduceIte] at h2
    omega
  -- Show EVERY letter `b = (L.get j).1` with `p < j < q` commutes with `a` (`Γ.Adj a b`)!
  have hadj_between : ∀ j : Fin L.length, p < j → j < q → Γ.Adj a (L.get j).1 := by
    intro j hpj hjq
    let b : V := (L.get j).1
    have hba : a ≠ b := (hno_a_between j hpj hjq).symm
    by_contra hnadj
    -- Apply `traceProj2 Γ a b hba hnadj` to `htrace` and compare `countBeforeTrue` at `k, k + 1`.
    let π := traceProj2 Γ a b hba hnadj
    have hproj_eq := congrArg (fun t ↦ FreeMonoid.toList (π t)) htrace
    -- Expand `FreeMonoid.toList (π (List.ofFn f).prod)` as `List.flatMap` over `finRange`.
    have hproj_prod (f : Fin L.length → ℕ) :
        FreeMonoid.toList (π (List.ofFn fun i : Fin L.length ↦ traceOf Γ (L.get i).1 ^ f i).prod) =
        (List.finRange L.length).flatMap fun i ↦
          if (L.get i).1 = a then List.replicate (f i) true
          else if (L.get i).1 = b then List.replicate (f i) false
          else [] := by
      have haux : ∀ (m : ℕ) (g : Fin m → ℕ) (v : Fin m → V),
          FreeMonoid.toList (π (List.ofFn fun i : Fin m ↦ traceOf Γ (v i) ^ g i).prod) =
          (List.finRange m).flatMap fun i ↦
            if v i = a then List.replicate (g i) true
            else if v i = b then List.replicate (g i) false
            else [] := by
        intro m
        induction m with
        | zero => intro _ _; rfl
        | succ m ihm =>
          intro g v
          rw [List.ofFn_succ, List.prod_cons, map_mul, List.finRange_succ, List.flatMap_cons,
            List.flatMap_map]
          change FreeMonoid.toList (π (traceOf Γ (v 0) ^ g 0)) ++
              FreeMonoid.toList
                (π (List.ofFn fun i : Fin m ↦ traceOf Γ (v i.succ) ^ g i.succ).prod) = _
          rw [ihm]
          congr 1
          rw [map_pow]
          have hpow_list (c : Bool) (r : ℕ) :
              FreeMonoid.toList ((FreeMonoid.of c : FreeMonoid Bool) ^ r) = List.replicate r c := by
            induction r with
            | zero => rfl
            | succ r ihr =>
              rw [pow_succ']
              change [c] ++ FreeMonoid.toList ((FreeMonoid.of c : FreeMonoid Bool) ^ r) = _
              rw [ihr]; rfl
          have hπ_of : π (traceOf Γ (v 0)) =
              if v 0 = a then FreeMonoid.of true
              else if v 0 = b then FreeMonoid.of false else 1 := by
            dsimp only [π, traceProj2, traceOf]
            change FreeMonoid.lift (fun x ↦ if x = a then FreeMonoid.of true
              else if x = b then FreeMonoid.of false else 1) (FreeMonoid.of (v 0)) = _
            rw [FreeMonoid.lift_eval_of]
          rw [hπ_of]
          split_ifs with h1 h2
          · exact hpow_list true (g 0)
          · exact hpow_list false (g 0)
          · rw [one_pow]; rfl
      exact haux L.length f (fun i ↦ (L.get i).1)
    let wD := FreeMonoid.toList
      (π (List.ofFn fun i : Fin L.length ↦ traceOf Γ (L.get i).1 ^ d i).prod)
    let wL := FreeMonoid.toList
      (π (List.ofFn fun i : Fin L.length ↦ traceOf Γ (L.get i).1).prod)
    -- In `wD`, `countBeforeTrue k wD = countBeforeTrue (k + 1) wD` since both come from `i₀`.
    have hD_eq : countBeforeTrue k wD = countBeforeTrue (k + 1) wD := by
      have hwD : wD = (List.finRange L.length).flatMap fun i ↦
          if (L.get i).1 = a then List.replicate (d i) true
          else if (L.get i).1 = b then List.replicate (d i) false
          else [] := hproj_prod d
      -- Split `List.finRange L.length` at `i₀`: `take i₀ ++ [i₀] ++ drop (i₀ + 1)`.
      have hsplit : List.finRange L.length =
          (List.finRange L.length).take i₀.val ++ [i₀] ++
            (List.finRange L.length).drop (i₀.val + 1) := by
        have hget : (List.finRange L.length)[i₀.val]'(by simp [i₀.isLt]) = i₀ := by simp
        conv_lhs => rw [← List.take_append_drop i₀.val (List.finRange L.length)]
        rw [List.drop_eq_getElem_cons (by simp [i₀.isLt]), hget, List.append_assoc]
        rfl
      rw [hwD, hsplit, List.flatMap_append, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      let pref := ((List.finRange L.length).take i₀.val).flatMap fun i ↦
        if (L.get i).1 = a then List.replicate (d i) true
        else if (L.get i).1 = b then List.replicate (d i) false
        else []
      let mid := if (L.get i₀).1 = a then List.replicate (d i₀) true
        else if (L.get i₀).1 = b then List.replicate (d i₀) false
        else []
      have hmid : mid = List.replicate (d i₀) true := by simp [mid, a]
      have hsum_take : ∀ (n : ℕ) (f : Fin L.length → ℕ),
          (((List.finRange L.length).take n).map f).sum =
            ∑ i : Fin L.length, if i.val < n then f i else 0 := by
        intro n f
        induction n with
        | zero => simp
        | succ n ihn =>
          by_cases hlt : n < L.length
          · rw [List.take_succ_eq_append_getElem (by simp [hlt]), List.map_append, List.sum_append,
              ihn, List.map_singleton, List.sum_singleton]
            have hget : (List.finRange L.length)[n]'(by simp [hlt]) = ⟨n, hlt⟩ := by simp
            rw [hget]
            have hsplit_s : ∀ i : Fin L.length,
                (if i.val < n + 1 then f i else 0) =
                (if i.val < n then f i else 0) + (if i = ⟨n, hlt⟩ then f ⟨n, hlt⟩ else 0) := by
              intro i
              by_cases he : i = ⟨n, hlt⟩
              · subst he; simp
              · have hne : i.val ≠ n := fun h ↦ he (Fin.ext h)
                have hiff : i.val < n + 1 ↔ i.val < n := by omega
                simp [he, hiff]
            simp_rw [hsplit_s]; rw [Finset.sum_add_distrib]; simp
          · have hge : L.length ≤ n := by omega
            rw [List.take_of_length_le (by simp [hge])] at ihn
            rw [List.take_of_length_le (by simp; omega)]
            rw [ihn]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have h1 : i.val < n := by omega
            have h2 : i.val < n + 1 := by omega
            simp [h1, h2]
      have hpref_cnt : pref.count true = k := by
        dsimp only [pref, k]
        have hcount_fm : ∀ (ls : List (Fin L.length)),
            (ls.flatMap fun i ↦
              if (L.get i).1 = a then List.replicate (d i) true
              else if (L.get i).1 = b then List.replicate (d i) false
              else []).count true =
            (ls.map fun i ↦ if (L.get i).1 = a then d i else 0).sum := by
          intro ls
          induction ls with
          | nil => simp
          | cons x xs ihx =>
            simp only [List.flatMap_cons, List.count_append, List.map_cons, List.sum_cons, ihx]
            congr 1
            split_ifs
            · simp
            · simp [List.count_replicate]
            · rfl
        rw [hcount_fm, hsum_take]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change (if i < i₀ then if (L.get i).1 = a then d i else 0 else 0) =
          if i < i₀ ∧ (L.get i).1 = a then d i else 0
        by_cases h1 : i < i₀ <;> by_cases h2 : (L.get i).1 = a <;>
          simp only [h1, h2, and_self, and_true, and_false, ↓reduceIte]
      rw [List.append_assoc, countBeforeTrue_append_right pref _ k (le_of_eq hpref_cnt),
        countBeforeTrue_append_right pref _ (k + 1) (by omega)]
      rw [hpref_cnt, Nat.sub_self, show k + 1 - k = 1 by omega]
      congr 1
      change countBeforeTrue 0 (mid ++ _) = countBeforeTrue 1 (mid ++ _)
      rw [hmid, countBeforeTrue_append_true _ _ 0 (by simp; omega),
        countBeforeTrue_append_true _ _ 1 (by simp; omega)]
      have hrep : ∀ r : ℕ, 2 ≤ r →
          countBeforeTrue 0 (List.replicate r true) =
            countBeforeTrue 1 (List.replicate r true) := by
        intro r hr
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
        simp [List.replicate_succ, countBeforeTrue]
      rw [hrep (d i₀) hi₀]
    -- In `wL`, `countBeforeTrue k wL < countBeforeTrue (k + 1) wL` because `j` (`p < j < q`)
    -- inserts a `false` between the `k`-th `true` (at `p`) and the `(k+1)`-st `true` (at `q`).
    have hL_lt : countBeforeTrue k wL < countBeforeTrue (k + 1) wL := by
      have hwL : wL = (List.finRange L.length).flatMap fun i ↦
          if (L.get i).1 = a then [true]
          else if (L.get i).1 = b then [false]
          else [] := by
        simpa [pow_one, wL] using hproj_prod (fun _ ↦ 1)
      let fL : Fin L.length → List Bool := fun i ↦
        if (L.get i).1 = a then [true]
        else if (L.get i).1 = b then [false]
        else []
      have hcount_fm : ∀ (ls : List (Fin L.length)),
          (ls.flatMap fL).count true = (ls.map fun i ↦ if (L.get i).1 = a then 1 else 0).sum := by
        intro ls
        induction ls with
        | nil => simp
        | cons x xs ihx =>
          simp only [List.flatMap_cons, List.count_append, List.map_cons, List.sum_cons, ihx, fL]
          congr 1; split_ifs <;> simp
      have hsum_take : ∀ (n : ℕ) (f : Fin L.length → ℕ),
          (((List.finRange L.length).take n).map f).sum =
            ∑ i : Fin L.length, if i.val < n then f i else 0 := by
        intro n f
        induction n with
        | zero => simp
        | succ n ihn =>
          by_cases hlt : n < L.length
          · rw [List.take_succ_eq_append_getElem (by simp [hlt]), List.map_append, List.sum_append,
              ihn, List.map_singleton, List.sum_singleton]
            have hget : (List.finRange L.length)[n]'(by simp [hlt]) = ⟨n, hlt⟩ := by simp
            rw [hget]
            have hsplit_s : ∀ i : Fin L.length,
                (if i.val < n + 1 then f i else 0) =
                (if i.val < n then f i else 0) + (if i = ⟨n, hlt⟩ then f ⟨n, hlt⟩ else 0) := by
              intro i
              by_cases he : i = ⟨n, hlt⟩
              · subst he; simp
              · have hne : i.val ≠ n := fun h ↦ he (Fin.ext h)
                have hiff : i.val < n + 1 ↔ i.val < n := by omega
                simp [he, hiff]
            simp_rw [hsplit_s]; rw [Finset.sum_add_distrib]; simp
          · rw [List.take_of_length_le (by simp; omega)] at ihn
            rw [List.take_of_length_le (by simp; omega)]
            rw [ihn]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [show i.val < n by omega, show i.val < n + 1 by omega]
      -- Split at `p` for `countBeforeTrue k wL`, and split at `q` for `countBeforeTrue (k + 1) wL`!
      have hsplit_at : ∀ idx : Fin L.length,
          List.finRange L.length =
            (List.finRange L.length).take idx.val ++ [idx] ++
              (List.finRange L.length).drop (idx.val + 1) := by
        intro idx
        have hget : (List.finRange L.length)[idx.val]'(by simp [idx.isLt]) = idx := by simp
        conv_lhs => rw [← List.take_append_drop idx.val (List.finRange L.length)]
        rw [List.drop_eq_getElem_cons (by simp [idx.isLt]), hget, List.append_assoc]; rfl
      have hval_at : ∀ idx : Fin L.length, (L.get idx).1 = a →
          countBeforeTrue (prefixA idx.val) wL =
            (((List.finRange L.length).take idx.val).flatMap fL).count false := by
        intro idx hidxa
        conv_lhs => rw [hwL, hsplit_at idx]
        rw [List.flatMap_append, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, List.append_assoc]
        have hcnt_p : (((List.finRange L.length).take idx.val).flatMap fL).count true =
            prefixA idx.val := by
          rw [hcount_fm, hsum_take]; dsimp only [prefixA]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases h1 : i.val < idx.val <;> simp [h1]
        change countBeforeTrue (prefixA idx.val)
          (((List.finRange L.length).take idx.val).flatMap fL ++
            (fL idx ++ ((List.finRange L.length).drop (idx.val + 1)).flatMap fL)) = _
        rw [countBeforeTrue_append_right _ _ _ (le_of_eq hcnt_p), hcnt_p, Nat.sub_self]
        have hfidx : fL idx = [true] := by
          dsimp only [fL]; simp only [hidxa, ↓reduceIte]
        rw [hfidx]; simp [countBeforeTrue]
      rw [← hq_pref, hval_at q hq_a, ← hp_pref, hval_at p hp_a]
      -- Since `p < j < q`, `take q = take p ++ [p, ..., j, ...]`, and `j` contributes a `false`!
      have htake_pq : (List.finRange L.length).take q.val =
          (List.finRange L.length).take p.val ++
            ((List.finRange L.length).drop p.val).take (q.val - p.val) := by
        have := List.take_add (l := List.finRange L.length) (i := p.val) (j := q.val - p.val)
        rwa [Nat.add_sub_cancel' (le_of_lt hpq)] at this
      rw [htake_pq, List.flatMap_append, List.count_append]
      have hj_in : j ∈ ((List.finRange L.length).drop p.val).take (q.val - p.val) := by
        rw [List.mem_iff_getElem]
        have hlen : j.val - p.val <
            (((List.finRange L.length).drop p.val).take (q.val - p.val)).length := by
          simp only [List.length_take, List.length_drop, List.length_finRange]
          have := q.isLt; omega
        refine ⟨j.val - p.val, hlen, ?_⟩
        simp only [List.getElem_take, List.getElem_drop, List.getElem_finRange]
        ext; simp; omega
      have hpos_f :
          0 < (((List.finRange L.length).drop p.val |>.take (q.val - p.val)).flatMap fL).count
            false := by
        rw [List.count_pos_iff, List.mem_flatMap]
        refine ⟨j, hj_in, ?_⟩
        have hja : (L.get j).1 ≠ a := hba.symm
        dsimp only [fL]; simp only [hja, ↓reduceIte, b]; simp
      omega
    have hwl_eq : wD = wL := by simpa [wD, wL] using hproj_eq
    rw [hwl_eq] at hD_eq
    omega
  -- Now slide syllable `p` across `p + 1 .. q - 1` (all commuting with `a`) and merge with `q`,
  -- producing a strictly shorter syllable list `L'` with `evalSyl Γ L' = evalSyl Γ L`!
  let L1 : List (V × ℤ) := L.take p.val
  let ep : ℤ := (L.get p).2
  let Lmid : List (V × ℤ) := (L.drop (p.val + 1)).take (q.val - (p.val + 1))
  let eq_ : ℤ := (L.get q).2
  let L3 : List (V × ℤ) := L.drop (q.val + 1)
  have hL_split : L = L1 ++ [(a, ep)] ++ Lmid ++ [(a, eq_)] ++ L3 := by
    have hp_get : L[p.val]'p.isLt = (a, ep) := Prod.ext hp_a rfl
    have hq_get : L[q.val]'q.isLt = (a, eq_) := Prod.ext hq_a rfl
    have h1 : L = L1 ++ L.drop p.val := (List.take_append_drop p.val L).symm
    have h2 : L.drop p.val = (a, ep) :: L.drop (p.val + 1) := by
      rw [List.drop_eq_getElem_cons p.isLt, hp_get]
    have h3 : L.drop (p.val + 1) = Lmid ++ L.drop q.val := by
      have := (List.take_append_drop (q.val - (p.val + 1)) (L.drop (p.val + 1))).symm
      rw [List.drop_drop, show p.val + 1 + (q.val - (p.val + 1)) = q.val by omega] at this
      exact this
    have h4 : L.drop q.val = (a, eq_) :: L3 := by
      rw [List.drop_eq_getElem_cons q.isLt, hq_get]
    rw [h1, h2, h3, h4]
    simp [List.append_assoc]
  have hmid_comm : (PresentedGroup.of a : RAAG Γ) ^ ep * evalSyl Γ Lmid =
      evalSyl Γ Lmid * (PresentedGroup.of a : RAAG Γ) ^ ep := by
    have hadj_mid : ∀ s ∈ Lmid, Γ.Adj a s.1 := by
      intro s hs
      rw [List.mem_iff_getElem] at hs
      obtain ⟨t, ht, rfl⟩ := hs
      have hlen : p.val + 1 + t < q.val := by
        simp only [Lmid, List.length_take, List.length_drop] at ht; omega
      have hltL : p.val + 1 + t < L.length := lt_trans hlen q.isLt
      have hget : Lmid[t]'ht = L.get ⟨p.val + 1 + t, hltL⟩ := by
        simp [Lmid, List.getElem_take, List.getElem_drop]
      rw [hget]
      exact hadj_between ⟨p.val + 1 + t, hltL⟩ (by change p.val < p.val + 1 + t; omega)
        (by change p.val + 1 + t < q.val; exact hlen)
    have hcomm_gen : ∀ (M : List (V × ℤ)), (∀ s ∈ M, Γ.Adj a s.1) →
        (PresentedGroup.of a : RAAG Γ) ^ ep * evalSyl Γ M =
          evalSyl Γ M * (PresentedGroup.of a : RAAG Γ) ^ ep := by
      intro M
      induction M with
      | nil => intro _; simp [evalSyl]
      | cons s rest ih =>
        intro hM
        rcases s with ⟨v, e⟩
        have hv : Γ.Adj a v := hM (v, e) (List.mem_cons_self ..)
        have hrest : ∀ x ∈ rest, Γ.Adj a x.1 := fun x hx ↦ hM x (List.mem_cons_of_mem _ hx)
        have hcomm0 : Commute (PresentedGroup.of a : RAAG Γ) (PresentedGroup.of v : RAAG Γ) :=
          raag_of_comm hv
        have hcomm1 : Commute ((PresentedGroup.of a : RAAG Γ) ^ ep)
            ((PresentedGroup.of v : RAAG Γ) ^ e) :=
          (hcomm0.zpow_left ep).zpow_right e
        simp only [evalSyl]
        rw [← mul_assoc, hcomm1.eq, mul_assoc, ih hrest, ← mul_assoc]
    exact hcomm_gen Lmid hadj_mid
  let Lmerge : List (V × ℤ) := if ep + eq_ = 0 then [] else [(a, ep + eq_)]
  let L' : List (V × ℤ) := L1 ++ Lmid ++ Lmerge ++ L3
  have hL'_nz : ∀ x ∈ L', x.2 ≠ 0 := by
    intro x hx
    simp only [L', List.mem_append] at hx
    have hsub : ∀ y ∈ L1 ++ Lmid ++ L3, y ∈ L := by
      intro y hy
      rw [hL_split]
      simp only [List.mem_append] at hy ⊢
      tauto
    rcases hx with ((hx1 | hxm) | hmg) | hx3
    · exact hLnz x (hsub x (by simp [hx1]))
    · exact hLnz x (hsub x (by simp [hxm]))
    · dsimp only [Lmerge] at hmg
      split_ifs at hmg with h0
      · simp at hmg
      · simp only [List.mem_singleton] at hmg; subst hmg; exact h0
    · exact hLnz x (hsub x (by simp [hx3]))
  have hL'_eval : evalSyl Γ L' = evalSyl Γ L := by
    conv_rhs => rw [hL_split]
    simp only [L', evalSyl_append, evalSyl, mul_one, mul_assoc]
    have hmerge_eval : evalSyl Γ Lmerge =
        (PresentedGroup.of a : RAAG Γ) ^ ep * (PresentedGroup.of a : RAAG Γ) ^ eq_ := by
      rw [← zpow_add]
      dsimp only [Lmerge]
      split_ifs with h0
      · rw [h0, zpow_zero]; rfl
      · simp [evalSyl]
    rw [hmerge_eval]
    congr 1
    calc evalSyl Γ Lmid *
            ((PresentedGroup.of a : RAAG Γ) ^ ep *
              (PresentedGroup.of a : RAAG Γ) ^ eq_ * evalSyl Γ L3)
        = (evalSyl Γ Lmid * (PresentedGroup.of a : RAAG Γ) ^ ep) *
            ((PresentedGroup.of a : RAAG Γ) ^ eq_ * evalSyl Γ L3) := by group
      _ = (PresentedGroup.of a : RAAG Γ) ^ ep *
            (evalSyl Γ Lmid * ((PresentedGroup.of a : RAAG Γ) ^ eq_ * evalSyl Γ L3)) := by
          rw [← hmid_comm]; group
  have hL'_len : L'.length < L.length := by
    have hlen_L : L.length = L1.length + 1 + Lmid.length + 1 + L3.length := by
      conv_lhs => rw [hL_split]
      simp [List.length_append]; omega
    have hlen_L' : L'.length = L1.length + Lmid.length + Lmerge.length + L3.length := by
      simp [L', List.length_append]; omega
    have hlen_mg : Lmerge.length ≤ 1 := by dsimp only [Lmerge]; split_ifs <;> simp
    omega
  have := hmin L' hL'_nz hL'_eval
  omega

/-- **Duchamp–Thibon (1992)**: the Magnus homomorphism `magnusHom Γ` is injective. -/
theorem magnusHom_injective {V : Type u} (Γ : SimpleGraph V) :
    Function.Injective (magnusHom Γ) := by
  classical
  rw [injective_iff_map_eq_one]
  intro g hmg
  by_contra hgne
  have hex : ∃ n : ℕ, ∃ L : List (V × ℤ), L.length = n ∧ (∀ p ∈ L, p.2 ≠ 0) ∧ evalSyl Γ L = g := by
    obtain ⟨L, hLnz, hLeq⟩ := exists_evalSyl Γ g
    exact ⟨L.length, L, rfl, hLnz, hLeq⟩
  let r : ℕ := Nat.find hex
  obtain ⟨L, hLlen, hLnz, hLeq⟩ := Nat.find_spec hex
  have hmin : ∀ L' : List (V × ℤ), (∀ p ∈ L', p.2 ≠ 0) → evalSyl Γ L' = evalSyl Γ L →
      L.length ≤ L'.length := by
    intro L' hL'nz hL'eq
    rw [hLlen]
    exact Nat.find_min' hex ⟨L', rfl, hL'nz, hL'eq.trans hLeq⟩
  have hpos : 0 < L.length := by
    by_contra h0
    have hnil : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil] at hLeq
    exact hgne hLeq.symm
  let w : TraceMonoid Γ := (List.ofFn fun i : Fin L.length ↦ traceOf Γ (L.get i).1).prod
  have hcoeff := magnus_evalSyl_coeff Γ L L.length
  rw [hLeq, hmg] at hcoeff
  have hzero : (1 : UnitSeries (MonoidAlgebra ℤ (TraceMonoid Γ))).coeff L.length = 0 := by
    rw [UnitSeries.coeff_one, ite_eq_right (Nat.ne_of_gt hpos)]
  rw [hzero] at hcoeff
  have heval := congrArg (fun f : MonoidAlgebra ℤ (TraceMonoid Γ) ↦
    MonoidAlgebra.coeffAddEquiv f w) hcoeff.symm
  rw [map_zero, map_sum, Finsupp.zero_apply, Finsupp.finsetSum_apply] at heval
  have hones_mem : (fun _ : Fin L.length ↦ (1 : ℕ)) ∈
      (Fintype.piFinset fun _ : Fin L.length ↦ Finset.range (L.length + 1)).filter
        (fun d ↦ ∑ i : Fin L.length, d i = L.length) := by
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Finset.sum_const,
      Finset.card_fin, smul_eq_mul, mul_one]
    exact ⟨fun _ ↦ by omega, trivial⟩
  have hsingle_eval : ∀ (m : TraceMonoid Γ) (c : ℤ),
      MonoidAlgebra.coeffAddEquiv (MonoidAlgebra.single m c) w = if m = w then c else 0 := by
    intro m c
    change (Finsupp.single m c) w = _
    rw [Finsupp.single_apply]
  rw [Finset.sum_eq_single (fun _ : Fin L.length ↦ (1 : ℕ))] at heval
  · simp only [pow_one, magnusBinom_one, hsingle_eval] at heval
    have hweq : (List.ofFn fun i : Fin L.length ↦ traceOf Γ (L.get i).1).prod = w := rfl
    simp only [hweq, ↓reduceIte] at heval
    have hprod_ne : (∏ i : Fin L.length, (L.get i).2) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ hLnz (L.get i) (List.get_mem L i)
    exact hprod_ne heval
  · intro d hd hne
    simp only [Finset.mem_filter] at hd
    rw [hsingle_eval]
    split_ifs with htr
    · exact (hne (funext (unique_ones_of_minimal_syl Γ L hLnz hmin d hd.2 htr))).elim
    · rfl
  · intro hnot; exact (hnot hones_mem).elim

/-- **Theorem 5 Part 1 (Duchamp–Thibon)**: every right-angled Artin group `RAAG Γ` is
bi-orderable. -/
theorem raag_isBiOrderable {V : Type u} (Γ : SimpleGraph V) : IsBiOrderable (RAAG Γ) :=
  isBiOrderable_of_injective (magnusHom Γ) (magnusHom_injective Γ)
    (UnitSeries.isBiOrderable_monoidAlgebra (TraceMonoid Γ))

end DuchampThibon

/-- Every right-angled Artin group `RAAG Γ` is left-orderable (`Collision.IsLeftOrderable`). -/
theorem raag_isLeftOrderable {V : Type u} (Γ : SimpleGraph V) :
    Collision.IsLeftOrderable (RAAG Γ) :=
  isLeftOrderable_of_isBiOrderable (raag_isBiOrderable Γ)

end CubeUP.RAAG
