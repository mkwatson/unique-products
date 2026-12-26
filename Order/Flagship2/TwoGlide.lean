module

public import Order.Flagship2.Reflection

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Two-glide failure of the unique product property

This file proves that any group containing a rank-2 lattice `L ≃ ℤ²` normalized by two glides
whose `-1`-eigenvectors are linearly independent fails Mathlib's `UniqueProds`.

## Mathematical overview

A single glide `b` acting on an abelian subgroup `U` with `b² = w`, `s(w) = w`, and `s(u) = -u`
produces an elementary Klein-bottle product table (`Glide.leftSet`, `Glide.rightSet`) whose
products are all repeated except for a finite boundary core `Glide.core` in `U`, together with
two repeated corner outputs shifted by `± 2u`. Composing two separated glides `g, k` whose
`-1`-eigenvectors `u₁, u₂` span `ℝ²` yields four repeated parallelogram corners
`c ± 2M u₁ ± 2M u₂` around the fixed 27-point core `k.nextCore g.core`. For `M` sufficiently
large, every point of the core lies in the rational convex hull of those four corners, supplying
a finite closed-walk padding set `P ⊆ U` that eliminates all remaining unique products.

## Main results

* `Flagship2.TwoGlide.Glide.not_uniqueProds_of_two_glides`: abstract two-glide non-UP criterion.
* `Flagship2.not_uniqueProds_of_reflectionLifts`: `¬ UniqueProds G` for every pair of normalized
  reflection lifts whose `-1`-eigenvectors have nonzero determinant.
-/

@[expose] public section

namespace Flagship2

namespace TwoGlide

open Finset
open scoped Pointwise

/-! ### Repeated products and closed-walk padding -/

section Padding

variable {G U : Type*} [Group G] [AddCommGroup U]

/-- `HasProduct A B x` asserts that `x` lies in the product set `A * B`. -/
def HasProduct (A B : Finset G) (x : G) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, a * b = x

/-- `IsRepeated A B x` asserts that `x` has at least two representations in `A × B` with
distinct left factors. -/
def IsRepeated (A B : Finset G) (x : G) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ A, ∃ d ∈ B, a * b = x ∧ c * d = x ∧ a ≠ c

/-- `GuardedBy A B P` asserts that every non-repeated product in `A * B` satisfies `P`. -/
def GuardedBy (A B : Finset G) (P : G → Prop) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, IsRepeated A B (a * b) ∨ P (a * b)

/-- Wrapping a product by elements `l ∈ C`, `r ∈ D` preserves `HasProduct`. -/
private theorem HasProduct.wrap [DecidableEq G] {A B C D : Finset G} {x l r : G}
    (p : HasProduct A B x) (hl : l ∈ C) (hr : r ∈ D) :
    HasProduct (C * A) (B * D) (l * x * r) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := p
  exact ⟨_, mul_mem_mul hl ha, _, mul_mem_mul hb hr, by simp only [mul_assoc]⟩

/-- Wrapping a repeated product by elements `l ∈ C`, `r ∈ D` preserves `IsRepeated`. -/
private theorem IsRepeated.wrap [DecidableEq G] {A B C D : Finset G} {x l r : G}
    (p : IsRepeated A B x) (hl : l ∈ C) (hr : r ∈ D) :
    IsRepeated (C * A) (B * D) (l * x * r) := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, rfl, h, hne⟩ := p
  refine ⟨_, mul_mem_mul hl ha, _, mul_mem_mul hb hr, _, mul_mem_mul hl hc, _, mul_mem_mul hd hr,
    by simp only [mul_assoc], ?_, fun e ↦ hne (mul_left_cancel e)⟩
  rw [← h]
  simp only [mul_assoc]

/-- Left-multiplying a repeated product preserves `IsRepeated`. -/
private theorem IsRepeated.mul_left [DecidableEq G] {A B C : Finset G} {x l : G}
    (p : IsRepeated A B x) (hl : l ∈ C) : IsRepeated (C * A) B (l * x) := by
  simpa using p.wrap hl (show (1 : G) ∈ (1 : Finset G) from mem_singleton_self _)

/-- Two separated factorizations of the same outer product produce a repeated product. -/
private theorem isRepeated_cross [DecidableEq G] {A B C D : Finset G} {x y l r m n : G}
    (p : HasProduct A B x) (q : HasProduct A B y)
    (hl : l ∈ C) (hr : r ∈ D) (hm : m ∈ C) (hn : n ∈ D)
    (hsep : ∀ a ∈ A, ∀ c ∈ A, l * a ≠ m * c) (heq : l * x * r = m * y * n) :
    IsRepeated (C * A) (B * D) (l * x * r) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := p
  obtain ⟨c, hc, d, hd, rfl⟩ := q
  refine ⟨_, mul_mem_mul hl ha, _, mul_mem_mul hb hr, _, mul_mem_mul hm hc, _, mul_mem_mul hd hn,
    by simp only [mul_assoc], ?_, hsep _ ha _ hc⟩
  rw [heq]
  simp only [mul_assoc]

/-- If every product in `A * B` is repeated for nonempty `A, B`, then `G` fails `UniqueProds`. -/
private theorem not_uniqueProds_of_all_repeated {A B : Finset G}
    (hA : A.Nonempty) (hB : B.Nonempty)
    (h : ∀ x ∈ A, ∀ y ∈ B, IsRepeated A B (x * y)) : ¬ UniqueProds G := by
  intro hup
  obtain ⟨x, hx, y, hy, huniq⟩ := hup.uniqueMul_of_nonempty hA hB
  obtain ⟨_, ha, _, hb, _, hc, _, hd, he, hf, hne⟩ := h _ hx _ hy
  exact hne ((huniq ha hb he).1.trans (huniq hc hd hf).1.symm)

/-- A nonempty list of displacements summing to `0` defines a closed return walk. -/
private theorem closed_walk_finset (L : List U) (x : U) :
    ∃ P : Finset U, x ∈ P ∧ ∀ p ∈ P, p = x + L.sum ∨ ∃ d ∈ L, p + d ∈ P := by
  classical
  induction L generalizing x with
  | nil => exact ⟨{x}, by simp⟩
  | cons d L ih =>
    obtain ⟨P, hx, hP⟩ := ih (x + d)
    refine ⟨insert x P, mem_insert_self .., ?_⟩
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact .inr ⟨d, by simp, mem_insert_of_mem hx⟩
    rcases hP _ hp with he | ⟨t, ht, hm⟩
    · exact .inl (by simpa [add_assoc] using he)
    exact .inr ⟨t, by simp [ht], mem_insert_of_mem hm⟩

/-- `HasReturnCycle R y` means `y` admits a nonempty zero-sum list of shifts `d` such that every
`y - d` satisfies `R`. -/
def HasReturnCycle (R : U → Prop) (y : U) : Prop :=
  ∃ L : List U, L ≠ [] ∧ L.sum = 0 ∧ ∀ d ∈ L, R (y - d)

/-- Finite Minkowski-sum padding: if every `y ∈ Y` has a return cycle into `R`, then there is a
nonempty finite set `P ⊆ U` such that every `p + y` translates back into `P + R`. -/
private theorem exists_padding_finset (R : U → Prop) (Y : Finset U)
    (h : ∀ y ∈ Y, HasReturnCycle R y) :
    ∃ P : Finset U, P.Nonempty ∧ ∀ p ∈ P, ∀ y ∈ Y, ∃ q ∈ P, R (p + y - q) := by
  classical
  induction Y using Finset.induction_on with
  | empty => exact ⟨{0}, by simp⟩
  | @insert y Y _ ih =>
    obtain ⟨P, hp, hP⟩ := ih (fun z hz ↦ h z (mem_insert_of_mem hz))
    obtain ⟨L, hne, hsum, hR⟩ := h y (mem_insert_self ..)
    obtain ⟨t, T, rfl⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨S, ht, hS⟩ := closed_walk_finset T t
    let Q := insert (0 : U) S
    have hq0 : (0 : U) ∈ Q := mem_insert_self ..
    have hstep (q : U) (hq : q ∈ Q) : ∃ d ∈ t :: T, q + d ∈ Q := by
      have hstart : ∃ d ∈ t :: T, (0 : U) + d ∈ Q :=
        ⟨t, by simp, by rw [zero_add]; exact mem_insert_of_mem ht⟩
      rcases mem_insert.mp hq with rfl | hh
      · exact hstart
      rcases hS _ hh with he | ⟨d, hd, hq'⟩
      · rw [he, show t + T.sum = 0 from hsum]; exact hstart
      exact ⟨d, by simp [hd], mem_insert_of_mem hq'⟩
    refine ⟨P + Q, hp.add ⟨_, hq0⟩, ?_⟩
    intro x hx z hz
    obtain ⟨p, hp', q, hq', rfl⟩ := mem_add.mp hx
    rcases mem_insert.mp hz with rfl | hz
    · obtain ⟨d, hd, hd'⟩ := hstep q hq'
      exact ⟨_, add_mem_add hp' hd',
        by rw [show p + q + z - (p + (q + d)) = z - d by abel]; exact hR d hd⟩
    obtain ⟨p', hp'', he⟩ := hP p hp' z hz
    exact ⟨_, add_mem_add hp'' hq',
      by rw [show p + q + z - (p' + q) = p + z - p' by abel]; exact he⟩

/-- An additive chart embedding an abelian group `U` into a group `G`. -/
structure LatticeChart (U G : Type*) [AddCommGroup U] [Group G] where
  /-- Embedding map `U → G`. -/
  f : U → G
  /-- Homomorphism law `f(x + y) = f(x) * f(y)`. -/
  map_add : ∀ x y, f (x + y) = f x * f y

/-- Every lattice chart maps `0` to `1`. -/
theorem LatticeChart.map_zero (F : LatticeChart U G) : F.f 0 = 1 := by
  apply mul_left_cancel (a := F.f 0)
  rw [← F.map_add, add_zero, mul_one]

/-- Padding a guarded pair `(A, B)` along return cycles kills every unique product. -/
private theorem not_uniqueProds_of_padded {A B : Finset G} (F : LatticeChart U G) (Y : Finset U)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hguard : GuardedBy A B (fun x ↦ ∃ y ∈ Y, x = F.f y))
    (hcyc : ∀ y ∈ Y, HasReturnCycle (fun z ↦ IsRepeated A B (F.f z)) y) :
    ¬ UniqueProds G := by
  classical
  obtain ⟨P, hPne, hP⟩ := exists_padding_finset _ _ hcyc
  apply not_uniqueProds_of_all_repeated ((hPne.image F.f).mul hA) hB
  intro x hx b hb
  obtain ⟨w, hw, a, ha, rfl⟩ := mem_mul.mp hx
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hw
  rw [mul_assoc]
  rcases hguard _ ha _ hb with hrep | ⟨y, hy, he⟩
  · exact hrep.mul_left (mem_image_of_mem _ hp)
  obtain ⟨q, hq, hrep'⟩ := hP p hp y hy
  rw [he, ← F.map_add, show p + y = q + (p + y - q) by abel, F.map_add]
  exact hrep'.mul_left (mem_image_of_mem _ hq)

/-- `InConvexQuad y a b c d` means `y` is a rational convex combination of `a, b, c, d` in `U`. -/
def InConvexQuad (y a b c d : U) : Prop :=
  ∃ i j k l : ℕ, 0 < i + j + k + l ∧
    i • (y - a) + j • (y - b) + k • (y - c) + l • (y - d) = 0

/-- A rational convex combination of four points in `R` supplies a return cycle into `R`. -/
private theorem InConvexQuad.hasReturnCycle {y a b c d : U} (h : InConvexQuad y a b c d)
    {R : U → Prop} (ha : R a) (hb : R b) (hc : R c) (hd : R d) : HasReturnCycle R y := by
  obtain ⟨i, j, k, l, hpos, hsum⟩ := h
  refine ⟨List.replicate i (y - a) ++ List.replicate j (y - b) ++
    List.replicate k (y - c) ++ List.replicate l (y - d), ?_, ?_, ?_⟩
  · intro he
    have hlen := congrArg List.length he
    simp only [List.length_append, List.length_replicate, List.length_nil] at hlen
    omega
  · simpa only [List.sum_append, List.sum_replicate] using hsum
  intro z hz
  simp only [List.mem_append, List.mem_replicate] at hz
  rcases hz with (((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;>
    simp only [sub_sub_cancel, ha, hb, hc, hd]

end Padding

/-! ### Single glide step and two-glide criterion -/

/-- A glide reflection acting on a lattice chart `F : LatticeChart U G`. -/
structure Glide {G U : Type*} [Group G] [AddCommGroup U] (F : LatticeChart U G) where
  /-- The glide element in `G`. -/
  b : G
  /-- Translation vector `w` with `b² = F.f w`. -/
  w : U
  /-- Flip vector `u` with `s(u) = -u`. -/
  u : U
  /-- Conjugation action `s : U →+ U` of `b` on `U`. -/
  s : U →+ U
  /-- Commutation law `b * F.f v = F.f (s v) * b`. -/
  act : ∀ v, b * F.f v = F.f (s v) * b
  /-- Square law `b * b = F.f w`. -/
  sq : b * b = F.f w
  /-- `w` is fixed by `s`. -/
  fix : s w = w
  /-- `u` is negated by `s`. -/
  flip : s u = -u

namespace Glide

variable {G U : Type*} [Group G] [AddCommGroup U] {F : LatticeChart U G} (g : Glide F)

/-- Coset separation preventing even and odd glide left factors from colliding over `A`. -/
def Sep (A : Finset G) : Prop :=
  ∀ i j : U, ∀ a ∈ A, ∀ c ∈ A, F.f i * a ≠ F.f j * g.b * c

/-- Even right-shift vector indexed by `Bool`. -/
def evenShift : Bool → U
  | true => g.u + g.w
  | false => -g.u

/-- Odd shift vector `±u` indexed by `Bool`. -/
def oddShift : Bool → U
  | true => g.u
  | false => -g.u

/-- Even left factor at base point `t`. -/
def leftEven (t : U) (i : Bool) : G := F.f (g.s (t + g.evenShift i))

/-- Odd left factor at base point `t`. -/
def leftOdd (t : U) (i : Bool) : G := F.f (t + g.oddShift i) * g.b

/-- Even right factor. -/
def rightEven (i : Bool) : G := F.f (g.evenShift i)

/-- Odd right factor. -/
def rightOdd (i : Bool) : G := F.f (g.oddShift i) * g.b

/-- Left factor set attached to a finite base set `Y ⊆ U`. -/
def leftSet [DecidableEq G] (Y : Finset U) : Finset G :=
  Y.biUnion fun t ↦ (univ.image (g.leftEven t)) ∪ (univ.image (g.leftOdd t))

/-- Four-element right factor set of the glide. -/
def rightSet [DecidableEq G] : Finset G :=
  (univ.image g.rightEven) ∪ (univ.image g.rightOdd)

/-- Boundary core after one glide step from `Y`. -/
def nextCore [DecidableEq U] (Y : Finset U) : Finset U :=
  Y.biUnion fun t ↦ Y.biUnion fun y ↦
    ({g.s t + y, g.s t + y + g.w, g.s t + y + (g.w + g.w)} : Finset U)

/-- Initial 3-point core `{0, w, 2w}` of a single glide. -/
def core [DecidableEq U] : Finset U :=
  g.nextCore {0}

private theorem leftEven_mem [DecidableEq G] {Y : Finset U} {t : U} (ht : t ∈ Y) (i : Bool) :
    g.leftEven t i ∈ g.leftSet Y :=
  mem_biUnion.mpr ⟨t, ht, mem_union_left _ (mem_image_of_mem _ (mem_univ i))⟩

private theorem leftOdd_mem [DecidableEq G] {Y : Finset U} {t : U} (ht : t ∈ Y) (i : Bool) :
    g.leftOdd t i ∈ g.leftSet Y :=
  mem_biUnion.mpr ⟨t, ht, mem_union_right _ (mem_image_of_mem _ (mem_univ i))⟩

private theorem rightEven_mem [DecidableEq G] (i : Bool) : g.rightEven i ∈ g.rightSet :=
  mem_union_left _ (mem_image_of_mem _ (mem_univ i))

private theorem rightOdd_mem [DecidableEq G] (i : Bool) : g.rightOdd i ∈ g.rightSet :=
  mem_union_right _ (mem_image_of_mem _ (mem_univ i))

private theorem odd_cancel (t y : U) (i j : Bool) :
    g.leftEven t i * F.f y * g.rightOdd j = g.leftOdd y j * F.f t * g.rightEven i := by
  unfold leftEven leftOdd rightOdd rightEven
  rw [← mul_assoc, ← F.map_add, ← F.map_add, mul_assoc _ g.b (F.f t), g.act t,
    ← mul_assoc (F.f (y + g.oddShift j)) (F.f (g.s t)) g.b, mul_assoc _ g.b,
    g.act (g.evenShift i)]
  simp only [← mul_assoc, ← F.map_add, map_add]
  congr 2
  abel

private theorem even_even_eq (t y : U) (i j : Bool) :
    g.leftEven t i * F.f y * g.rightEven j =
      F.f (g.s t + y + (g.s (g.evenShift i) + g.evenShift j)) := by
  unfold leftEven rightEven
  rw [← F.map_add, ← F.map_add, map_add]
  congr 1
  abel

private theorem odd_odd_eq (t y : U) (i j : Bool) :
    g.leftOdd y j * F.f t * g.rightOdd i =
      F.f (g.s t + y + (g.oddShift j + g.s (g.oddShift i) + g.w)) := by
  unfold leftOdd rightOdd
  rw [mul_assoc _ g.b, g.act, ← mul_assoc (F.f (y + g.oddShift j)) (F.f (g.s t)) g.b,
    mul_assoc _ g.b, ← mul_assoc g.b, g.act, mul_assoc _ g.b, g.sq]
  simp only [← F.map_add]
  congr 1
  abel

private theorem even_cancel (t y : U) (j : Bool) :
    g.leftEven t (!j) * F.f y * g.rightEven j =
      g.leftOdd y j * F.f t * g.rightOdd (!j) := by
  rw [g.even_even_eq, g.odd_odd_eq]
  congr 2
  cases j <;> simp [evenShift, oddShift, g.fix, g.flip] <;> abel

private theorem corner_eq (t y : U) (j : Bool) :
    g.leftEven t (!j) * F.f y * g.rightEven j =
      F.f (g.s t + y + g.w + (g.oddShift j + g.oddShift j)) := by
  rw [g.even_even_eq]
  congr 1
  cases j <;> simp [oddShift, evenShift, g.fix, g.flip] <;> abel

private theorem pair_repeated [DecidableEq G] {A B : Finset G} {Y : Finset U} {t y : U}
    (ht : t ∈ Y) (hy : y ∈ Y) (hsep : g.Sep A) (hhit : ∀ z ∈ Y, HasProduct A B (F.f z))
    (j : Bool) :
    IsRepeated (g.leftSet Y * A) (B * g.rightSet)
      (g.leftEven t (!j) * F.f y * g.rightEven j) :=
  isRepeated_cross (hhit y hy) (hhit t ht) (g.leftEven_mem ht _) (g.rightEven_mem _)
    (g.leftOdd_mem hy _) (g.rightOdd_mem _) (hsep _ _) (g.even_cancel _ _ _)

/-- One glide step maps a `Y`-guarded pair to a `(g.nextCore Y)`-guarded pair. -/
private theorem cover_guard [DecidableEq G] [DecidableEq U] {A B : Finset G} {Y : Finset U}
    (hsep : g.Sep A) (hhit : ∀ z ∈ Y, HasProduct A B (F.f z))
    (hold : GuardedBy A B (fun x ↦ ∃ y ∈ Y, x = F.f y)) :
    GuardedBy (g.leftSet Y * A) (B * g.rightSet)
      (fun x ↦ ∃ y ∈ g.nextCore Y, x = F.f y) := by
  intro a ha b hb
  obtain ⟨l, hl, x, hx, rfl⟩ := mem_mul.mp ha
  obtain ⟨w, hw, r, hr, rfl⟩ := mem_mul.mp hb
  rw [mul_assoc, ← mul_assoc x, ← mul_assoc]
  rcases hold _ hx _ hw with hrep | ⟨y, hy, he⟩
  · exact .inl (hrep.wrap hl hr)
  rw [he]
  obtain ⟨t, ht, hl'⟩ := mem_biUnion.mp hl
  have hp := g.pair_repeated ht hy hsep hhit
  have hq (i j) := isRepeated_cross (hhit y hy) (hhit t ht) (g.leftEven_mem ht i)
    (g.rightOdd_mem j) (g.leftOdd_mem hy j) (g.rightEven_mem i) (hsep _ _) (g.odd_cancel t y i j)
  have hq' (i j) := isRepeated_cross (hhit t ht) (hhit y hy) (g.leftEven_mem hy i)
    (g.rightOdd_mem j) (g.leftOdd_mem ht j) (g.rightEven_mem i) (hsep _ _) (g.odd_cancel y t i j)
  rcases mem_union.mp hl' with hi | hi <;> obtain ⟨i, _, rfl⟩ := mem_image.mp hi <;>
    rcases mem_union.mp hr with hj | hj <;> obtain ⟨j, _, rfl⟩ := mem_image.mp hj
  · by_cases hij : i = !j
    · subst i; exact .inl (hp j)
    right
    rw [g.even_even_eq]
    refine ⟨_, mem_biUnion.mpr ⟨_, ht, mem_biUnion.mpr ⟨_, hy, ?_⟩⟩, rfl⟩
    cases i <;> cases j <;> first | contradiction | (simp [evenShift, g.fix, g.flip]; done) |
      (simp [evenShift, g.fix, g.flip]; abel_nf; simp)
  · exact .inl (hq i j)
  · rw [← g.odd_cancel]; exact .inl (hq' j i)
  · by_cases hij : j = !i
    · subst j; rw [← g.even_cancel]; exact .inl (g.pair_repeated hy ht hsep hhit i)
    right
    rw [g.odd_odd_eq]
    refine ⟨_, mem_biUnion.mpr ⟨_, hy, mem_biUnion.mpr ⟨_, ht, ?_⟩⟩, rfl⟩
    cases i <;> cases j <;> first | contradiction | simp [oddShift, g.flip]

private theorem corner_repeated [DecidableEq G] {A B : Finset G} {Y : Finset U} {t y : U}
    (ht : t ∈ Y) (hy : y ∈ Y) (hsep : g.Sep A) (hhit : ∀ z ∈ Y, HasProduct A B (F.f z))
    (j : Bool) :
    IsRepeated (g.leftSet Y * A) (B * g.rightSet)
      (F.f (g.s t + y + g.w + (g.oddShift j + g.oddShift j))) := by
  rw [← g.corner_eq]
  exact g.pair_repeated ht hy hsep hhit j

private theorem shift_repeated [DecidableEq G] {A B : Finset G} {Y : Finset U} {t y : U}
    (ht : t ∈ Y) (hrep : IsRepeated A B (F.f y)) (j : Bool) :
    IsRepeated (g.leftSet Y * A) (B * g.rightSet)
      (F.f (g.s t + y + g.w + (g.oddShift j + g.oddShift j))) := by
  rw [← g.corner_eq]
  exact hrep.wrap (g.leftEven_mem ht _) (g.rightEven_mem _)

private theorem base_hasProduct [DecidableEq G] [DecidableEq U] (z : U) (hz : z ∈ g.core) :
    HasProduct (g.leftSet {0}) g.rightSet (F.f z) := by
  have ht := mem_singleton_self (0 : U)
  have h1 : HasProduct ({1} : Finset G) {1} (F.f 0) :=
    ⟨1, by simp, 1, by simp, by simp [F.map_zero]⟩
  have hl (i) := h1.wrap (g.leftEven_mem ht i) (g.rightEven_mem i)
  have hm := h1.wrap (g.leftOdd_mem ht true) (g.rightOdd_mem true)
  simp only [core, nextCore, mem_biUnion, mem_singleton, exists_eq_left, mem_insert, map_zero,
    add_zero, zero_add] at hz
  rcases hz with rfl | rfl | rfl
  · simpa [g.even_even_eq, evenShift, g.flip, show ({1} : Finset G) = 1 from rfl] using hl false
  · simpa [g.odd_odd_eq, oddShift, g.flip, show ({1} : Finset G) = 1 from rfl] using hm
  · simpa [g.even_even_eq, evenShift, g.flip, g.fix, show ({1} : Finset G) = 1 from rfl,
      add_assoc, add_left_comm, add_comm] using hl true

private theorem base_guard [DecidableEq G] [DecidableEq U] (hsep : g.Sep {1}) :
    GuardedBy (g.leftSet {0}) g.rightSet (fun x ↦ ∃ z ∈ g.core, x = F.f z) := by
  have h : ∀ z ∈ ({0} : Finset U), HasProduct ({1} : Finset G) {1} (F.f z) := by
    simp [HasProduct, F.map_zero]
  have c : GuardedBy ({1} : Finset G) {1} (fun x ↦ ∃ z ∈ ({0} : Finset U), x = F.f z) := by
    simp [GuardedBy, F.map_zero]
  simpa only [show ({1} : Finset G) = 1 from rfl, mul_one, one_mul, core] using
    g.cover_guard hsep h c

private theorem base_corner [DecidableEq G] (hsep : g.Sep {1}) (j : Bool) :
    IsRepeated (g.leftSet {0}) g.rightSet (F.f (g.w + (g.oddShift j + g.oddShift j))) := by
  have h : ∀ z ∈ ({0} : Finset U), HasProduct ({1} : Finset G) {1} (F.f z) := by
    simp [HasProduct, F.map_zero]
  have ht := mem_singleton_self (0 : U)
  simpa only [show ({1} : Finset G) = 1 from rfl, mul_one, one_mul, map_zero, zero_add]
    using g.corner_repeated ht ht hsep h j

/-- **Two-glide non-UP criterion**: if two separated glides `g, k` enclose the 27-point core
`k.nextCore g.core` inside the rational convex hull of the four parallelogram corners
`g.w + k.w ± 2 g.u ± 2 k.u`, then `G` fails `UniqueProds`. -/
theorem not_uniqueProds_of_two_glides [DecidableEq G] [DecidableEq U] (k : Glide F)
    (hsep₁ : g.Sep {1}) (hsep₂ : k.Sep (g.leftSet {0}))
    (hquad : ∀ y ∈ k.nextCore g.core,
      InConvexQuad y
        (g.w + (g.u + g.u) + k.w + (k.u + k.u))
        (g.w + (g.u + g.u) + k.w + (-k.u + -k.u))
        (g.w + (-g.u + -g.u) + k.w + (k.u + k.u))
        (g.w + (-g.u + -g.u) + k.w + (-k.u + -k.u))) :
    ¬ UniqueProds G := by
  have h0 : (0 : U) ∈ g.core := by simp [core, nextCore]
  obtain ⟨a, ha, b, hb, _⟩ := g.base_hasProduct 0 h0
  refine not_uniqueProds_of_padded F (k.nextCore g.core)
    ⟨_, mul_mem_mul (k.leftEven_mem h0 true) ha⟩
    ⟨_, mul_mem_mul hb (k.rightEven_mem true)⟩
    (k.cover_guard hsep₂ g.base_hasProduct (g.base_guard hsep₁)) ?_
  intro y hy
  have hq := hquad y hy
  have hr₁ := g.base_corner hsep₁ true
  have hr₂ := g.base_corner hsep₁ false
  have c1 := k.shift_repeated h0 hr₁ true
  have c2 := k.shift_repeated h0 hr₁ false
  have c3 := k.shift_repeated h0 hr₂ true
  have c4 := k.shift_repeated h0 hr₂ false
  simp only [map_zero, zero_add, oddShift] at c1 c2 c3 c4
  exact hq.hasReturnCycle c1 c2 c3 c4

end Glide

end TwoGlide

/-! ### Application to hyperbolic `D_∞`-extensions -/

section HyperbolicTwoGlide

open Finset TwoGlide

universe u

variable {G : Type u} [Group G] (π : G →* DihedralGroup 0)
  (e : π.ker ≃* Multiplicative (Fin 2 → ℤ))
  (Ls : ReflectionLift π e (DihedralGroup.sr 0))
  (Lt : ReflectionLift π e (DihedralGroup.sr 1))

/-- The lattice chart `Lattice → G` induced by `e : π.ker ≃* Multiplicative (Fin 2 → ℤ)`. -/
private noncomputable def latticeChart : LatticeChart Lattice G where
  f v := latticeHom π.ker e (Multiplicative.ofAdd v)
  map_add v w := latticeHom_add π.ker e v w

/-- First glide scaled by `M` along its `-1`-eigenvector. -/
private noncomputable def glideS (M : ℕ) : Glide (latticeChart π e) where
  b := Ls.gen
  w := Ls.axis.y
  u := (M : ℤ) • Ls.axis.flipVec
  s := Ls.axis.σ.toAddMonoidHom
  act := Ls.act
  sq := Ls.sq
  fix := Ls.axis.σ_y
  flip := by
    change Ls.axis.σ ((M : ℤ) • Ls.axis.flipVec) = -((M : ℤ) • Ls.axis.flipVec)
    rw [map_zsmul, Ls.axis.σ_flipVec, smul_neg]

/-- Second glide scaled by `M` along its `-1`-eigenvector. -/
private noncomputable def glideT (M : ℕ) : Glide (latticeChart π e) where
  b := Lt.gen
  w := Lt.axis.y
  u := (M : ℤ) • Lt.axis.flipVec
  s := Lt.axis.σ.toAddMonoidHom
  act := Lt.act
  sq := Lt.sq
  fix := Lt.axis.σ_y
  flip := by
    change Lt.axis.σ ((M : ℤ) • Lt.axis.flipVec) = -((M : ℤ) • Lt.axis.flipVec)
    rw [map_zsmul, Lt.axis.σ_flipVec, smul_neg]

private theorem sepS (M : ℕ) : (glideS π e Ls M).Sep {1} := by
  intro i j a ha c hc heq
  rw [mem_singleton] at ha hc
  subst ha; subst hc
  have hπ := congrArg π heq
  have hi : π ((latticeChart π e).f i) = 1 := latticeHom_mem π.ker e i
  have hj : π ((latticeChart π e).f j) = 1 := latticeHom_mem π.ker e j
  simp only [map_mul, hi, hj, one_mul, mul_one] at hπ
  change DihedralGroup.r 0 = π Ls.gen at hπ
  rw [Ls.proj] at hπ
  cases hπ

private theorem proj_mem_glideS_leftSet [DecidableEq G] (M : ℕ) {a : G}
    (ha : a ∈ (glideS π e Ls M).leftSet {0}) :
    π a = DihedralGroup.r 0 ∨ π a = DihedralGroup.sr 0 := by
  obtain ⟨t, _, ha'⟩ := mem_biUnion.mp ha
  rcases mem_union.mp ha' with h | h <;> obtain ⟨b, _, rfl⟩ := mem_image.mp h
  · left
    exact latticeHom_mem π.ker e _
  · right
    change π ((latticeChart π e).f _ * Ls.gen) = _
    rw [map_mul, show π ((latticeChart π e).f _) = 1 from latticeHom_mem π.ker e _,
      one_mul, Ls.proj]

private theorem sepT [DecidableEq G] (M : ℕ) :
    (glideT π e Lt M).Sep ((glideS π e Ls M).leftSet {0}) := by
  intro i j a ha c hc heq
  have hπ := congrArg π heq
  have hi : π ((latticeChart π e).f i) = 1 := latticeHom_mem π.ker e i
  have hj : π ((latticeChart π e).f j) = 1 := latticeHom_mem π.ker e j
  simp only [map_mul, hi, hj, one_mul] at hπ
  change π a = π Lt.gen * π c at hπ
  rw [Lt.proj] at hπ
  rcases proj_mem_glideS_leftSet π e Ls M ha with ha0 | ha1 <;>
    rcases proj_mem_glideS_leftSet π e Ls M hc with hc0 | hc1
  · rw [ha0, hc0] at hπ
    change DihedralGroup.r (0 : ZMod 0) = DihedralGroup.sr (1 + 0 : ZMod 0) at hπ
    cases hπ
  · rw [ha0, hc1] at hπ
    change DihedralGroup.r (0 : ZMod 0) = DihedralGroup.r (0 - 1 : ZMod 0) at hπ
    have h01 : (0 : ℤ) = 0 - 1 := DihedralGroup.r.inj hπ
    omega
  · rw [ha1, hc0] at hπ
    change DihedralGroup.sr (0 : ZMod 0) = DihedralGroup.sr (1 + 0 : ZMod 0) at hπ
    have h01 : (0 : ℤ) = 1 + 0 := DihedralGroup.sr.inj hπ
    omega
  · rw [ha1, hc1] at hπ
    change DihedralGroup.sr (0 : ZMod 0) = DihedralGroup.r (0 - 1 : ZMod 0) at hπ
    cases hπ

/-- Any point `z` with coordinates `|α|, |β| ≤ K` in the parallelogram basis `(2 u₁, 2 u₂)`
around `c` lies in the rational convex hull of the four corners `c ± 2 u₁ ± 2 u₂`. -/
private theorem inConvexQuad_of_span {c u₁ u₂ z : Lattice} {K α β : ℤ}
    (hK : 0 < K) (hα : -K ≤ α ∧ α ≤ K) (hβ : -K ≤ β ∧ β ≤ K)
    (hspan : K • (z - c) = α • (u₁ + u₁) + β • (u₂ + u₂)) :
    InConvexQuad z (c + (u₁ + u₁) + (u₂ + u₂)) (c + (u₁ + u₁) + (-u₂ + -u₂))
      (c + (-u₁ + -u₁) + (u₂ + u₂)) (c + (-u₁ + -u₁) + (-u₂ + -u₂)) := by
  let p := (K + α).toNat
  let q := (K - α).toNat
  let r := (K + β).toNat
  let s := (K - β).toNat
  have hp : (p : ℤ) = K + α := by dsimp [p]; omega
  have hq : (q : ℤ) = K - α := by dsimp [q]; omega
  have hr : (r : ℤ) = K + β := by dsimp [r]; omega
  have hs : (s : ℤ) = K - β := by dsimp [s]; omega
  have h1 := congrArg Prod.fst hspan
  have h2 := congrArg Prod.snd hspan
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_add, Prod.snd_add, smul_eq_mul] at h1 h2
  refine ⟨p * r, p * s, q * r, q * s, ?_, ?_⟩
  · have hsum : p * r + p * s + q * r + q * s = (p + q) * (r + s) := by ring
    rw [hsum]
    exact Nat.mul_pos (by omega) (by omega)
  · ext
    · change (p * r : ℤ) * (z.1 - (c.1 + (u₁.1 + u₁.1) + (u₂.1 + u₂.1))) +
        (p * s : ℤ) * (z.1 - (c.1 + (u₁.1 + u₁.1) + (-u₂.1 + -u₂.1))) +
        (q * r : ℤ) * (z.1 - (c.1 + (-u₁.1 + -u₁.1) + (u₂.1 + u₂.1))) +
        (q * s : ℤ) * (z.1 - (c.1 + (-u₁.1 + -u₁.1) + (-u₂.1 + -u₂.1))) = 0
      rw [hp, hq, hr, hs]
      linear_combination 4 * K * h1
    · change (p * r : ℤ) * (z.2 - (c.2 + (u₁.2 + u₁.2) + (u₂.2 + u₂.2))) +
        (p * s : ℤ) * (z.2 - (c.2 + (u₁.2 + u₁.2) + (-u₂.2 + -u₂.2))) +
        (q * r : ℤ) * (z.2 - (c.2 + (-u₁.2 + -u₁.2) + (u₂.2 + u₂.2))) +
        (q * s : ℤ) * (z.2 - (c.2 + (-u₁.2 + -u₁.2) + (-u₂.2 + -u₂.2))) = 0
      rw [hp, hq, hr, hs]
      linear_combination 4 * K * h2

/-- **Non-UP theorem for hyperbolic `D_∞`-extensions**: if the `-1`-eigenvectors of `Ls` and `Lt`
are linearly independent, then `G` fails `UniqueProds`. -/
theorem not_uniqueProds_of_reflectionLifts
    (hdet : Ls.axis.flipVec.1 * Lt.axis.flipVec.2 -
      Ls.axis.flipVec.2 * Lt.axis.flipVec.1 ≠ 0) :
    ¬ UniqueProds G := by
  classical
  let u₁ := Ls.axis.flipVec
  let u₂ := Lt.axis.flipVec
  let D : ℤ := u₁.1 * u₂.2 - u₁.2 * u₂.1
  let sD : ℤ := if 0 < D then 1 else -1
  have hsD_pos : 0 < sD * D := by
    dsimp [sD]
    split_ifs with h
    · linarith
    · have : D < 0 := lt_of_le_of_ne (le_of_not_gt h) hdet
      linarith
  let c : Lattice := Ls.axis.y + Lt.axis.y
  let α : Lattice → ℤ := fun z ↦ sD * ((z.1 - c.1) * u₂.2 - (z.2 - c.2) * u₂.1)
  let β : Lattice → ℤ := fun z ↦ sD * (u₁.1 * (z.2 - c.2) - u₁.2 * (z.1 - c.1))
  -- The 27-point core `Y0` is independent of the scaling factor `M`.
  let Y0 : Finset Lattice := (glideT π e Lt 0).nextCore (glideS π e Ls 0).core
  let M : ℕ := Y0.sup (fun z ↦ (α z).natAbs + (β z).natAbs) + 1
  have hM_pos : (0 : ℤ) < M := by exact_mod_cast Nat.succ_pos _
  have hnext_eq : (glideT π e Lt M).nextCore (glideS π e Ls M).core = Y0 := rfl
  apply (glideS π e Ls M).not_uniqueProds_of_two_glides (glideT π e Lt M)
    (sepS π e Ls M) (sepT π e Ls Lt M)
  intro z hz
  have hz0 : z ∈ Y0 := by rwa [← hnext_eq]
  have hle_sup : (α z).natAbs + (β z).natAbs ≤
      Y0.sup (fun z ↦ (α z).natAbs + (β z).natAbs) :=
    Finset.le_sup (f := fun z ↦ (α z).natAbs + (β z).natAbs) hz0
  let K : ℤ := 2 * (M : ℤ) * (sD * D)
  have hK_pos : 0 < K := by dsimp [K]; nlinarith
  have hM_le_K : (M : ℤ) ≤ K := by dsimp [K]; nlinarith
  have hα_bd : -K ≤ α z ∧ α z ≤ K := by
    have : (α z).natAbs ≤ M := by omega
    omega
  have hβ_bd : -K ≤ β z ∧ β z ≤ K := by
    have : (β z).natAbs ≤ M := by omega
    omega
  have hspan : K • (z - c) = α z • ((M : ℤ) • u₁ + (M : ℤ) • u₁) +
      β z • ((M : ℤ) • u₂ + (M : ℤ) • u₂) := by
    ext
    · change K * (z.1 - c.1) = α z * ((M : ℤ) * u₁.1 + (M : ℤ) * u₁.1) +
        β z * ((M : ℤ) * u₂.1 + (M : ℤ) * u₂.1)
      dsimp [K, α, β, D]
      ring
    · change K * (z.2 - c.2) = α z * ((M : ℤ) * u₁.2 + (M : ℤ) * u₁.2) +
        β z * ((M : ℤ) * u₂.2 + (M : ℤ) * u₂.2)
      dsimp [K, α, β, D]
      ring
  have hq := inConvexQuad_of_span hK_pos hα_bd hβ_bd hspan
  have hv1 : (glideS π e Ls M).w + ((glideS π e Ls M).u + (glideS π e Ls M).u) +
      (glideT π e Lt M).w + ((glideT π e Lt M).u + (glideT π e Lt M).u) =
      c + ((M : ℤ) • u₁ + (M : ℤ) • u₁) + ((M : ℤ) • u₂ + (M : ℤ) • u₂) := by
    dsimp [glideS, glideT, c, u₁, u₂]; abel
  have hv2 : (glideS π e Ls M).w + ((glideS π e Ls M).u + (glideS π e Ls M).u) +
      (glideT π e Lt M).w + (-(glideT π e Lt M).u + -(glideT π e Lt M).u) =
      c + ((M : ℤ) • u₁ + (M : ℤ) • u₁) + (-((M : ℤ) • u₂) + -((M : ℤ) • u₂)) := by
    dsimp [glideS, glideT, c, u₁, u₂]; abel
  have hv3 : (glideS π e Ls M).w + (-(glideS π e Ls M).u + -(glideS π e Ls M).u) +
      (glideT π e Lt M).w + ((glideT π e Lt M).u + (glideT π e Lt M).u) =
      c + (-((M : ℤ) • u₁) + -((M : ℤ) • u₁)) + ((M : ℤ) • u₂ + (M : ℤ) • u₂) := by
    dsimp [glideS, glideT, c, u₁, u₂]; abel
  have hv4 : (glideS π e Ls M).w + (-(glideS π e Ls M).u + -(glideS π e Ls M).u) +
      (glideT π e Lt M).w + (-(glideT π e Lt M).u + -(glideT π e Lt M).u) =
      c + (-((M : ℤ) • u₁) + -((M : ℤ) • u₁)) + (-((M : ℤ) • u₂) + -((M : ℤ) • u₂)) := by
    dsimp [glideS, glideT, c, u₁, u₂]; abel
  rw [hv1, hv2, hv3, hv4]
  exact hq

end HyperbolicTwoGlide

end Flagship2
