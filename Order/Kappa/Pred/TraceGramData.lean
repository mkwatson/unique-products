/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Kappa.Pred.Statement

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Finite Gram-matrix classification for `{-1, 0, 1}` off-diagonal trace matrices

Provides explicit computable `3 × 3` and `4 × 4` symmetric Gram matrices with diagonal `2` and
off-diagonal entries in `{-1, 0, 1}`, their determinants and adjugates (`det3`, `adj3`, `det4`,
`adj4`), algebraic verification `G * adj(G) = det(G) • I`, and kernel-checked `decide` theorems
classifying:
* all `2^2 * 3 = 12` normalized `3 × 3` Gram matrices (`det ∈ {0, 4, 6, 8}`) and their
  `{-1, 0, 1}^3` quadratic-form root counts;
* all `2^3 * 3^3 = 216` normalized `4 × 4` Gram matrices with non-vanishing `3 × 3` principal
  minors and `det ≠ 0` (`det ∈ {4, 5, 8, 9, 12, 16}`), their `3 × 3` sub-determinant witnesses,
  and their `{-1, 0, 1}^4` quadratic-form root counts.
-/

@[expose] public section

namespace KappaPred.TraceGramData

/-- Maps `Fin 2` to `{0, 1} ⊆ ℤ`. -/
def val2 : Fin 2 → ℤ
  | 0 => 0
  | 1 => 1

/-- Maps `Fin 3` to `{-1, 0, 1} ⊆ ℤ`. -/
def val3 : Fin 3 → ℤ
  | 0 => -1
  | 1 => 0
  | 2 => 1

lemma val2_surj {x : ℤ} (hx : x = 0 ∨ x = 1) : ∃ i : Fin 2, val2 i = x := by
  rcases hx with rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

lemma val3_surj {x : ℤ} (hx : x = -1 ∨ x = 0 ∨ x = 1) : ∃ i : Fin 3, val3 i = x := by
  rcases hx with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

/-! ### `3 × 3` symmetric Gram matrices with diagonal `2` -/

/-- Symmetric `3 × 3` matrix with diagonal `2` and off-diagonal entries `(a, b, c)`. -/
def gram3 (a b c : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![2, a, b; a, 2, c; b, c, 2]

/-- Determinant of `gram3 a b c`. -/
def det3 (a b c : ℤ) : ℤ :=
  8 + 2 * a * b * c - 2 * (a * a + b * b + c * c)

/-- Adjugate of `gram3 a b c`. -/
def adj3 (a b c : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![4 - c * c, b * c - 2 * a, a * c - 2 * b;
     b * c - 2 * a, 4 - b * b, a * b - 2 * c;
     a * c - 2 * b, a * b - 2 * c, 4 - a * a]

lemma gram3_mul_adj3 (a b c : ℤ) :
    gram3 a b c * adj3 a b c = det3 a b c • (1 : Matrix (Fin 3) (Fin 3) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gram3, adj3, det3, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- Quadratic form `vᵀ (adj3 a b c) v`. -/
def quad3 (a b c : ℤ) (v0 v1 v2 : ℤ) : ℤ :=
  (4 - c * c) * v0 * v0 + (4 - b * b) * v1 * v1 + (4 - a * a) * v2 * v2 +
  2 * (b * c - 2 * a) * v0 * v1 + 2 * (a * c - 2 * b) * v0 * v2 +
  2 * (a * b - 2 * c) * v1 * v2

lemma quad3_eq_sum (a b c : ℤ) (v : Fin 3 → ℤ) :
    quad3 a b c (v 0) (v 1) (v 2) = ∑ i : Fin 3, ∑ j : Fin 3, v i * adj3 a b c i j * v j := by
  simp [quad3, adj3, Fin.sum_univ_three]
  ring

/-- Number of vectors `v ∈ {-1, 0, 1}^3` satisfying `vᵀ (adj3 a b c) v = target`. -/
def countQuad3 (a b c target : ℤ) : ℕ :=
  (Finset.univ.filter fun p : Fin 3 × Fin 3 × Fin 3 ↦
    quad3 a b c (val3 p.1) (val3 p.2.1) (val3 p.2.2) == target).card

/-- Exhaustive classification of all `12` normalized `3 × 3` `{-1, 0, 1}` Gram matrices. -/
theorem gram3_classify :
    ∀ a b : Fin 2, ∀ c : Fin 3,
      let d := det3 (val2 a) (val2 b) (val3 c)
      (d = 0 ↔ a = 1 ∧ b = 1 ∧ c = 0) ∧
      (d ≠ 0 → d = 4 ∨ d = 6 ∨ d = 8) ∧
      (d = 8 → a = 0 ∧ b = 0 ∧ c = 1 ∧ countQuad3 (val2 a) (val2 b) (val3 c) 16 = 0) ∧
      (d = 6 → countQuad3 (val2 a) (val2 b) (val3 c) 12 = 2) ∧
      (d = 4 → countQuad3 (val2 a) (val2 b) (val3 c) 8 = 6) := by
  decide

/-! ### `4 × 4` symmetric Gram matrices with diagonal `2` -/

/-- Determinant of an arbitrary `3 × 3` integer matrix given by entries. -/
def det3Raw (m00 m01 m02 m10 m11 m12 m20 m21 m22 : ℤ) : ℤ :=
  m00 * (m11 * m22 - m12 * m21) -
  m01 * (m10 * m22 - m12 * m20) +
  m02 * (m10 * m21 - m11 * m20)

/-- Symmetric `4 × 4` matrix with diagonal `2` and off-diagonal entries `(a, b, c, d, e, f)`
for `(01, 02, 03, 12, 13, 23)`. -/
def gram4 (a b c d e f : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2, a, b, c;
     a, 2, d, e;
     b, d, 2, f;
     c, e, f, 2]

/-- Entry `(i, j)` of the adjugate (symmetric cofactor matrix) of `gram4 a b c d e f`. -/
def adj4Entry (a b c d e f : ℤ) : Fin 4 → Fin 4 → ℤ
  | 0, 0 =>  det3Raw 2 d e d 2 f e f 2
  | 0, 1 => -det3Raw a d e b 2 f c f 2
  | 0, 2 =>  det3Raw a 2 e b d f c e 2
  | 0, 3 => -det3Raw a 2 d b d 2 c e f
  | 1, 0 => -det3Raw a d e b 2 f c f 2
  | 1, 1 =>  det3Raw 2 b c b 2 f c f 2
  | 1, 2 => -det3Raw 2 a c b d f c e 2
  | 1, 3 =>  det3Raw 2 a b b d 2 c e f
  | 2, 0 =>  det3Raw a 2 e b d f c e 2
  | 2, 1 => -det3Raw 2 a c b d f c e 2
  | 2, 2 =>  det3Raw 2 a c a 2 e c e 2
  | 2, 3 => -det3Raw 2 a b a 2 d c e f
  | 3, 0 => -det3Raw a 2 d b d 2 c e f
  | 3, 1 =>  det3Raw 2 a b b d 2 c e f
  | 3, 2 => -det3Raw 2 a b a 2 d c e f
  | 3, 3 =>  det3Raw 2 a b a 2 d b d 2

/-- Adjugate matrix of `gram4 a b c d e f`. -/
def adj4 (a b c d e f : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of (adj4Entry a b c d e f)

/-- Determinant of `gram4 a b c d e f`. -/
def det4 (a b c d e f : ℤ) : ℤ :=
  2 * adj4Entry a b c d e f 0 0 +
  a * adj4Entry a b c d e f 0 1 +
  b * adj4Entry a b c d e f 0 2 +
  c * adj4Entry a b c d e f 0 3

lemma gram4_mul_adj4 (a b c d e f : ℤ) :
    gram4 a b c d e f * adj4 a b c d e f =
      det4 a b c d e f • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gram4, adj4, adj4Entry, det4, det3Raw, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

lemma det4_eq_matrix_det (a b c d e f : ℤ) :
    det4 a b c d e f = (gram4 a b c d e f).det := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, gram4, det4, adj4Entry, det3Raw, Fin.succAbove]
  ring

/-- Quadratic form `vᵀ (adj4 a b c d e f) v` for `v : Fin 4 → ℤ`. -/
def quad4 (a b c d e f : ℤ) (v0 v1 v2 v3 : ℤ) : ℤ :=
  let c00 := adj4Entry a b c d e f 0 0
  let c01 := adj4Entry a b c d e f 0 1
  let c02 := adj4Entry a b c d e f 0 2
  let c03 := adj4Entry a b c d e f 0 3
  let c11 := adj4Entry a b c d e f 1 1
  let c12 := adj4Entry a b c d e f 1 2
  let c13 := adj4Entry a b c d e f 1 3
  let c22 := adj4Entry a b c d e f 2 2
  let c23 := adj4Entry a b c d e f 2 3
  let c33 := adj4Entry a b c d e f 3 3
  c00 * v0 * v0 + c11 * v1 * v1 + c22 * v2 * v2 + c33 * v3 * v3 +
  2 * c01 * v0 * v1 + 2 * c02 * v0 * v2 + 2 * c03 * v0 * v3 +
  2 * c12 * v1 * v2 + 2 * c13 * v1 * v3 + 2 * c23 * v2 * v3

lemma quad4_eq_sum (a b c d e f : ℤ) (v : Fin 4 → ℤ) :
    quad4 a b c d e f (v 0) (v 1) (v 2) (v 3) =
      ∑ i : Fin 4, ∑ j : Fin 4, v i * adj4 a b c d e f i j * v j := by
  simp only [quad4, adj4, adj4Entry, Fin.sum_univ_four, Matrix.of_apply]
  ring

/-- Number of vectors `v ∈ {-1, 0, 1}^4` satisfying `vᵀ (adj4 a b c d e f) v = target`. -/
def countQuad4 (a b c d e f target : ℤ) : ℕ :=
  (Finset.univ.filter fun p : Fin 3 × Fin 3 × Fin 3 × Fin 3 ↦
    quad4 a b c d e f (val3 p.1) (val3 p.2.1) (val3 p.2.2.1) (val3 p.2.2.2) == target).card

/-- Predicate checking all four `3 × 3` principal minors of `gram4 a b c d e f` are nonzero. -/
def allMinors3NeZero (a b c d e f : ℤ) : Bool :=
  (det3 d e f != 0) && (det3 b c f != 0) && (det3 a c e != 0) && (det3 a b d != 0)

/-- Predicate checking whether some `3 × 3` principal minor of `gram4 a b c d e f` equals `k`. -/
def hasMinor3Eq (a b c d e f k : ℤ) : Bool :=
  (det3 d e f == k) || (det3 b c f == k) || (det3 a c e == k) || (det3 a b d == k)

/-- Computable Boolean check for a single normalized `4 × 4` `{-1, 0, 1}` Gram matrix. -/
def gram4Check (a b c : Fin 2) (d e f : Fin 3) : Bool :=
  let xa := val2 a; let xb := val2 b; let xc := val2 c
  let xd := val3 d; let xe := val3 e; let xf := val3 f
  let det := det4 xa xb xc xd xe xf
  if !allMinors3NeZero xa xb xc xd xe xf || det == 0 then true
  else
    (det == 4 || det == 5 || det == 8 || det == 9 || det == 12 || det == 16) &&
    (det != 4 || (hasMinor3Eq xa xb xc xd xe xf 4 &&
      decide (countQuad4 xa xb xc xd xe xf 8 ≤ 16))) &&
    (det != 9 || (hasMinor3Eq xa xb xc xd xe xf 6 &&
      decide (countQuad4 xa xb xc xd xe xf 18 ≤ 4))) &&
    (det != 16 || (a == 0 && b == 0 && c == 0 && d == 1 && e == 1 && f == 1))

private lemma gram4Check_all :
    ∀ a b c : Fin 2, ∀ d e f : Fin 3, gram4Check a b c d e f = true := by
  decide

/-- Exhaustive classification of all `216` normalized `4 × 4` `{-1, 0, 1}` Gram matrices whose
`3 × 3` principal minors and determinant are nonzero:
1. `det4 ∈ {4, 5, 8, 9, 12, 16}`;
2. if `det4 = 4`, some `3 × 3` minor is `4` and `countQuad4 ... 8 ≤ 16`;
3. if `det4 = 9`, some `3 × 3` minor is `6` and `countQuad4 ... 18 ≤ 4`;
4. if `det4 = 16`, all six off-diagonal entries vanish (`a = b = c = 0`, `d = e = f = 0`). -/
theorem gram4_classify (a b c : Fin 2) (d e f : Fin 3)
    (hmin : allMinors3NeZero (val2 a) (val2 b) (val2 c) (val3 d) (val3 e) (val3 f) = true)
    (hdet : det4 (val2 a) (val2 b) (val2 c) (val3 d) (val3 e) (val3 f) ≠ 0) :
    let xa := val2 a; let xb := val2 b; let xc := val2 c
    let xd := val3 d; let xe := val3 e; let xf := val3 f
    let det := det4 xa xb xc xd xe xf
    (det = 4 ∨ det = 5 ∨ det = 8 ∨ det = 9 ∨ det = 12 ∨ det = 16) ∧
    (det = 4 → hasMinor3Eq xa xb xc xd xe xf 4 = true ∧
      countQuad4 xa xb xc xd xe xf 8 ≤ 16) ∧
    (det = 9 → hasMinor3Eq xa xb xc xd xe xf 6 = true ∧
      countQuad4 xa xb xc xd xe xf 18 ≤ 4) ∧
    (det = 16 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 1 ∧ e = 1 ∧ f = 1) := by
  have h := gram4Check_all a b c d e f
  simp only [gram4Check, hmin, Bool.not_true, Bool.false_or, beq_iff_eq, hdet, ↓reduceIte,
    Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h4⟩, h9⟩, h16⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · tauto
  · intro heq
    rcases h4 with hne | hok
    · exact (hne heq).elim
    · exact hok
  · intro heq
    rcases h9 with hne | hok
    · exact (hne heq).elim
    · exact hok
  · intro heq
    rcases h16 with hne | ⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩, hf⟩
    · exact (hne heq).elim
    · exact ⟨ha, hb, hc, hd, he, hf⟩

end KappaPred.TraceGramData
