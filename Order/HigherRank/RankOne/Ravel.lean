module

public import Order.HigherRank.RankOne.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.Padics.Hensel

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Non-diffuseness of the 3-dimensional uniform pro-`5` group `SL₂¹(ℤ₅)`

The first congruence subgroup
`SL2PadicGamma1 5 = ker(SL₂(ℤ₅) → SL₂(ℤ/5ℤ))` contains an explicit 20-matrix ravel and is
therefore not diffuse.

## Proof architecture

1. **Cayley–Hamilton algebra over `ℤ[θ] / (θ⁴ - θ³ - θ² + θ - 1)`**: For any commutative ring `R`,
   any root `θ ∈ R` of `F(X) = X⁴ - X³ - X² + X - 1`, and any two matrices `A, B ∈ SL₂(R)` with
   traces `tr(A) = θ`, `tr(B) = 1 + 2θ - θ³`, and `tr(AB) = -1 + θ + θ² - θ³`, every word in
   `A, A⁻¹, B, B⁻¹` reduces via `2 × 2` Cayley–Hamilton identities to a `ℤ[θ]`-linear combination
   of `{I, A, B, AB}`. All 20 midpoint identities `W_i W_j⁻¹ W_i = W_k` are verified identically in
   this 4-dimensional algebra by kernel `decide` over `ℤ`.
2. **Hensel lifts in `ℤ₅`**: Two applications of Mathlib's `hensels_lemma` produce `θ ∈ ℤ₅`
   (lifting `2`, with `θ ≡ 12 (mod 125)`) and `q ∈ ℤ₅ˣ` (lifting `4`, with `q ≡ 14 (mod 25)` and
   `q⁻¹ ≡ 9 (mod 25)`) realizing `A, B ∈ SL₂(ℤ₅)` with those exact traces.
3. **Congruence and distinctness**: Reducing modulo `5` shows all 20 words lie in
   `SL2PadicGamma1 5`. Reducing modulo `25` via `PadicInt.toZModPow 2` shows all 20 matrices are
   already pairwise distinct in `SL₂(ℤ/25ℤ)`, certifying cardinality `20` and nontriviality of every
   midpoint translator `g = W_j W_i⁻¹ ≠ 1`.
-/

@[expose] public section

namespace Collision.BW14.Proof

open Matrix Polynomial

/-! ### Part 1: Computable `ℤ[θ] / (θ⁴ - θ³ - θ² + θ - 1)` and Cayley–Hamilton evaluator -/

/-- Elements of `ℤ[θ] / (θ⁴ - θ³ - θ² + θ - 1)` represented as 4-tuples `(c₀, c₁, c₂, c₃)`. -/
structure QPoly where
  /-- Constant coefficient. -/
  c0 : ℤ
  /-- Coefficient of `θ`. -/
  c1 : ℤ
  /-- Coefficient of `θ²`. -/
  c2 : ℤ
  /-- Coefficient of `θ³`. -/
  c3 : ℤ
  deriving DecidableEq

namespace QPoly

/-- Zero in `QPoly`. -/
def zero : QPoly := ⟨0, 0, 0, 0⟩

/-- One in `QPoly`. -/
def one : QPoly := ⟨1, 0, 0, 0⟩

/-- Addition in `QPoly`. -/
def add (p q : QPoly) : QPoly :=
  ⟨p.c0 + q.c0, p.c1 + q.c1, p.c2 + q.c2, p.c3 + q.c3⟩

/-- Subtraction in `QPoly`. -/
def sub (p q : QPoly) : QPoly :=
  ⟨p.c0 - q.c0, p.c1 - q.c1, p.c2 - q.c2, p.c3 - q.c3⟩

/-- Negation in `QPoly`. -/
def neg (p : QPoly) : QPoly :=
  ⟨-p.c0, -p.c1, -p.c2, -p.c3⟩

/-- Multiplication in `ℤ[θ] / (θ⁴ - θ³ - θ² + θ - 1)`, using
`θ⁴ = θ³ + θ² - θ + 1`, `θ⁵ = 2θ³ + 1`, and `θ⁶ = 2θ³ + 2θ² - θ + 2`. -/
def mul (p q : QPoly) : QPoly :=
  let d0 := p.c0 * q.c0
  let d1 := p.c0 * q.c1 + p.c1 * q.c0
  let d2 := p.c0 * q.c2 + p.c1 * q.c1 + p.c2 * q.c0
  let d3 := p.c0 * q.c3 + p.c1 * q.c2 + p.c2 * q.c1 + p.c3 * q.c0
  let d4 := p.c1 * q.c3 + p.c2 * q.c2 + p.c3 * q.c1
  let d5 := p.c2 * q.c3 + p.c3 * q.c2
  let d6 := p.c3 * q.c3
  ⟨d0 + d4 + d5 + 2 * d6,
   d1 - d4 - d6,
   d2 + d4 + 2 * d6,
   d3 + d4 + 2 * d5 + 2 * d6⟩

/-- Evaluation of a `QPoly` at an element `θ` of a commutative ring `R`. -/
def eval {R : Type*} [CommRing R] (θ : R) (p : QPoly) : R :=
  (p.c0 : R) + (p.c1 : R) * θ + (p.c2 : R) * θ ^ 2 + (p.c3 : R) * θ ^ 3

lemma eval_zero {R : Type*} [CommRing R] (θ : R) : eval θ zero = 0 := by
  simp [eval, zero]

lemma eval_one {R : Type*} [CommRing R] (θ : R) : eval θ one = 1 := by
  simp [eval, one]

lemma eval_add {R : Type*} [CommRing R] (θ : R) (p q : QPoly) :
    eval θ (add p q) = eval θ p + eval θ q := by
  simp only [eval, add, Int.cast_add]
  ring

lemma eval_sub {R : Type*} [CommRing R] (θ : R) (p q : QPoly) :
    eval θ (sub p q) = eval θ p - eval θ q := by
  simp only [eval, sub, Int.cast_sub]
  ring

lemma eval_neg {R : Type*} [CommRing R] (θ : R) (p : QPoly) :
    eval θ (neg p) = -eval θ p := by
  simp only [eval, neg, Int.cast_neg]
  ring

lemma eval_mul {R : Type*} [CommRing R] {θ : R}
    (hθ : θ ^ 4 - θ ^ 3 - θ ^ 2 + θ - 1 = 0) (p q : QPoly) :
    eval θ (mul p q) = eval θ p * eval θ q := by
  simp only [eval, mul, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  linear_combination
    (-(p.c1 * q.c3 + p.c2 * q.c2 + p.c3 * q.c1 : R)
      - (p.c2 * q.c3 + p.c3 * q.c2 : R) * (θ + 1)
      - (p.c3 * q.c3 : R) * (θ ^ 2 + θ + 2)) * hθ

/-- Multiplication by `x = θ` in `ℤ[θ] / (θ⁴ - θ³ - θ² + θ - 1)`. -/
def mulX (p : QPoly) : QPoly :=
  ⟨p.c3, p.c0 - p.c3, p.c1 + p.c3, p.c2 + p.c3⟩

/-- Multiplication by `y = 1 + 2θ - θ³` in `ℤ[θ] / (θ⁴ - θ³ - θ² + θ - 1)`. -/
def mulY (p : QPoly) : QPoly :=
  ⟨p.c0 - p.c1 - p.c2, 2 * p.c0 + 2 * p.c1 - p.c3, p.c1 + p.c2, -p.c0 - p.c1 + p.c3⟩

/-- Multiplication by `z = -1 + θ + θ² - θ³` in `ℤ[θ] / (θ⁴ - θ³ - θ² + θ - 1)`. -/
def mulZ (p : QPoly) : QPoly :=
  ⟨-p.c0 - p.c1, p.c0 - p.c2, p.c0 - p.c3, -p.c0⟩

lemma eval_mulX {R : Type*} [CommRing R] {θ : R}
    (hθ : θ ^ 4 - θ ^ 3 - θ ^ 2 + θ - 1 = 0) (p : QPoly) :
    eval θ (mulX p) = eval θ p * θ := by
  simp only [eval, mulX, Int.cast_add, Int.cast_sub]
  linear_combination -(p.c3 : R) * hθ

lemma eval_mulY {R : Type*} [CommRing R] {θ : R}
    (hθ : θ ^ 4 - θ ^ 3 - θ ^ 2 + θ - 1 = 0) (p : QPoly) :
    eval θ (mulY p) = eval θ p * (1 + 2 * θ - θ ^ 3) := by
  simp only [eval, mulY, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_mul, Int.cast_ofNat]
  linear_combination
    ((p.c1 : R) + (p.c2 : R) * (θ + 1) + (p.c3 : R) * (θ ^ 2 + θ)) * hθ

lemma eval_mulZ {R : Type*} [CommRing R] {θ : R}
    (hθ : θ ^ 4 - θ ^ 3 - θ ^ 2 + θ - 1 = 0) (p : QPoly) :
    eval θ (mulZ p) = eval θ p * (-1 + θ + θ ^ 2 - θ ^ 3) := by
  simp only [eval, mulZ, Int.cast_sub, Int.cast_neg]
  linear_combination ((p.c1 : R) + (p.c2 : R) * θ + (p.c3 : R) * θ ^ 2) * hθ

end QPoly

/-- Elements of the 4-dimensional Cayley–Hamilton algebra spanned by `{I, A, B, AB}` over
`ℤ[θ] / (F(θ))`. -/
structure CHMat where
  /-- Coefficient of `I`. -/
  k0 : QPoly
  /-- Coefficient of `A`. -/
  k1 : QPoly
  /-- Coefficient of `B`. -/
  k2 : QPoly
  /-- Coefficient of `AB`. -/
  k3 : QPoly
  deriving DecidableEq

/-- Generator letters of the 2-generator free group on `{a, b}`. -/
inductive Gen
  /-- Generator `a`. -/
  | a
  /-- Inverse generator `a⁻¹`. -/
  | ai
  /-- Generator `b`. -/
  | b
  /-- Inverse generator `b⁻¹`. -/
  | bi
  deriving DecidableEq

namespace Gen

/-- Formal inverse of a generator letter. -/
def inv : Gen → Gen
  | .a => .ai
  | .ai => .a
  | .b => .bi
  | .bi => .b

end Gen

/-- Formal inverse of a word in `List Gen`. -/
def invWord (w : List Gen) : List Gen :=
  (w.map Gen.inv).reverse

namespace CHMat

/-- Identity element `1 · I` in `CHMat`. -/
def one : CHMat := ⟨QPoly.one, QPoly.zero, QPoly.zero, QPoly.zero⟩

/-- Addition in `CHMat`. -/
def add (u v : CHMat) : CHMat :=
  ⟨QPoly.add u.k0 v.k0, QPoly.add u.k1 v.k1, QPoly.add u.k2 v.k2, QPoly.add u.k3 v.k3⟩

/-- Scalar multiplication by `QPoly` in `CHMat`. -/
def smul (c : QPoly) : CHMat → CHMat
  | ⟨k0, k1, k2, k3⟩ => ⟨QPoly.mul c k0, QPoly.mul c k1, QPoly.mul c k2, QPoly.mul c k3⟩

/-- Right multiplication by `A` in the Cayley–Hamilton basis `{I, A, B, AB}`
(using `z - x y = -θ` in `ℤ[θ] / (F(θ))`). -/
def mulA (u : CHMat) : CHMat :=
  ⟨QPoly.sub (QPoly.sub (QPoly.neg (QPoly.mulX u.k2)) (QPoly.mulY u.k3)) u.k1,
   QPoly.add (QPoly.add u.k0 (QPoly.mulX u.k1)) (QPoly.add (QPoly.mulY u.k2) (QPoly.mulZ u.k3)),
   QPoly.add (QPoly.mulX u.k2) u.k3,
   QPoly.neg u.k2⟩

/-- Right multiplication by `B` in the Cayley–Hamilton basis `{I, A, B, AB}`. -/
def mulB (u : CHMat) : CHMat :=
  ⟨QPoly.neg u.k2,
   QPoly.neg u.k3,
   QPoly.add u.k0 (QPoly.mulY u.k2),
   QPoly.add u.k1 (QPoly.mulY u.k3)⟩

/-- Direct right multiplication by `A⁻¹ = x · I - A` (avoiding redundant re-evaluation). -/
def mulAi (u : CHMat) : CHMat :=
  ⟨QPoly.add (QPoly.add (QPoly.mulX u.k0) u.k1) (QPoly.add (QPoly.mulX u.k2) (QPoly.mulY u.k3)),
   QPoly.sub (QPoly.sub (QPoly.neg u.k0) (QPoly.mulY u.k2)) (QPoly.mulZ u.k3),
   QPoly.neg u.k3,
   QPoly.add u.k2 (QPoly.mulX u.k3)⟩

/-- Direct right multiplication by `B⁻¹ = y · I - B` (avoiding redundant re-evaluation). -/
def mulBi (u : CHMat) : CHMat :=
  ⟨QPoly.add (QPoly.mulY u.k0) u.k2,
   QPoly.add (QPoly.mulY u.k1) u.k3,
   QPoly.neg u.k0,
   QPoly.neg u.k1⟩

/-- Multiplication of two elements in the 4-dimensional Cayley–Hamilton algebra. -/
def mul (u v : CHMat) : CHMat :=
  add (add (smul v.k0 u) (smul v.k1 (mulA u)))
    (add (smul v.k2 (mulB u)) (smul v.k3 (mulB (mulA u))))

/-- Step function for right multiplication by a single generator letter. -/
def step (u : CHMat) : Gen → CHMat
  | .a => mulA u
  | .ai => mulAi u
  | .b => mulB u
  | .bi => mulBi u

/-- Evaluate a word in `CHMat`. -/
def evalWord (w : List Gen) : CHMat :=
  w.foldl step one

/-- Interpret a `CHMat` as an actual `2 × 2` matrix over a commutative ring `R`. -/
def toMatrix {R : Type*} [CommRing R] (θ : R) (A B : Matrix (Fin 2) (Fin 2) R)
    (u : CHMat) : Matrix (Fin 2) (Fin 2) R :=
  QPoly.eval θ u.k0 • (1 : Matrix (Fin 2) (Fin 2) R) +
  QPoly.eval θ u.k1 • A +
  QPoly.eval θ u.k2 • B +
  QPoly.eval θ u.k3 • (A * B)

end CHMat

/-- Evaluate a generator letter in any group `G` given images `a, b : G`. -/
def evalGen {G : Type*} [Group G] (a b : G) : Gen → G
  | .a => a
  | .ai => a⁻¹
  | .b => b
  | .bi => b⁻¹

/-- Evaluate a word in any group `G` given images `a, b : G`. -/
def evalWordGroup {G : Type*} [Group G] (a b : G) (w : List Gen) : G :=
  w.foldl (fun acc g => acc * evalGen a b g) 1

lemma evalWordGroup_append {G : Type*} [Group G] (a b : G) (w₁ w₂ : List Gen) :
    evalWordGroup a b (w₁ ++ w₂) = evalWordGroup a b w₁ * evalWordGroup a b w₂ := by
  have hfold : ∀ (l : List Gen) (init : G),
      l.foldl (fun acc g => acc * evalGen a b g) init =
        init * l.foldl (fun acc g => acc * evalGen a b g) 1 := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons g gs ih =>
      intro init
      simp only [List.foldl_cons, one_mul]
      rw [ih (init * evalGen a b g), ih (evalGen a b g), mul_assoc]
  unfold evalWordGroup
  rw [List.foldl_append, hfold]

lemma evalWordGroup_invWord {G : Type*} [Group G] (a b : G) (w : List Gen) :
    evalWordGroup a b (invWord w) = (evalWordGroup a b w)⁻¹ := by
  induction w with
  | nil => simp [invWord, evalWordGroup]
  | cons g gs ih =>
    have hinv : invWord (g :: gs) = invWord gs ++ [Gen.inv g] := by
      simp [invWord]
    have hcons : evalWordGroup a b (g :: gs) = evalGen a b g * evalWordGroup a b gs := by
      simpa [evalWordGroup] using evalWordGroup_append a b [g] gs
    rw [hinv, evalWordGroup_append, ih, hcons, _root_.mul_inv_rev]
    cases g <;> simp [evalWordGroup, evalGen, Gen.inv]

lemma map_evalWordGroup {G H : Type*} [Group G] [Group H] (φ : G →* H)
    (a b : G) (w : List Gen) :
    φ (evalWordGroup a b w) = evalWordGroup (φ a) (φ b) w := by
  induction w with
  | nil => simp [evalWordGroup]
  | cons g gs ih =>
    have h1 : evalWordGroup a b (g :: gs) = evalGen a b g * evalWordGroup a b gs := by
      simpa [evalWordGroup] using evalWordGroup_append a b [g] gs
    have h2 : evalWordGroup (φ a) (φ b) (g :: gs) =
        evalGen (φ a) (φ b) g * evalWordGroup (φ a) (φ b) gs := by
      simpa [evalWordGroup] using evalWordGroup_append (φ a) (φ b) [g] gs
    rw [h1, h2, map_mul, ih]
    cases g <;> simp [evalGen]

/-! ### Elementary `2 × 2` Cayley–Hamilton identities for `SL₂(R)` -/

section CayleyHamilton

variable {R : Type*} [CommRing R]

private lemma sl2_sq (M : Matrix (Fin 2) (Fin 2) R) (hdet : M.det = 1) :
    M * M = M.trace • M - 1 := by
  rw [Matrix.det_fin_two] at hdet
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.diag]
  · linear_combination -hdet
  · ring
  · ring
  · linear_combination -hdet

private lemma sl2_inv_eq (M : Matrix.SpecialLinearGroup (Fin 2) R) :
    (M⁻¹ : Matrix.SpecialLinearGroup (Fin 2) R).1 =
      M.1.trace • (1 : Matrix (Fin 2) (Fin 2) R) - M.1 := by
  have hmul : M.1 * (M.1.trace • (1 : Matrix (Fin 2) (Fin 2) R) - M.1) = 1 := by
    rw [mul_sub, Matrix.mul_smul, mul_one, sl2_sq M.1 M.2]
    abel
  have hinv : (M⁻¹ : Matrix.SpecialLinearGroup (Fin 2) R).1 * M.1 = 1 :=
    congrArg Subtype.val (inv_mul_cancel M)
  calc
    (M⁻¹ : Matrix.SpecialLinearGroup (Fin 2) R).1
        = (M⁻¹ : Matrix.SpecialLinearGroup (Fin 2) R).1 * 1 := (mul_one _).symm
    _ = (M⁻¹ : Matrix.SpecialLinearGroup (Fin 2) R).1 *
          (M.1 * (M.1.trace • 1 - M.1)) := by rw [hmul]
    _ = ((M⁻¹ : Matrix.SpecialLinearGroup (Fin 2) R).1 * M.1) *
          (M.1.trace • 1 - M.1) := by rw [Matrix.mul_assoc]
    _ = M.1.trace • 1 - M.1 := by rw [hinv, one_mul]

private lemma sl2_mul_rev (A B : Matrix.SpecialLinearGroup (Fin 2) R) :
    B.1 * A.1 = ((A.1 * B.1).trace - A.1.trace * B.1.trace) • (1 : Matrix (Fin 2) (Fin 2) R) +
      B.1.trace • A.1 + A.1.trace • B.1 - A.1 * B.1 := by
  have hA : A.1.det = 1 := A.2
  have hB : B.1.det = 1 := B.2
  rw [Matrix.det_fin_two] at hA hB
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.diag] <;>
    ring

private lemma sl2_ab_mul_a (A B : Matrix.SpecialLinearGroup (Fin 2) R) :
    (A.1 * B.1) * A.1 = (-B.1.trace) • (1 : Matrix (Fin 2) (Fin 2) R) +
      (A.1 * B.1).trace • A.1 + B.1 := by
  have hA : A.1 * A.1 = A.1.trace • A.1 - 1 := sl2_sq A.1 A.2
  calc
    (A.1 * B.1) * A.1 = A.1 * (B.1 * A.1) := Matrix.mul_assoc _ _ _
    _ = A.1 * (((A.1 * B.1).trace - A.1.trace * B.1.trace) • (1 : Matrix (Fin 2) (Fin 2) R) +
          B.1.trace • A.1 + A.1.trace • B.1 - A.1 * B.1) := by rw [sl2_mul_rev]
    _ = ((A.1 * B.1).trace - A.1.trace * B.1.trace) • A.1 +
          B.1.trace • (A.1 * A.1) + A.1.trace • (A.1 * B.1) - (A.1 * A.1) * B.1 := by
          simp only [mul_sub, mul_add, Matrix.mul_smul, mul_one, Matrix.mul_assoc]
    _ = ((A.1 * B.1).trace - A.1.trace * B.1.trace) • A.1 +
          B.1.trace • (A.1.trace • A.1 - 1) + A.1.trace • (A.1 * B.1) -
          (A.1.trace • A.1 - 1) * B.1 := by rw [hA]
    _ = (-B.1.trace) • (1 : Matrix (Fin 2) (Fin 2) R) + (A.1 * B.1).trace • A.1 + B.1 := by
          simp only [smul_sub, sub_mul, Matrix.smul_mul, one_mul]
          module

private lemma sl2_ab_mul_b (A B : Matrix.SpecialLinearGroup (Fin 2) R) :
    (A.1 * B.1) * B.1 = (-1 : R) • A.1 + B.1.trace • (A.1 * B.1) := by
  calc
    (A.1 * B.1) * B.1 = A.1 * (B.1 * B.1) := Matrix.mul_assoc _ _ _
    _ = A.1 * (B.1.trace • B.1 - 1) := by rw [sl2_sq B.1 B.2]
    _ = (-1 : R) • A.1 + B.1.trace • (A.1 * B.1) := by
          simp only [mul_sub, Matrix.mul_smul, mul_one, neg_smul, one_smul]
          abel

/-- Bridge theorem: for any `A, B ∈ SL₂(R)` realizing the `m003(-4,3)` trace parameters at a root
`θ ∈ R` of `θ⁴ - θ³ - θ² + θ - 1 = 0`, every word in `A, A⁻¹, B, B⁻¹` evaluates to its image in
the 4-dimensional Cayley–Hamilton algebra `CHMat`, and `CHMat.mul` corresponds to matrix
multiplication. -/
private lemma chMat_mulA_toMatrix {θ : R}
    (hθ : θ ^ 4 - θ ^ 3 - θ ^ 2 + θ - 1 = 0)
    (A B : Matrix.SpecialLinearGroup (Fin 2) R)
    (htrA : A.1.trace = θ)
    (htrB : B.1.trace = 1 + 2 * θ - θ ^ 3)
    (htrAB : (A.1 * B.1).trace = -1 + θ + θ ^ 2 - θ ^ 3)
    (u : CHMat) :
    CHMat.toMatrix θ A.1 B.1 u * A.1 = CHMat.toMatrix θ A.1 B.1 (CHMat.mulA u) := by
  have hzxy : (A.1 * B.1).trace - A.1.trace * B.1.trace = -θ := by
    rw [htrA, htrB, htrAB]
    linear_combination hθ
  simp only [CHMat.toMatrix, CHMat.mulA, QPoly.eval_add, QPoly.eval_sub, QPoly.eval_neg,
    QPoly.eval_mulX hθ, QPoly.eval_mulY hθ, QPoly.eval_mulZ hθ]
  simp only [add_mul, Matrix.smul_mul, one_mul, sl2_sq A.1 A.2, sl2_mul_rev A B, sl2_ab_mul_a A B]
  rw [hzxy, htrA, htrB, htrAB]
  module

private lemma chMat_mulB_toMatrix {θ : R}
    (hθ : θ ^ 4 - θ ^ 3 - θ ^ 2 + θ - 1 = 0)
    (A B : Matrix.SpecialLinearGroup (Fin 2) R)
    (htrB : B.1.trace = 1 + 2 * θ - θ ^ 3)
    (u : CHMat) :
    CHMat.toMatrix θ A.1 B.1 u * B.1 = CHMat.toMatrix θ A.1 B.1 (CHMat.mulB u) := by
  simp only [CHMat.toMatrix, CHMat.mulB, QPoly.eval_add, QPoly.eval_neg, QPoly.eval_mulY hθ]
  simp only [add_mul, Matrix.smul_mul, one_mul, sl2_sq B.1 B.2, sl2_ab_mul_b A B, htrB]
  module

theorem chMat_mul_toMatrix {θ : R}
    (hθ : θ ^ 4 - θ ^ 3 - θ ^ 2 + θ - 1 = 0)
    (A B : Matrix.SpecialLinearGroup (Fin 2) R)
    (htrA : A.1.trace = θ)
    (htrB : B.1.trace = 1 + 2 * θ - θ ^ 3)
    (htrAB : (A.1 * B.1).trace = -1 + θ + θ ^ 2 - θ ^ 3)
    (u v : CHMat) :
    CHMat.toMatrix θ A.1 B.1 u * CHMat.toMatrix θ A.1 B.1 v =
      CHMat.toMatrix θ A.1 B.1 (CHMat.mul u v) := by
  have hadd : ∀ x y : CHMat,
      CHMat.toMatrix θ A.1 B.1 (CHMat.add x y) =
        CHMat.toMatrix θ A.1 B.1 x + CHMat.toMatrix θ A.1 B.1 y := by
    intro x y
    simp only [CHMat.toMatrix, CHMat.add, QPoly.eval_add]
    module
  have hsmul : ∀ (c : QPoly) (x : CHMat),
      CHMat.toMatrix θ A.1 B.1 (CHMat.smul c x) =
        QPoly.eval θ c • CHMat.toMatrix θ A.1 B.1 x := by
    intro c x
    simp only [CHMat.toMatrix, CHMat.smul, QPoly.eval_mul hθ]
    module
  rw [CHMat.mul, hadd, hadd, hadd, hsmul, hsmul, hsmul, hsmul,
    ← chMat_mulB_toMatrix hθ A B htrB (CHMat.mulA u),
    ← chMat_mulB_toMatrix hθ A B htrB u,
    ← chMat_mulA_toMatrix hθ A B htrA htrB htrAB u]
  nth_rw 2 [CHMat.toMatrix]
  simp only [mul_add, Matrix.mul_smul, mul_one, Matrix.mul_assoc]
  abel

theorem evalWordGroup_val_eq_toMatrix {θ : R}
    (hθ : θ ^ 4 - θ ^ 3 - θ ^ 2 + θ - 1 = 0)
    (A B : Matrix.SpecialLinearGroup (Fin 2) R)
    (htrA : A.1.trace = θ)
    (htrB : B.1.trace = 1 + 2 * θ - θ ^ 3)
    (htrAB : (A.1 * B.1).trace = -1 + θ + θ ^ 2 - θ ^ 3)
    (w : List Gen) :
    (evalWordGroup A B w).1 = CHMat.toMatrix θ A.1 B.1 (CHMat.evalWord w) := by
  have hstepA := chMat_mulA_toMatrix hθ A B htrA htrB htrAB
  have hstepB := chMat_mulB_toMatrix hθ A B htrB
  have hstep : ∀ (u : CHMat) (g : Gen),
      CHMat.toMatrix θ A.1 B.1 u * (evalGen A B g).1 =
        CHMat.toMatrix θ A.1 B.1 (CHMat.step u g) := by
    intro u g
    cases g with
    | a => exact hstepA u
    | b => exact hstepB u
    | ai =>
      change CHMat.toMatrix θ A.1 B.1 u * (A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) R).1 = _
      rw [sl2_inv_eq A, mul_sub, Matrix.mul_smul, mul_one, hstepA u, htrA]
      simp only [CHMat.step, CHMat.mulAi, CHMat.mulA, CHMat.toMatrix, QPoly.eval_add,
        QPoly.eval_sub, QPoly.eval_neg, QPoly.eval_mulX hθ, QPoly.eval_mulY hθ, QPoly.eval_mulZ hθ]
      module
    | bi =>
      change CHMat.toMatrix θ A.1 B.1 u * (B⁻¹ : Matrix.SpecialLinearGroup (Fin 2) R).1 = _
      rw [sl2_inv_eq B, mul_sub, Matrix.mul_smul, mul_one, hstepB u, htrB]
      simp only [CHMat.step, CHMat.mulBi, CHMat.mulB, CHMat.toMatrix, QPoly.eval_add,
        QPoly.eval_neg, QPoly.eval_mulY hθ]
      module
  have hfold : ∀ (l : List Gen) (m : Matrix.SpecialLinearGroup (Fin 2) R) (u : CHMat),
      m.1 = CHMat.toMatrix θ A.1 B.1 u →
      (l.foldl (fun acc g => acc * evalGen A B g) m).1 =
        CHMat.toMatrix θ A.1 B.1 (l.foldl CHMat.step u) := by
    intro l
    induction l with
    | nil => intro m u hmu; exact hmu
    | cons g gs ih =>
      intro m u hmu
      simp only [List.foldl_cons]
      apply ih
      change m.1 * (evalGen A B g).1 = _
      rw [hmu, hstep u g]
  apply hfold w 1 CHMat.one
  simp [CHMat.toMatrix, CHMat.one, QPoly.eval_one, QPoly.eval_zero]

end CayleyHamilton

/-! ### Part 2: Computable `2 × 2` matrices for `ZMod 5` and `ZMod 25` kernel checks -/

/-- Lightweight `2 × 2` matrix record for fast kernel computation over `ZMod m`. -/
structure Mat2 (R : Type*) where
  /-- Top-left entry. -/
  a : R
  /-- Top-right entry. -/
  b : R
  /-- Bottom-left entry. -/
  c : R
  /-- Bottom-right entry. -/
  d : R
  deriving DecidableEq

namespace Mat2

/-- Identity `2 × 2` matrix. -/
def one {R : Type*} [Zero R] [One R] : Mat2 R := ⟨1, 0, 0, 1⟩

/-- Multiplication of `2 × 2` matrices. -/
def mul {R : Type*} [Add R] [Mul R] (x y : Mat2 R) : Mat2 R :=
  ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d,
   x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩

/-- Inverse of a determinant-`1` `2 × 2` matrix. -/
def inv {R : Type*} [Neg R] (x : Mat2 R) : Mat2 R :=
  ⟨x.d, -x.b, -x.c, x.a⟩

/-- Conversion to `Matrix (Fin 2) (Fin 2) R`. -/
def toMatrix {R : Type*} (x : Mat2 R) : Matrix (Fin 2) (Fin 2) R :=
  !![x.a, x.b; x.c, x.d]

/-- Evaluate a word using `Mat2` operations. -/
def evalWord {R : Type*} [CommRing R] (A B : Mat2 R) (w : List Gen) : Mat2 R :=
  w.foldl (fun acc g =>
    match g with
    | .a => mul acc A
    | .ai => mul acc (inv A)
    | .b => mul acc B
    | .bi => mul acc (inv B)) one

lemma toMatrix_one {R : Type*} [Zero R] [One R] :
    (one : Mat2 R).toMatrix = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma toMatrix_mul {R : Type*} [CommRing R] (x y : Mat2 R) :
    (mul x y).toMatrix = x.toMatrix * y.toMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mul, toMatrix, Matrix.mul_apply, Fin.sum_univ_two]

lemma toMatrix_inv {R : Type*} [CommRing R] (M : Matrix.SpecialLinearGroup (Fin 2) R)
    (x : Mat2 R) (hx : M.1 = x.toMatrix) :
    (M⁻¹ : Matrix.SpecialLinearGroup (Fin 2) R).1 = (inv x).toMatrix := by
  rw [sl2_inv_eq M, hx]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [inv, toMatrix, Matrix.trace, Matrix.diag]

lemma evalWordGroup_eq_toMatrix {R : Type*} [CommRing R]
    (A B : Matrix.SpecialLinearGroup (Fin 2) R) (a b : Mat2 R)
    (hA : A.1 = a.toMatrix) (hB : B.1 = b.toMatrix) (w : List Gen) :
    (evalWordGroup A B w).1 = (evalWord a b w).toMatrix := by
  have hfold : ∀ (l : List Gen) (m : Matrix.SpecialLinearGroup (Fin 2) R) (x : Mat2 R),
      m.1 = x.toMatrix →
      (l.foldl (fun acc g => acc * evalGen A B g) m).1 =
        (l.foldl (fun acc g =>
          match g with
          | .a => mul acc a
          | .ai => mul acc (inv a)
          | .b => mul acc b
          | .bi => mul acc (inv b)) x).toMatrix := by
    intro l
    induction l with
    | nil => intro m x hmx; exact hmx
    | cons g gs ih =>
      intro m x hmx
      simp only [List.foldl_cons]
      apply ih
      cases g with
      | a =>
        change m.1 * A.1 = (mul x a).toMatrix
        rw [hmx, hA, toMatrix_mul]
      | ai =>
        change m.1 * (A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) R).1 = (mul x (inv a)).toMatrix
        rw [hmx, toMatrix_inv A a hA, toMatrix_mul]
      | b =>
        change m.1 * B.1 = (mul x b).toMatrix
        rw [hmx, hB, toMatrix_mul]
      | bi =>
        change m.1 * (B⁻¹ : Matrix.SpecialLinearGroup (Fin 2) R).1 = (mul x (inv b)).toMatrix
        rw [hmx, toMatrix_inv B b hB, toMatrix_mul]
  apply hfold w 1 one
  exact toMatrix_one.symm

end Mat2

/-! ### Part 3: The 20 ravel words and kernel-decided combinatorial checks -/

/-- The 20 words in `K₅⁽⁴⁾ ≤ π₁(m003(-4,3))` forming a ravel in `SL₂¹(ℤ₅)`. -/
def ravelWord : Fin 20 → List Gen :=
  ![[.b, .ai, .b, .a, .bi, .a],
    [.a, .bi, .a, .bi, .a, .a, .b],
    [.a, .a, .bi, .a, .bi, .ai, .ai, .bi, .a],
    [.ai, .bi, .a, .bi, .ai, .b, .a, .b],
    [.b, .ai, .bi, .a, .bi, .ai],
    [.b, .ai, .ai, .bi, .a, .bi, .a, .b],
    [],
    [.a, .a, .a, .bi, .a, .a, .b],
    [.a, .b, .ai, .b, .a, .a],
    [.a, .a, .b, .ai, .b, .a, .a, .b],
    [.a, .bi, .a, .bi, .a],
    [.ai, .b, .ai, .b, .a, .a, .bi, .a],
    [.a, .b, .ai, .b, .a, .a, .a, .b],
    [.a, .a, .b, .ai, .b, .ai, .bi, .a],
    [.ai, .bi, .a, .bi, .a, .bi, .a],
    [.ai, .ai, .bi, .a, .bi, .ai],
    [.a, .b],
    [.a, .a, .bi, .bi, .a],
    [.b, .ai, .bi, .a],
    [.a, .b, .a, .b]]

/-- Midpoint witnesses `(j, k)` for each word `i`, satisfying `j ≠ i` and `W_i W_j⁻¹ W_i = W_k`. -/
def ravelWitness : Fin 20 → Fin 20 × Fin 20 :=
  ![(18, 19), (7, 9), (13, 17), (12, 14), (3, 15),
    (4, 16), (8, 15), (2, 12), (10, 16), (5, 13),
    (3, 13), (6, 14), (1, 19), (8, 18), (0, 10),
    (5, 11), (6, 19), (0, 7), (9, 14), (16, 17)]

/-- Mod-`5` reduction of generator `A`. -/
def genA5 : Mat2 (ZMod 5) := ⟨1, 1, 0, 1⟩

/-- Mod-`5` reduction of generator `B`. -/
def genB5 : Mat2 (ZMod 5) := ⟨1, 4, 0, 1⟩

/-- Mod-`25` reduction of generator `A`. -/
def genA25 : Mat2 (ZMod (5 ^ 2)) := ⟨1, 1, 10, 11⟩

/-- Mod-`25` reduction of generator `B`. -/
def genB25 : Mat2 (ZMod (5 ^ 2)) := ⟨1, 14, 5, 21⟩

private lemma ravelWord_mod5_eq_one :
    ∀ i : Fin 20, Mat2.evalWord genA5 genB5 (ravelWord i) = Mat2.one := by
  decide

private lemma ravelWord_mod25_injective :
    ∀ i j : Fin 20,
      Mat2.evalWord genA25 genB25 (ravelWord i) = Mat2.evalWord genA25 genB25 (ravelWord j) →
        i = j := by
  decide

private lemma ravelWitness_ne : ∀ i : Fin 20, (ravelWitness i).1 ≠ i := by
  decide

/-- Explicit Cayley–Hamilton normal forms of the 20 ravel words (all entries in `[-2, 2]`). -/
def ravelCH (i : Fin 20) : CHMat :=
  match i.val with
  | 0 => ⟨⟨0, 2, 0, -1⟩, ⟨-1, 0, 0, 0⟩, ⟨1, -2, -1, 2⟩, ⟨1, 0, -1, 0⟩⟩
  | 1 => ⟨⟨0, 0, 1, 0⟩, ⟨0, -1, 0, 0⟩, ⟨2, 0, -1, 0⟩, ⟨0, -1, 0, 1⟩⟩
  | 2 => ⟨⟨0, -1, 0, 1⟩, ⟨-1, 1, 0, -1⟩, ⟨-1, 0, 1, 0⟩, ⟨-1, 2, 1, -1⟩⟩
  | 3 => ⟨⟨0, -1, 0, 1⟩, ⟨1, -1, -1, 0⟩, ⟨0, 2, 1, -1⟩, ⟨0, 0, 0, 0⟩⟩
  | 4 => ⟨⟨0, 1, 0, -1⟩, ⟨-1, 0, 1, 0⟩, ⟨1, -1, -1, 1⟩, ⟨0, 0, -1, 0⟩⟩
  | 5 => ⟨⟨1, -1, 0, 1⟩, ⟨0, 1, 0, -1⟩, ⟨-1, 0, 0, 0⟩, ⟨0, -1, 0, 1⟩⟩
  | 6 => ⟨⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩
  | 7 => ⟨⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨-1, 2, 1, -2⟩, ⟨2, -1, -1, 1⟩⟩
  | 8 => ⟨⟨0, 0, 0, 0⟩, ⟨0, 1, 0, -1⟩, ⟨0, 0, 1, 0⟩, ⟨0, -1, 0, 0⟩⟩
  | 9 => ⟨⟨0, -1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-1, 1, 1, 0⟩, ⟨-1, 1, 0, -1⟩⟩
  | 10 => ⟨⟨0, 0, 0, 0⟩, ⟨-1, 0, 1, 0⟩, ⟨0, -1, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩
  | 11 => ⟨⟨-1, -1, 0, 0⟩, ⟨1, -1, -1, 1⟩, ⟨1, 1, 0, 0⟩, ⟨-1, 1, 0, -1⟩⟩
  | 12 => ⟨⟨0, 1, 0, -1⟩, ⟨0, 0, 1, 0⟩, ⟨0, -2, 0, 1⟩, ⟨0, 1, 0, -1⟩⟩
  | 13 => ⟨⟨0, 1, 0, -1⟩, ⟨0, -1, 0, 1⟩, ⟨1, -2, -1, 1⟩, ⟨0, 0, 0, 0⟩⟩
  | 14 => ⟨⟨1, -1, -1, 1⟩, ⟨0, 2, 0, -1⟩, ⟨-2, 1, 1, -1⟩, ⟨0, -1, 0, 1⟩⟩
  | 15 => ⟨⟨-1, 1, 1, -1⟩, ⟨0, -1, 0, 1⟩, ⟨0, 0, -1, 0⟩, ⟨0, 1, 0, 0⟩⟩
  | 16 => ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩⟩
  | 17 => ⟨⟨1, -1, -1, 1⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-1, -2, 0, 1⟩⟩
  | 18 => ⟨⟨-1, 0, 1, 0⟩, ⟨1, -1, -1, 1⟩, ⟨1, 2, -1, -1⟩, ⟨0, 1, 0, 0⟩⟩
  | _ => ⟨⟨-1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-1, 1, 1, -1⟩⟩

/-- Explicit Cayley–Hamilton normal forms of the 20 inverse ravel words. -/
def ravelInvCH (i : Fin 20) : CHMat :=
  match i.val with
  | 0 => ⟨⟨3, -1, -2, 1⟩, ⟨1, 0, 0, 0⟩, ⟨-1, 2, 1, -2⟩, ⟨-1, 0, 1, 0⟩⟩
  | 1 => ⟨⟨4, 4, -2, -2⟩, ⟨0, 1, 0, 0⟩, ⟨-2, 0, 1, 0⟩, ⟨0, 1, 0, -1⟩⟩
  | 2 => ⟨⟨-4, -5, 1, 2⟩, ⟨1, -1, 0, 1⟩, ⟨1, 0, -1, 0⟩, ⟨1, -2, -1, 1⟩⟩
  | 3 => ⟨⟨-3, 5, 2, -3⟩, ⟨-1, 1, 1, 0⟩, ⟨0, -2, -1, 1⟩, ⟨0, 0, 0, 0⟩⟩
  | 4 => ⟨⟨3, 0, -2, 1⟩, ⟨1, 0, -1, 0⟩, ⟨-1, 1, 1, -1⟩, ⟨0, 0, 1, 0⟩⟩
  | 5 => ⟨⟨0, -2, -1, 1⟩, ⟨0, -1, 0, 1⟩, ⟨1, 0, 0, 0⟩, ⟨0, 1, 0, -1⟩⟩
  | 6 => ⟨⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩
  | 7 => ⟨⟨-5, 8, 4, -5⟩, ⟨-1, 0, 0, 0⟩, ⟨1, -2, -1, 2⟩, ⟨-2, 1, 1, -1⟩⟩
  | 8 => ⟨⟨-1, 1, 1, -1⟩, ⟨0, -1, 0, 1⟩, ⟨0, 0, -1, 0⟩, ⟨0, 1, 0, 0⟩⟩
  | 9 => ⟨⟨-3, -2, 2, 1⟩, ⟨0, 0, 0, 0⟩, ⟨1, -1, -1, 0⟩, ⟨1, -1, 0, 1⟩⟩
  | 10 => ⟨⟨1, -3, -1, 2⟩, ⟨1, 0, -1, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩
  | 11 => ⟨⟨0, 2, 1, -1⟩, ⟨-1, 1, 1, -1⟩, ⟨-1, -1, 0, 0⟩, ⟨1, -1, 0, 1⟩⟩
  | 12 => ⟨⟨1, -4, -1, 3⟩, ⟨0, 0, -1, 0⟩, ⟨0, 2, 0, -1⟩, ⟨0, -1, 0, 1⟩⟩
  | 13 => ⟨⟨5, -3, -3, 2⟩, ⟨0, 1, 0, -1⟩, ⟨-1, 2, 1, -1⟩, ⟨0, 0, 0, 0⟩⟩
  | 14 => ⟨⟨-3, -1, 1, 0⟩, ⟨0, -2, 0, 1⟩, ⟨2, -1, -1, 1⟩, ⟨0, 1, 0, -1⟩⟩
  | 15 => ⟨⟨0, 0, 0, 0⟩, ⟨0, 1, 0, -1⟩, ⟨0, 0, 1, 0⟩, ⟨0, -1, 0, 0⟩⟩
  | 16 => ⟨⟨-1, 1, 1, -1⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩⟩
  | 17 => ⟨⟨4, -2, -3, 2⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 2, 0, -1⟩⟩
  | 18 => ⟨⟨-1, 7, 2, -4⟩, ⟨-1, 1, 1, -1⟩, ⟨-1, -2, 1, 1⟩, ⟨0, -1, 0, 0⟩⟩
  | _ => ⟨⟨-1, -2, 0, 1⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, -1, -1, 1⟩⟩

private lemma ravelCH_eq (i : Fin 20) : CHMat.evalWord (ravelWord i) = ravelCH i := by
  fin_cases i <;> decide

private lemma ravelInvCH_eq (i : Fin 20) :
    CHMat.evalWord (invWord (ravelWord i)) = ravelInvCH i := by
  fin_cases i <;> decide

private lemma ravelWitness_mid0 :
    CHMat.mul (ravelCH 0) (ravelInvCH (ravelWitness 0).1) =
      CHMat.mul (ravelCH (ravelWitness 0).2) (ravelInvCH 0) := by decide
private lemma ravelWitness_mid1 :
    CHMat.mul (ravelCH 1) (ravelInvCH (ravelWitness 1).1) =
      CHMat.mul (ravelCH (ravelWitness 1).2) (ravelInvCH 1) := by decide
private lemma ravelWitness_mid2 :
    CHMat.mul (ravelCH 2) (ravelInvCH (ravelWitness 2).1) =
      CHMat.mul (ravelCH (ravelWitness 2).2) (ravelInvCH 2) := by decide
private lemma ravelWitness_mid3 :
    CHMat.mul (ravelCH 3) (ravelInvCH (ravelWitness 3).1) =
      CHMat.mul (ravelCH (ravelWitness 3).2) (ravelInvCH 3) := by decide
private lemma ravelWitness_mid4 :
    CHMat.mul (ravelCH 4) (ravelInvCH (ravelWitness 4).1) =
      CHMat.mul (ravelCH (ravelWitness 4).2) (ravelInvCH 4) := by decide
private lemma ravelWitness_mid5 :
    CHMat.mul (ravelCH 5) (ravelInvCH (ravelWitness 5).1) =
      CHMat.mul (ravelCH (ravelWitness 5).2) (ravelInvCH 5) := by decide
private lemma ravelWitness_mid6 :
    CHMat.mul (ravelCH 6) (ravelInvCH (ravelWitness 6).1) =
      CHMat.mul (ravelCH (ravelWitness 6).2) (ravelInvCH 6) := by decide
private lemma ravelWitness_mid7 :
    CHMat.mul (ravelCH 7) (ravelInvCH (ravelWitness 7).1) =
      CHMat.mul (ravelCH (ravelWitness 7).2) (ravelInvCH 7) := by decide
private lemma ravelWitness_mid8 :
    CHMat.mul (ravelCH 8) (ravelInvCH (ravelWitness 8).1) =
      CHMat.mul (ravelCH (ravelWitness 8).2) (ravelInvCH 8) := by decide
private lemma ravelWitness_mid9 :
    CHMat.mul (ravelCH 9) (ravelInvCH (ravelWitness 9).1) =
      CHMat.mul (ravelCH (ravelWitness 9).2) (ravelInvCH 9) := by decide
private lemma ravelWitness_mid10 :
    CHMat.mul (ravelCH 10) (ravelInvCH (ravelWitness 10).1) =
      CHMat.mul (ravelCH (ravelWitness 10).2) (ravelInvCH 10) := by decide
private lemma ravelWitness_mid11 :
    CHMat.mul (ravelCH 11) (ravelInvCH (ravelWitness 11).1) =
      CHMat.mul (ravelCH (ravelWitness 11).2) (ravelInvCH 11) := by decide
private lemma ravelWitness_mid12 :
    CHMat.mul (ravelCH 12) (ravelInvCH (ravelWitness 12).1) =
      CHMat.mul (ravelCH (ravelWitness 12).2) (ravelInvCH 12) := by decide
private lemma ravelWitness_mid13 :
    CHMat.mul (ravelCH 13) (ravelInvCH (ravelWitness 13).1) =
      CHMat.mul (ravelCH (ravelWitness 13).2) (ravelInvCH 13) := by decide
private lemma ravelWitness_mid14 :
    CHMat.mul (ravelCH 14) (ravelInvCH (ravelWitness 14).1) =
      CHMat.mul (ravelCH (ravelWitness 14).2) (ravelInvCH 14) := by decide
private lemma ravelWitness_mid15 :
    CHMat.mul (ravelCH 15) (ravelInvCH (ravelWitness 15).1) =
      CHMat.mul (ravelCH (ravelWitness 15).2) (ravelInvCH 15) := by decide
private lemma ravelWitness_mid16 :
    CHMat.mul (ravelCH 16) (ravelInvCH (ravelWitness 16).1) =
      CHMat.mul (ravelCH (ravelWitness 16).2) (ravelInvCH 16) := by decide
private lemma ravelWitness_mid17 :
    CHMat.mul (ravelCH 17) (ravelInvCH (ravelWitness 17).1) =
      CHMat.mul (ravelCH (ravelWitness 17).2) (ravelInvCH 17) := by decide
private lemma ravelWitness_mid18 :
    CHMat.mul (ravelCH 18) (ravelInvCH (ravelWitness 18).1) =
      CHMat.mul (ravelCH (ravelWitness 18).2) (ravelInvCH 18) := by decide
private lemma ravelWitness_mid19 :
    CHMat.mul (ravelCH 19) (ravelInvCH (ravelWitness 19).1) =
      CHMat.mul (ravelCH (ravelWitness 19).2) (ravelInvCH 19) := by decide

private lemma ravelWitness_midpoint_ch_tbl (i : Fin 20) :
    CHMat.mul (ravelCH i) (ravelInvCH (ravelWitness i).1) =
      CHMat.mul (ravelCH (ravelWitness i).2) (ravelInvCH i) := by
  fin_cases i
  · exact ravelWitness_mid0
  · exact ravelWitness_mid1
  · exact ravelWitness_mid2
  · exact ravelWitness_mid3
  · exact ravelWitness_mid4
  · exact ravelWitness_mid5
  · exact ravelWitness_mid6
  · exact ravelWitness_mid7
  · exact ravelWitness_mid8
  · exact ravelWitness_mid9
  · exact ravelWitness_mid10
  · exact ravelWitness_mid11
  · exact ravelWitness_mid12
  · exact ravelWitness_mid13
  · exact ravelWitness_mid14
  · exact ravelWitness_mid15
  · exact ravelWitness_mid16
  · exact ravelWitness_mid17
  · exact ravelWitness_mid18
  · exact ravelWitness_mid19

private lemma ravelWitness_midpoint_ch (i : Fin 20) :
    CHMat.mul (CHMat.evalWord (ravelWord i))
        (CHMat.evalWord (invWord (ravelWord (ravelWitness i).1))) =
      CHMat.mul (CHMat.evalWord (ravelWord (ravelWitness i).2))
        (CHMat.evalWord (invWord (ravelWord i))) := by
  rw [ravelCH_eq, ravelInvCH_eq, ravelCH_eq, ravelInvCH_eq]
  exact ravelWitness_midpoint_ch_tbl i

private lemma zmod125_root_unique (a : ZMod (5 ^ 3))
    (h : (2 + 5 * a) ^ 4 - (2 + 5 * a) ^ 3 - (2 + 5 * a) ^ 2 + (2 + 5 * a) - 1 = 0) :
    2 + 5 * a = (12 : ZMod (5 ^ 3)) := by
  have h125 : (125 : ZMod (5 ^ 3)) = 0 := rfl
  let d : ZMod (5 ^ 3) := a - 2
  have ha : 2 + 5 * a = 12 + 5 * d := by dsimp [d]; ring
  rw [ha] at h ⊢
  have h1 : 35 * d + 50 * d ^ 2 = 0 := by
    linear_combination h - (151 + 258 * d + 165 * d ^ 2 + 47 * d ^ 3 + 5 * d ^ 4) * h125
  have h2 : 25 * d = 0 := by
    linear_combination 15 * h1 - (4 * d + 6 * d ^ 2) * h125
  have h3 : 5 * d = 0 := by
    linear_combination -2 * h1 + (3 + 4 * d) * h2
  linear_combination h3

private lemma zmod25_q_unique :
    ∀ s : ZMod (5 ^ 2),
      (2 : ZMod (5 ^ 2)) * (4 + 5 * s) ^ 2 + (-3434 : ZMod (5 ^ 2)) * (4 + 5 * s) +
          (-341 : ZMod (5 ^ 2)) = 0 →
        4 + 5 * s = (14 : ZMod (5 ^ 2)) := by
  decide

private lemma zmod25_inv14_unique :
    ∀ x : ZMod (5 ^ 2), (14 : ZMod (5 ^ 2)) * x = 1 → x = (9 : ZMod (5 ^ 2)) := by
  decide

private lemma zmod5_inv4_unique :
    ∀ x : ZMod 5, (4 : ZMod 5) * x = 1 → x = (4 : ZMod 5) := by
  decide

private lemma zmod5_F2 : (2 : ZMod 5) ^ 4 - 2 ^ 3 - 2 ^ 2 + 2 - 1 = 0 := by decide
private lemma zmod5_Fd2 : (4 : ZMod 5) * 2 ^ 3 - 3 * 2 ^ 2 - 2 * 2 + 1 ≠ 0 := by decide
private lemma zmod5_five : (5 : ZMod 5) = 0 := by decide
private lemma zmod5_four_ne : (4 : ZMod 5) ≠ 0 := by decide
private lemma zmod5_G4 :
    (2 : ZMod 5) * 4 ^ 2 + (-7 * 2 - 55 * 2 ^ 2 - 150 * 2 ^ 3 - 125 * 2 ^ 4) * 4 +
      (-1 - 10 * 2 - 30 * 2 ^ 2 - 25 * 2 ^ 3) = 0 := by decide
private lemma zmod5_Gd4 :
    (2 : ZMod 5) * 2 * 4 + (-7 * 2 - 55 * 2 ^ 2 - 150 * 2 ^ 3 - 125 * 2 ^ 4) ≠ 0 := by decide
private lemma zmod5_a11 : (2 : ZMod 5) - 1 = 1 := by decide
private lemma zmod5_b10 : (1 : ZMod 5) + 2 * 2 - 2 ^ 3 - 2 = 0 := by decide
private lemma zmod5_b11 : (1 : ZMod 5) + 2 * 2 - 2 ^ 3 - 1 = 1 := by decide
private lemma zmod25_a10 : (12 : ZMod 25) - 2 = 10 := by decide
private lemma zmod25_a11 : (12 : ZMod 25) - 1 = 11 := by decide
private lemma zmod25_b10 : ((1 : ZMod 25) + 2 * 12 - 12 ^ 3 - 2) * 9 = 5 := by decide
private lemma zmod25_b11 : (1 : ZMod 25) + 2 * 12 - 12 ^ 3 - 1 = 21 := by decide

/-! ### Part 4: Hensel lifts in `ℤ₅` and the `SL₂(ℤ₅)` realization -/

section PadicLift

variable [Fact (Nat.Prime 5)]

private lemma toZMod_eq_zero_iff_norm_lt_one (x : ℤ_[5]) :
    PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
  have hker : PadicInt.toZMod x = 0 ↔ x ∈ IsLocalRing.maximalIdeal ℤ_[5] := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod]
  rw [hker, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PadicInt.isUnit_iff]
  exact ⟨fun h => lt_of_le_of_ne (PadicInt.norm_le_one x) h, fun h => ne_of_lt h⟩

private lemma toZMod_ne_zero_iff_norm_eq_one (x : ℤ_[5]) :
    PadicInt.toZMod x ≠ 0 ↔ ‖x‖ = 1 := by
  rw [ne_eq, toZMod_eq_zero_iff_norm_lt_one]
  exact ⟨fun h => le_antisymm (PadicInt.norm_le_one x) (not_lt.mp h), fun h => by linarith⟩

/-- Simple-root Hensel lift in `ℤ_[5]` stated via `PadicInt.toZMod`. -/
private lemma padic_hensel_simple (F : Polynomial ℤ_[5]) (a : ℤ_[5])
    (h0 : PadicInt.toZMod (F.aeval a) = 0)
    (h1 : PadicInt.toZMod (F.derivative.aeval a) ≠ 0) :
    ∃ z : ℤ_[5], F.aeval z = 0 ∧ ‖z - a‖ < 1 := by
  have hnorm0 : ‖F.aeval a‖ < 1 := (toZMod_eq_zero_iff_norm_lt_one _).mp h0
  have hnorm1 : ‖F.derivative.aeval a‖ = 1 := (toZMod_ne_zero_iff_norm_eq_one _).mp h1
  have hcond : ‖F.aeval a‖ < ‖F.derivative.aeval a‖ ^ 2 := by
    rw [hnorm1, one_pow]
    exact hnorm0
  obtain ⟨z, hz0, hzd, -, -⟩ := hensels_lemma hcond
  exact ⟨z, hz0, hnorm1 ▸ hzd⟩

/-- Existence of `θ, q, qi ∈ ℤ₅` realizing the `m003(-4,3)` representation in `SL₂(ℤ₅)` with
explicit reductions modulo `5` and `25`. -/
private lemma exists_padic_params :
    ∃ (θ q qi : ℤ_[5]),
      θ ^ 4 - θ ^ 3 - θ ^ 2 + θ - 1 = 0 ∧
      q * qi = 1 ∧
      (θ - 2) * q ^ 2 +
        (1 + (θ - 1) * (1 + 2 * θ - θ ^ 3 - 1) - (-1 + θ + θ ^ 2 - θ ^ 3)) * q +
        (1 + 2 * θ - θ ^ 3 - 2) = 0 ∧
      PadicInt.toZMod θ = 2 ∧
      PadicInt.toZMod q = 4 ∧
      PadicInt.toZMod qi = 4 ∧
      PadicInt.toZModPow 2 θ = 12 ∧
      PadicInt.toZModPow 2 q = 14 ∧
      PadicInt.toZModPow 2 qi = 9 := by
  -- Step 1: Lift θ ≡ 2 (mod 5) solving F(θ) = θ⁴ - θ³ - θ² + θ - 1 = 0.
  let F : Polynomial ℤ_[5] := X ^ 4 - X ^ 3 - X ^ 2 + X - 1
  have hFderiv : F.derivative = 4 * X ^ 3 - 3 * X ^ 2 - 2 * X + 1 := by
    simp [F, derivative_sub, derivative_add, derivative_pow, derivative_X, derivative_one,
      Polynomial.C_ofNat]
  have hF2 : PadicInt.toZMod (F.aeval (2 : ℤ_[5])) = 0 := by
    simp only [F, map_sub, map_add, map_pow, aeval_X, map_one, map_ofNat]
    exact zmod5_F2
  have hFd2 : PadicInt.toZMod (F.derivative.aeval (2 : ℤ_[5])) ≠ 0 := by
    rw [hFderiv]
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_one, map_ofNat]
    exact zmod5_Fd2
  obtain ⟨θ, hθ_eval, hθ_dist⟩ := padic_hensel_simple F 2 hF2 hFd2
  have hθ_eq : θ ^ 4 - θ ^ 3 - θ ^ 2 + θ - 1 = 0 := by
    simpa [F] using hθ_eval
  -- Deduce θ ≡ 12 (mod 125) and write θ = 12 + 125 * v, u = 2 + 25 * v.
  obtain ⟨w, hw⟩ := (PadicInt.norm_lt_one_iff_dvd (θ - 2)).mp hθ_dist
  have hθ_w : θ = 2 + 5 * w := by
    have : θ - 2 = 5 * w := by simpa using hw
    linear_combination this
  have hθ_125 : PadicInt.toZModPow 3 θ = 12 := by
    have hpoly :
        (PadicInt.toZModPow 3 θ) ^ 4 - (PadicInt.toZModPow 3 θ) ^ 3 -
          (PadicInt.toZModPow 3 θ) ^ 2 + PadicInt.toZModPow 3 θ - 1 = 0 := by
      have := congrArg (PadicInt.toZModPow 3) hθ_eq
      simpa [map_sub, map_add, map_pow] using this
    have hform : PadicInt.toZModPow 3 θ = 2 + 5 * PadicInt.toZModPow 3 w := by
      have := congrArg (PadicInt.toZModPow 3) hθ_w
      simpa [map_add, map_mul, map_ofNat] using this
    rw [hform] at hpoly ⊢
    exact zmod125_root_unique (PadicInt.toZModPow 3 w) hpoly
  have hker3 : θ - 12 ∈ Ideal.span {((5 : ℕ) : ℤ_[5]) ^ 3} := by
    rw [← PadicInt.ker_toZModPow 3, RingHom.mem_ker, map_sub, hθ_125, map_ofNat, sub_self]
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hker3
  have hθ_v : θ = 12 + 125 * v := by
    have hv' : θ - 12 = 5 ^ 3 * v := by simpa using hv
    linear_combination hv'
  let u : ℤ_[5] := 2 + 25 * v
  have hθ_u : θ = 2 + 5 * u := by
    dsimp [u]
    linear_combination hθ_v
  have h5_mod5 : PadicInt.toZMod (5 : ℤ_[5]) = 0 := by
    rw [map_ofNat]
    exact zmod5_five
  have h25_mod25 : PadicInt.toZModPow 2 (25 : ℤ_[5]) = 0 := by
    rw [map_ofNat]
    exact (by decide : (25 : ZMod (5 ^ 2)) = 0)
  have hθ_mod5 : PadicInt.toZMod θ = 2 := by
    rw [hθ_u, map_add, map_mul, h5_mod5, zero_mul, add_zero, map_ofNat]
  have hθ_mod25 : PadicInt.toZModPow 2 θ = 12 := by
    rw [hθ_v, show (125 : ℤ_[5]) * v = 25 * (5 * v) by ring, map_add, map_mul, h25_mod25,
      zero_mul, add_zero, map_ofNat]
  have hu_mod25 : PadicInt.toZModPow 2 u = 2 := by
    dsimp [u]
    rw [map_add, map_mul, h25_mod25, zero_mul, add_zero, map_ofNat]
  have hu_mod5 : PadicInt.toZMod u = 2 := by
    dsimp [u]
    rw [show (25 : ℤ_[5]) * v = 5 * (5 * v) by ring, map_add, map_mul, h5_mod5, zero_mul,
      add_zero, map_ofNat]
  -- Step 2: Lift q ≡ 4 (mod 5) solving A₅(u) q² + B₅(u) q + C₅(u) = 0.
  let A5 : ℤ_[5] := u
  let B5 : ℤ_[5] := -7 * u - 55 * u ^ 2 - 150 * u ^ 3 - 125 * u ^ 4
  let C5 : ℤ_[5] := -1 - 10 * u - 30 * u ^ 2 - 25 * u ^ 3
  let G : Polynomial ℤ_[5] := C A5 * X ^ 2 + C B5 * X + C C5
  have hGderiv : G.derivative = C (2 * A5) * X + C B5 := by
    simp [G, derivative_add, derivative_mul, derivative_C, derivative_pow, derivative_X,
      Polynomial.C_ofNat]
    ring
  have hG4 : PadicInt.toZMod (G.aeval (4 : ℤ_[5])) = 0 := by
    have hGeval : G.aeval (4 : ℤ_[5]) = A5 * 4 ^ 2 + B5 * 4 + C5 := by
      simp [G]
    rw [hGeval]
    dsimp [A5, B5, C5]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, hu_mod5]
    exact zmod5_G4
  have hGd4 : PadicInt.toZMod (G.derivative.aeval (4 : ℤ_[5])) ≠ 0 := by
    have hGdeval : G.derivative.aeval (4 : ℤ_[5]) = 2 * A5 * 4 + B5 := by
      rw [hGderiv]; simp
    rw [hGdeval]
    dsimp [A5, B5]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hu_mod5]
    exact zmod5_Gd4
  obtain ⟨q, hq_eval, hq_dist⟩ := padic_hensel_simple G 4 hG4 hGd4
  have hq_eq : A5 * q ^ 2 + B5 * q + C5 = 0 := by
    simpa [G] using hq_eval
  have hq_trace :
      (θ - 2) * q ^ 2 +
        (1 + (θ - 1) * (1 + 2 * θ - θ ^ 3 - 1) - (-1 + θ + θ ^ 2 - θ ^ 3)) * q +
        (1 + 2 * θ - θ ^ 3 - 2) = 0 := by
    rw [hθ_u]
    linear_combination 5 * hq_eq
  obtain ⟨s, hs⟩ := (PadicInt.norm_lt_one_iff_dvd (q - 4)).mp hq_dist
  have hq_s : q = 4 + 5 * s := by
    have : q - 4 = 5 * s := by simpa using hs
    linear_combination this
  have hq_mod5 : PadicInt.toZMod q = 4 := by
    rw [hq_s, map_add, map_mul, h5_mod5, zero_mul, add_zero, map_ofNat]
  have hq_mod25 : PadicInt.toZModPow 2 q = 14 := by
    have hpoly :
        (2 : ZMod (5 ^ 2)) * (PadicInt.toZModPow 2 q) ^ 2 +
          (-3434 : ZMod (5 ^ 2)) * PadicInt.toZModPow 2 q + (-341 : ZMod (5 ^ 2)) = 0 := by
      have h0 := congrArg (PadicInt.toZModPow 2) hq_eq
      have hA5 : PadicInt.toZModPow 2 A5 = 2 := by
        dsimp [A5]; exact hu_mod25
      have hB5 : PadicInt.toZModPow 2 B5 = (-3434 : ZMod (5 ^ 2)) := by
        dsimp [B5]
        simp only [map_sub, map_mul, map_pow, map_neg, map_ofNat, hu_mod25]
        exact (by decide :
          (-7 : ZMod (5 ^ 2)) * 2 - 55 * 2 ^ 2 - 150 * 2 ^ 3 - 125 * 2 ^ 4 = -3434)
      have hC5 : PadicInt.toZModPow 2 C5 = (-341 : ZMod (5 ^ 2)) := by
        dsimp [C5]
        simp only [map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, hu_mod25]
        exact (by decide :
          (-1 : ZMod (5 ^ 2)) - 10 * 2 - 30 * 2 ^ 2 - 25 * 2 ^ 3 = -341)
      simp only [map_add, map_mul, map_pow, map_zero, hA5, hB5, hC5] at h0
      exact h0
    have hform : PadicInt.toZModPow 2 q = 4 + 5 * PadicInt.toZModPow 2 s := by
      have := congrArg (PadicInt.toZModPow 2) hq_s
      simpa [map_add, map_mul, map_ofNat] using this
    rw [hform] at hpoly ⊢
    exact zmod25_q_unique (PadicInt.toZModPow 2 s) hpoly
  -- Step 3: Invert q in ℤ_[5] since toZMod q = 4 ≠ 0.
  have hq_unit : IsUnit q := by
    rw [PadicInt.isUnit_iff, ← toZMod_ne_zero_iff_norm_eq_one, hq_mod5]
    exact zmod5_four_ne
  obtain ⟨qu, rfl⟩ := hq_unit
  let qi : ℤ_[5] := (qu⁻¹ : ℤ_[5]ˣ)
  have hq_qi : (qu : ℤ_[5]) * qi = 1 := qu.mul_inv
  have hqi_mod5 : PadicInt.toZMod qi = 4 := by
    have h1 := congrArg PadicInt.toZMod hq_qi
    rw [map_mul, hq_mod5, map_one] at h1
    exact zmod5_inv4_unique _ h1
  have hqi_mod25 : PadicInt.toZModPow 2 qi = 9 := by
    have h1 := congrArg (PadicInt.toZModPow 2) hq_qi
    rw [map_mul, hq_mod25, map_one] at h1
    exact zmod25_inv14_unique _ h1
  exact ⟨θ, qu, qi, hθ_eq, hq_qi, hq_trace, hθ_mod5, hq_mod5, hqi_mod5,
    hθ_mod25, hq_mod25, hqi_mod25⟩

/-- The 3-dimensional uniform pro-`5` group `SL₂¹(ℤ₅)` contains an
explicit 20-matrix ravel. -/
theorem sl2PadicGamma1_five_exists_ravel :
    ∃ A : Finset (SL2PadicGamma1 5), Collision.IsRavel A ∧ A.card = 20 := by
  classical
  obtain ⟨θ, q, qi, hθ, hqqi, hqtr, hθ5, hq5, hqi5, hθ25, hq25, hqi25⟩ := exists_padic_params
  let x : ℤ_[5] := θ
  let y : ℤ_[5] := 1 + 2 * θ - θ ^ 3
  let z : ℤ_[5] := -1 + θ + θ ^ 2 - θ ^ 3
  let matA : Matrix.SpecialLinearGroup (Fin 2) ℤ_[5] :=
    ⟨!![1, 1; x - 2, x - 1], by
      rw [Matrix.det_fin_two]
      simp; ring⟩
  let matB : Matrix.SpecialLinearGroup (Fin 2) ℤ_[5] :=
    ⟨!![1, q; (y - 2) * qi, y - 1], by
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      calc
        1 * (y - 1) - q * ((y - 2) * qi) = (y - 1) - (y - 2) * (q * qi) := by ring
        _ = 1 := by rw [hqqi]; ring⟩
  -- Trace identities for the Cayley–Hamilton bridge.
  have htrA : matA.1.trace = θ := by
    simp [matA, x, Matrix.trace, Matrix.diag]
  have htrB : matB.1.trace = 1 + 2 * θ - θ ^ 3 := by
    simp [matB, y, Matrix.trace, Matrix.diag]
  have htrAB : (matA.1 * matB.1).trace = -1 + θ + θ ^ 2 - θ ^ 3 := by
    have hmul : q * ((matA.1 * matB.1).trace - z) = 0 := by
      simp only [matA, matB, x, y, z, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      calc
        q * (1 * 1 + 1 * ((1 + 2 * θ - θ ^ 3 - 2) * qi) +
              ((θ - 2) * q + (θ - 1) * (1 + 2 * θ - θ ^ 3 - 1)) -
              (-1 + θ + θ ^ 2 - θ ^ 3))
            = (θ - 2) * q ^ 2 +
              (1 + (θ - 1) * (1 + 2 * θ - θ ^ 3 - 1) - (-1 + θ + θ ^ 2 - θ ^ 3)) * q +
              (1 + 2 * θ - θ ^ 3 - 2) * (q * qi) := by ring
        _ = 0 := by rw [hqqi, mul_one]; exact hqtr
    have hsub : (matA.1 * matB.1).trace - z = 0 := by
      calc
        (matA.1 * matB.1).trace - z = (q * qi) * ((matA.1 * matB.1).trace - z) := by
          rw [hqqi, one_mul]
        _ = qi * (q * ((matA.1 * matB.1).trace - z)) := by ring
        _ = 0 := by rw [hmul, mul_zero]
    exact sub_eq_zero.mp hsub
  -- Reductions modulo 5 and modulo 25.
  let φ5 : Matrix.SpecialLinearGroup (Fin 2) ℤ_[5] →* Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) :=
    Matrix.SpecialLinearGroup.map (PadicInt.toZMod : ℤ_[5] →+* ZMod 5)
  let φ25 :
      Matrix.SpecialLinearGroup (Fin 2) ℤ_[5] →*
        Matrix.SpecialLinearGroup (Fin 2) (ZMod (5 ^ 2)) :=
    Matrix.SpecialLinearGroup.map (PadicInt.toZModPow 2 : ℤ_[5] →+* ZMod (5 ^ 2))
  have hA5 : (φ5 matA).1 = genA5.toMatrix := by
    change matA.1.map PadicInt.toZMod = genA5.toMatrix
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matA, x, genA5, Mat2.toMatrix, hθ5, map_ofNat, zmod5_a11]
  have hB5 : (φ5 matB).1 = genB5.toMatrix := by
    change matB.1.map PadicInt.toZMod = genB5.toMatrix
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matB, y, genB5, Mat2.toMatrix, hθ5, hq5, hqi5, map_ofNat, zmod5_b10, zmod5_b11]
  have hA25 : (φ25 matA).1 = genA25.toMatrix := by
    change matA.1.map (PadicInt.toZModPow 2) = genA25.toMatrix
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matA, x, genA25, Mat2.toMatrix, hθ25, map_ofNat, zmod25_a10, zmod25_a11]
  have hB25 : (φ25 matB).1 = genB25.toMatrix := by
    change matB.1.map (PadicInt.toZModPow 2) = genB25.toMatrix
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matB, y, genB25, Mat2.toMatrix, hθ25, hq25, hqi25, map_ofNat, zmod25_b10, zmod25_b11]
  -- Every ravel word lies in SL₂¹(ℤ₅).
  have hmem : ∀ i : Fin 20, evalWordGroup matA matB (ravelWord i) ∈ SL2PadicGamma1 5 := by
    intro i
    change φ5 (evalWordGroup matA matB (ravelWord i)) = 1
    apply Subtype.ext
    rw [map_evalWordGroup, Mat2.evalWordGroup_eq_toMatrix (φ5 matA) (φ5 matB) genA5 genB5 hA5 hB5,
      ravelWord_mod5_eq_one i, Mat2.toMatrix_one]
    rfl
  let f : Fin 20 → SL2PadicGamma1 5 := fun i =>
    ⟨evalWordGroup matA matB (ravelWord i), hmem i⟩
  -- Injectivity of f via reduction modulo 25.
  have hfinj : Function.Injective f := by
    intro i j hij
    have hval : evalWordGroup matA matB (ravelWord i) = evalWordGroup matA matB (ravelWord j) :=
      congrArg Subtype.val hij
    have h25 : (φ25 (evalWordGroup matA matB (ravelWord i))).1 =
        (φ25 (evalWordGroup matA matB (ravelWord j))).1 :=
      congrArg (fun M => (φ25 M).1) hval
    rw [map_evalWordGroup, map_evalWordGroup,
      Mat2.evalWordGroup_eq_toMatrix (φ25 matA) (φ25 matB) genA25 genB25 hA25 hB25,
      Mat2.evalWordGroup_eq_toMatrix (φ25 matA) (φ25 matB) genA25 genB25 hA25 hB25] at h25
    have hmat : Mat2.evalWord genA25 genB25 (ravelWord i) =
        Mat2.evalWord genA25 genB25 (ravelWord j) := by
      cases hi : Mat2.evalWord genA25 genB25 (ravelWord i) with
      | mk a₁ b₁ c₁ d₁ =>
        cases hj : Mat2.evalWord genA25 genB25 (ravelWord j) with
        | mk a₂ b₂ c₂ d₂ =>
          rw [hi, hj] at h25
          have ha := congrFun (congrFun h25 0) 0
          have hb := congrFun (congrFun h25 0) 1
          have hc := congrFun (congrFun h25 1) 0
          have hd := congrFun (congrFun h25 1) 1
          simp only [Mat2.toMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one] at ha hb hc hd
          rw [ha, hb, hc, hd]
    exact ravelWord_mod25_injective i j hmat
  -- Assemble the 20-element ravel.
  let S : Finset (SL2PadicGamma1 5) := (Finset.univ : Finset (Fin 20)).image f
  have hcard : S.card = 20 := by
    rw [Finset.card_image_of_injective (Finset.univ : Finset (Fin 20)) hfinj, Finset.card_univ,
      Fintype.card_fin]
  have hne : S.Nonempty := by
    refine ⟨f 0, Finset.mem_image_of_mem f (Finset.mem_univ 0)⟩
  refine ⟨S, ⟨hne, ?_⟩, hcard⟩
  intro a ha
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
  let j := (ravelWitness i).1
  let k := (ravelWitness i).2
  let g : SL2PadicGamma1 5 := f j * (f i)⁻¹
  have hg_ne : g ≠ 1 := by
    intro hg1
    have hfj : f j = f i := mul_inv_eq_one.mp hg1
    exact ravelWitness_ne i (hfinj hfj)
  have hga : g * f i ∈ S := by
    have : g * f i = f j := inv_mul_cancel_right (f j) (f i)
    rw [this]
    exact Finset.mem_image_of_mem f (Finset.mem_univ j)
  have hgia : g⁻¹ * f i ∈ S := by
    have hmid : g⁻¹ * f i = f k := by
      have hpair : f i * (f j)⁻¹ = f k * (f i)⁻¹ := by
        apply Subtype.ext
        apply Subtype.ext
        change (evalWordGroup matA matB (ravelWord i)).1 *
            ((evalWordGroup matA matB (ravelWord j))⁻¹).1 =
          (evalWordGroup matA matB (ravelWord k)).1 *
            ((evalWordGroup matA matB (ravelWord i))⁻¹).1
        rw [← evalWordGroup_invWord, ← evalWordGroup_invWord,
          evalWordGroup_val_eq_toMatrix hθ matA matB htrA htrB htrAB,
          evalWordGroup_val_eq_toMatrix hθ matA matB htrA htrB htrAB,
          evalWordGroup_val_eq_toMatrix hθ matA matB htrA htrB htrAB,
          evalWordGroup_val_eq_toMatrix hθ matA matB htrA htrB htrAB,
          chMat_mul_toMatrix hθ matA matB htrA htrB htrAB,
          chMat_mul_toMatrix hθ matA matB htrA htrB htrAB,
          ravelWitness_midpoint_ch i]
      have hmul := congrArg (· * f i) hpair
      simpa [g, mul_assoc] using hmul
    rw [hmid]
    exact Finset.mem_image_of_mem f (Finset.mem_univ k)
  exact ⟨g, hg_ne, hga, hgia⟩

/-- The uniform pro-`5` group `SL₂¹(ℤ₅)` is not diffuse. -/
theorem sl2PadicGamma1_five_not_diffuse :
    ¬ Collision.Diffuse (SL2PadicGamma1 5) := by
  intro hdiff
  obtain ⟨A, hA, -⟩ := sl2PadicGamma1_five_exists_ravel
  exact (Collision.diffuse_iff_forall_not_isRavel.mp hdiff A) hA

end PadicLift

end Collision.BW14.Proof
