module

/-!
# Exact `ℤ[ζ₁₂]` algebra certificate for `m016(-2, 3)`

Computes the defining relators and the orthogonal-axes positive relation in the rank-4
`ℤ[ζ₁₂]`-algebra spanned by `{I, a, b, ab}` for `M016MatGroup ≤ SL₂(ℂ)`, verified by the Lean
kernel via `decide`.
-/

@[expose] public section

namespace HyperbolicUP.M016Data

/-- An element `c₀ + c₁ ζ₁₂ + c₂ ζ₁₂² + c₃ ζ₁₂³ ∈ ℤ[ζ₁₂]`, with `ζ₁₂⁴ = ζ₁₂² - 1`. -/
structure Z12 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  deriving DecidableEq, Repr

namespace Z12

def zero : Z12 := ⟨0, 0, 0, 0⟩
def one : Z12 := ⟨1, 0, 0, 0⟩
def negOne : Z12 := ⟨-1, 0, 0, 0⟩
def two : Z12 := ⟨2, 0, 0, 0⟩
def zeta : Z12 := ⟨0, 1, 0, 0⟩
def zeta2 : Z12 := ⟨0, 0, 1, 0⟩
def zeta3 : Z12 := ⟨0, 0, 0, 1⟩
def negZeta3 : Z12 := ⟨0, 0, 0, -1⟩
def twoZeta2SubOne : Z12 := ⟨-1, 0, 2, 0⟩

def add (x y : Z12) : Z12 :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩

def sub (x y : Z12) : Z12 :=
  ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3⟩

def neg (x : Z12) : Z12 :=
  ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩

/-- Multiplication in `ℤ[ζ₁₂] ≅ ℤ[z]/(z⁴ - z² + 1)`, using `z⁴ = z² - 1`, `z⁵ = z³ - z`,
`z⁶ = -1`. -/
def mul (x y : Z12) : Z12 :=
  let p0 := x.c0 * y.c0
  let p1 := x.c0 * y.c1 + x.c1 * y.c0
  let p2 := x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0
  let p3 := x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0
  let p4 := x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1
  let p5 := x.c2 * y.c3 + x.c3 * y.c2
  let p6 := x.c3 * y.c3
  ⟨p0 - p4 - p6, p1 - p5, p2 + p4, p3 + p5⟩

end Z12

/-- Element `x0 • I + x1 • a + x2 • b + x3 • (a * b)` in the `ℤ[ζ₁₂]`-span of `{I, a, b, ab}`. -/
structure M016Alg where
  x0 : Z12
  x1 : Z12
  x2 : Z12
  x3 : Z12
  deriving DecidableEq, Repr

namespace M016Alg

def eOne : M016Alg := ⟨Z12.one, Z12.zero, Z12.zero, Z12.zero⟩
def eA : M016Alg := ⟨Z12.zero, Z12.one, Z12.zero, Z12.zero⟩
def eB : M016Alg := ⟨Z12.zero, Z12.zero, Z12.one, Z12.zero⟩
def eAB : M016Alg := ⟨Z12.zero, Z12.zero, Z12.zero, Z12.one⟩

def add (x y : M016Alg) : M016Alg :=
  ⟨Z12.add x.x0 y.x0, Z12.add x.x1 y.x1, Z12.add x.x2 y.x2, Z12.add x.x3 y.x3⟩

def smul (c : Z12) (x : M016Alg) : M016Alg :=
  ⟨Z12.mul c x.x0, Z12.mul c x.x1, Z12.mul c x.x2, Z12.mul c x.x3⟩

/-- Basis multiplication table for `{I, a, b, ab}` in `M016MatGroup`. -/
def mulBasis (i j : Fin 4) : M016Alg :=
  match i.1, j.1 with
  | 0, 0 => eOne
  | 0, 1 => eA
  | 0, 2 => eB
  | 0, 3 => eAB
  | 1, 0 => eA
  | 1, 1 => ⟨Z12.negOne, Z12.zeta, Z12.zero, Z12.zero⟩
  | 1, 2 => eAB
  | 1, 3 => ⟨Z12.zero, Z12.zero, Z12.negOne, Z12.zeta⟩
  | 2, 0 => eB
  | 2, 1 => ⟨Z12.twoZeta2SubOne, Z12.negZeta3, Z12.zeta, Z12.negOne⟩
  | 2, 2 => ⟨Z12.negOne, Z12.zero, Z12.negZeta3, Z12.zero⟩
  | 2, 3 => ⟨Z12.neg Z12.zeta, Z12.one, Z12.zeta2, Z12.zero⟩
  | 3, 0 => eAB
  | 3, 1 => ⟨Z12.zeta3, Z12.zeta2, Z12.one, Z12.zero⟩
  | 3, 2 => ⟨Z12.zero, Z12.negOne, Z12.zero, Z12.negZeta3⟩
  | _, _ => ⟨Z12.negOne, Z12.zero, Z12.zero, Z12.zeta2⟩

def coeff (x : M016Alg) (i : Fin 4) : Z12 :=
  match i.1 with
  | 0 => x.x0
  | 1 => x.x1
  | 2 => x.x2
  | _ => x.x3

/-- Multiplication in the `ℤ[ζ₁₂]`-span of `{I, a, b, ab}`. -/
def mul (x y : M016Alg) : M016Alg :=
  let zeroA : M016Alg := ⟨Z12.zero, Z12.zero, Z12.zero, Z12.zero⟩
  let row (i : Fin 4) : M016Alg :=
    add (add (smul (Z12.mul (coeff x i) y.x0) (mulBasis i 0))
             (smul (Z12.mul (coeff x i) y.x1) (mulBasis i 1)))
        (add (smul (Z12.mul (coeff x i) y.x2) (mulBasis i 2))
             (smul (Z12.mul (coeff x i) y.x3) (mulBasis i 3)))
  add (add (add zeroA (row 0)) (row 1)) (add (row 2) (row 3))

/-- Trace `2 x₀ + ζ₁₂ x₁ - ζ₁₂³ x₂ + ζ₁₂² x₃`. -/
def tr (x : M016Alg) : Z12 :=
  Z12.add (Z12.add (Z12.mul Z12.two x.x0) (Z12.mul Z12.zeta x.x1))
          (Z12.add (Z12.mul Z12.negZeta3 x.x2) (Z12.mul Z12.zeta2 x.x3))

/-- Inverse `tr(x) I - x` for `SL₂` elements. -/
def inv (x : M016Alg) : M016Alg :=
  ⟨Z12.sub (tr x) x.x0, Z12.neg x.x1, Z12.neg x.x2, Z12.neg x.x3⟩

def eAInv : M016Alg := inv eA
def eBInv : M016Alg := inv eB

def pow (x : M016Alg) : Nat → M016Alg
  | 0 => eOne
  | n + 1 => mul (pow x n) x

/-- Generator letters for `M016MatGroup`: `a, a⁻¹, b, b⁻¹`. -/
inductive Letter where
  | a | aInv | b | bInv
  deriving DecidableEq, Repr

def evalLetter : Letter → M016Alg
  | .a => eA
  | .aInv => eAInv
  | .b => eB
  | .bInv => eBInv

def evalWord (w : List Letter) : M016Alg :=
  w.foldl (fun acc l ↦ mul acc (evalLetter l)) eOne

/-- SnapPy relator 1: `a b b a⁻¹ a⁻¹ b a⁻¹ a⁻¹ b b`. -/
def rel1Word : List Letter :=
  [.a, .b, .b, .aInv, .aInv, .b, .aInv, .aInv, .b, .b]

/-- SnapPy relator 2: `a b b a b a a a b a b b a b`. -/
def rel2Word : List Letter :=
  [.a, .b, .b, .a, .b, .a, .a, .a, .b, .a, .b, .b, .a, .b]

/-- Orthogonal-axes witness `u = a b⁻¹ a` and `s = a b⁻¹ a²`. -/
def uWord : List Letter := [.a, .bInv, .a]
def sWord : List Letter := [.a, .bInv, .a, .a]
def orthoPs : List Nat := [2, 1, 4, 1, 2, 1, 1]

/-- Kernel-decided algebraic certificate for `m016(-2, 3)`: both defining relators, exact traces
of `u` and `s`, orthogonality `2 tr(u s) = tr(u) tr(s)`, and the 19-letter positive relation
`(u² s)(u s)(u⁴ s)(u s)(u² s)(u s)(u s) = 1`. -/
theorem m016_algebraic_cert :
    evalWord rel1Word = eOne ∧
    evalWord rel2Word = eOne ∧
    tr (evalWord uWord) = ⟨0, 1, 0, -1⟩ ∧
    tr (evalWord sWord) = ⟨0, 0, 2, 0⟩ ∧
    Z12.mul Z12.two (tr (mul (evalWord uWord) (evalWord sWord))) =
      Z12.mul (tr (evalWord uWord)) (tr (evalWord sWord)) ∧
    orthoPs.foldl (fun acc p ↦ mul acc (mul (pow (evalWord uWord) p) (evalWord sWord))) eOne =
      eOne := by
  decide +kernel

end M016Alg
end HyperbolicUP.M016Data
end
