module

/-!
# Exact `ℤ[ζ₆]` algebra and non-LO certificate for `m036(-3, 2)` and its index-5 cover `N₅`

Computes in the rank-4 `ℤ[ζ₆]`-algebra spanned by `{I, a, b, ab}` for `M036MatGroup ≤ SL₂(ℂ)`:
1. Both defining relators of `m036(-3, 2)`.
2. The mod-3 homomorphism and mod-2 16-element unipotent invariant proving `2 ∣ tr(g)` and
   `tr(g) ≡ 2 (mod 1 + ζ₆)` for every element `g` of the infinite subgroup `M036MatCover5`.
3. The systole element `a * b⁻¹` in `M036MatCover5` with trace `2 ζ₆ - 2`.
4. The 11-leaf sign-obstruction tree on 30 words in `M036MatCover5` proving `¬ IsLeftOrderable`.

All finite checks are discharged by the Lean kernel via `decide`.
-/

@[expose] public section

namespace HyperbolicUP.M036Data

/-- An Eisenstein integer `a + b ζ₆ ∈ ℤ[ζ₆]`, where `ζ₆² = ζ₆ - 1`. -/
structure Eis where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace Eis

def zero : Eis := ⟨0, 0⟩
def one : Eis := ⟨1, 0⟩
def negOne : Eis := ⟨-1, 0⟩
def two : Eis := ⟨2, 0⟩
def zeta : Eis := ⟨0, 1⟩
def negZeta : Eis := ⟨0, -1⟩
def oneSubZeta : Eis := ⟨1, -1⟩
def twoSubTwoZeta : Eis := ⟨2, -2⟩

def add (x y : Eis) : Eis := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : Eis) : Eis := ⟨x.a - y.a, x.b - y.b⟩
def neg (x : Eis) : Eis := ⟨-x.a, -x.b⟩

/-- Multiplication in `ℤ[ζ₆]` using `ζ₆² = ζ₆ - 1`. -/
def mul (x y : Eis) : Eis :=
  ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩

end Eis

/-- Element `x0 • I + x1 • a + x2 • b + x3 • (a * b)` in the `ℤ[ζ₆]`-span of `{I, a, b, ab}`. -/
structure M036Alg where
  x0 : Eis
  x1 : Eis
  x2 : Eis
  x3 : Eis
  deriving DecidableEq, Repr

namespace M036Alg

def eOne : M036Alg := ⟨Eis.one, Eis.zero, Eis.zero, Eis.zero⟩
def eA : M036Alg := ⟨Eis.zero, Eis.one, Eis.zero, Eis.zero⟩
def eB : M036Alg := ⟨Eis.zero, Eis.zero, Eis.one, Eis.zero⟩
def eAB : M036Alg := ⟨Eis.zero, Eis.zero, Eis.zero, Eis.one⟩

def add (x y : M036Alg) : M036Alg :=
  ⟨Eis.add x.x0 y.x0, Eis.add x.x1 y.x1, Eis.add x.x2 y.x2, Eis.add x.x3 y.x3⟩

def smul (c : Eis) (x : M036Alg) : M036Alg :=
  ⟨Eis.mul c x.x0, Eis.mul c x.x1, Eis.mul c x.x2, Eis.mul c x.x3⟩

/-- Basis multiplication table for `{I, a, b, ab}` in `M036MatGroup`. -/
def mulBasis (i j : Fin 4) : M036Alg :=
  match i.1, j.1 with
  | 0, 0 => eOne
  | 0, 1 => eA
  | 0, 2 => eB
  | 0, 3 => eAB
  | 1, 0 => eA
  | 1, 1 => ⟨Eis.negOne, Eis.zeta, Eis.zero, Eis.zero⟩
  | 1, 2 => eAB
  | 1, 3 => ⟨Eis.zero, Eis.zero, Eis.negOne, Eis.zeta⟩
  | 2, 0 => eB
  | 2, 1 => ⟨Eis.twoSubTwoZeta, Eis.zeta, Eis.zeta, Eis.negOne⟩
  | 2, 2 => ⟨Eis.negOne, Eis.zero, Eis.zeta, Eis.zero⟩
  | 2, 3 => ⟨Eis.negZeta, Eis.one, Eis.oneSubZeta, Eis.zero⟩
  | 3, 0 => eAB
  | 3, 1 => ⟨Eis.negZeta, Eis.oneSubZeta, Eis.one, Eis.zero⟩
  | 3, 2 => ⟨Eis.zero, Eis.negOne, Eis.zero, Eis.zeta⟩
  | _, _ => ⟨Eis.negOne, Eis.zero, Eis.zero, Eis.oneSubZeta⟩

def coeff (x : M036Alg) (i : Fin 4) : Eis :=
  match i.1 with
  | 0 => x.x0
  | 1 => x.x1
  | 2 => x.x2
  | _ => x.x3

/-- Multiplication in the `ℤ[ζ₆]`-span of `{I, a, b, ab}`. -/
def mul (x y : M036Alg) : M036Alg :=
  let zeroA : M036Alg := ⟨Eis.zero, Eis.zero, Eis.zero, Eis.zero⟩
  let row (i : Fin 4) : M036Alg :=
    add (add (smul (Eis.mul (coeff x i) y.x0) (mulBasis i 0))
             (smul (Eis.mul (coeff x i) y.x1) (mulBasis i 1)))
        (add (smul (Eis.mul (coeff x i) y.x2) (mulBasis i 2))
             (smul (Eis.mul (coeff x i) y.x3) (mulBasis i 3)))
  add (add (add zeroA (row 0)) (row 1)) (add (row 2) (row 3))

/-- Trace `2 x₀ + ζ₆ x₁ + ζ₆ x₂ + (1 - ζ₆) x₃`. -/
def tr (x : M036Alg) : Eis :=
  Eis.add (Eis.add (Eis.mul Eis.two x.x0) (Eis.mul Eis.zeta (Eis.add x.x1 x.x2)))
          (Eis.mul Eis.oneSubZeta x.x3)

/-- Inverse `tr(x) I - x` for `SL₂` elements. -/
def inv (x : M036Alg) : M036Alg :=
  ⟨Eis.sub (tr x) x.x0, Eis.neg x.x1, Eis.neg x.x2, Eis.neg x.x3⟩

def eAInv : M036Alg := inv eA
def eBInv : M036Alg := inv eB

def pow (x : M036Alg) : Nat → M036Alg
  | 0 => eOne
  | n + 1 => mul (pow x n) x

/-! ### Mod-3 and Mod-2 invariants for the infinite subgroup `M036MatCover5` -/

/-- Ring homomorphism `R₀ → ℤ/3ℤ` induced by `ζ₆ ↦ -1`, `a ↦ 1`, `b ↦ 1`. -/
def mod3Val (x : M036Alg) : Int :=
  (x.x0.a - x.x0.b) + (x.x1.a - x.x1.b) + (x.x2.a - x.x2.b) + (x.x3.a - x.x3.b)

/-- Mod-3 invariant: `mod3Val x ≡ 1 (mod 3)` (equivalently `tr x ≡ 2 (mod 1 + ζ₆)`). -/
def P3 (x : M036Alg) : Bool :=
  (mod3Val x % 3) == 1

/-- Mod-2 invariant cutting out the 16-element unipotent image of `M036MatCover5` in `R₀ / 2 R₀`:
`x₀ + x₃ ≡ 1 (mod 2)` and `x₁ + x₂ + ζ₆ x₃ ≡ 0 (mod 2)` in `𝔽₄`. -/
def P2 (x : M036Alg) : Bool :=
  ((x.x0.a + x.x3.a) % 2 == 1) &&
  ((x.x0.b + x.x3.b) % 2 == 0) &&
  ((x.x1.a + x.x2.a - x.x3.b) % 2 == 0) &&
  ((x.x1.b + x.x2.b + x.x3.a + x.x3.b) % 2 == 0)

/-- The six generators of `M036MatCover5` plus `x1 = b * a⁻¹`. -/
def g0 : M036Alg := pow eA 5
def g1 : M036Alg := mul eAInv eB
def g2 : M036Alg := mul (mul eA eB) (pow eAInv 2)
def g3 : M036Alg := mul (mul (pow eA 2) eB) (pow eAInv 3)
def g4 : M036Alg := mul (mul (pow eA 3) eB) (pow eAInv 4)
def g5 : M036Alg := mul (pow eA 4) eB
def gx1 : M036Alg := mul eB eAInv

/-- Generator letters for `M036MatGroup`. -/
inductive Letter where
  | a | aInv | b | bInv
  deriving DecidableEq, Repr

def evalLetter : Letter → M036Alg
  | .a => eA
  | .aInv => eAInv
  | .b => eB
  | .bInv => eBInv

def evalWord (w : List Letter) : M036Alg :=
  w.foldl (fun acc l ↦ mul acc (evalLetter l)) eOne

/-- SnapPy relator 1: `a a b a a b⁻¹ b⁻¹ a⁻¹ b⁻¹ b⁻¹`. -/
def rel1Word : List Letter :=
  [.a, .a, .b, .a, .a, .bInv, .bInv, .aInv, .bInv, .bInv]

/-- SnapPy relator 2: `a b b a b b b a b b a b a a b`. -/
def rel2Word : List Letter :=
  [.a, .b, .b, .a, .b, .b, .b, .a, .b, .b, .a, .b, .a, .a, .b]

/-- Letters in `M036MatCover5` (`g0..g5` and `x1 = g3 * g0 * g5⁻¹ * g4⁻¹ * g2⁻¹`). -/
inductive CoverGen where
  | g0 | g0Inv | x1 | x1Inv | g2 | g2Inv | g3 | g3Inv | g4 | g4Inv | g5 | g5Inv
  deriving DecidableEq, Repr

def evalCoverGen : CoverGen → M036Alg
  | .g0 => g0
  | .g0Inv => inv g0
  | .x1 => gx1
  | .x1Inv => inv gx1
  | .g2 => g2
  | .g2Inv => inv g2
  | .g3 => g3
  | .g3Inv => inv g3
  | .g4 => g4
  | .g4Inv => inv g4
  | .g5 => g5
  | .g5Inv => inv g5

def evalCoverWord (w : List CoverGen) : M036Alg :=
  w.foldl (fun acc l ↦ mul acc (evalCoverGen l)) eOne

/-! ### Non-left-orderability sign-obstruction certificate for `M036MatCover5` -/

/-- A literal `(v, pos)` represents `var_v` when `pos = true` and `var_v⁻¹` when `pos = false`. -/
abbrev Lit := Nat × Bool

/-- A unit-propagating sign-obstruction tree refuting left-orderability. -/
inductive SignTree where
  | leaf (steps : List (Lit × Nat)) (contraTriple : Nat) : SignTree
  | branch (steps : List (Lit × Nat)) (var : Nat) (tPos tNeg : SignTree) : SignTree
  deriving Repr

/-- The 30 short words in `M036MatCover5` used in the 11-leaf sign-obstruction tree. -/
def nonLOWords : List (List CoverGen) := [
  [.x1Inv],
  [.g0Inv, .g5],
  [.g2, .g4, .g5],
  [.g0Inv, .g4Inv, .g2Inv, .x1Inv],
  [.g3, .g0],
  [.g2, .g4, .g0],
  [.g2, .g5],
  [.g0Inv, .g4Inv, .x1Inv],
  [.g2, .g0],
  [.g0Inv, .g4Inv],
  [.x1, .g3, .g4, .g0],
  [.g5Inv, .g3Inv, .g2Inv],
  [.x1, .g3, .g0],
  [.g5Inv, .g3Inv],
  [.g2, .x1Inv],
  [.g0Inv, .g4Inv, .g5],
  [.g2, .g5, .g2Inv, .x1Inv],
  [.x1, .g3, .g4, .g5],
  [.g5Inv, .g3Inv, .g2Inv, .x1Inv],
  [.g2, .g3Inv, .x1Inv],
  [.g2, .g3Inv, .x1Inv, .g5Inv, .g0],
  [.g0Inv, .g4Inv, .g3, .g5],
  [.g0Inv, .g4Inv, .g3, .g5, .x1],
  [.x1, .g3, .g5],
  [.x1Inv, .g5Inv, .g0],
  [.g2, .g4, .g5, .g2, .x1Inv],
  [.g2, .g4, .g5, .g2, .g3, .g5],
  [.g2Inv],
  [.g0Inv, .g4, .g0],
  [.g2, .g3Inv]
]

/-- The 97 multiplication triples `(a, b, c)` representing `val(a) * val(b) = val(c)`. -/
def nonLOTriples : List (Lit × Lit × Lit) := [
  ((0, true), (4, true), (2, true)),
  ((1, true), (13, true), (4, false)),
  ((0, true), (11, true), (9, true)),
  ((0, true), (18, false), (11, false)),
  ((9, true), (13, false), (21, true)),
  ((11, true), (27, false), (13, true)),
  ((0, true), (7, false), (9, false)),
  ((3, false), (21, true), (18, false)),
  ((5, true), (9, true), (27, false)),
  ((3, true), (7, true), (8, true)),
  ((5, false), (8, true), (28, false)),
  ((5, false), (20, true), (8, false)),
  ((1, true), (6, false), (8, false)),
  ((1, true), (15, false), (28, true)),
  ((3, true), (15, true), (26, true)),
  ((4, true), (20, false), (26, false)),
  ((2, true), (11, false), (26, true)),
  ((4, true), (6, true), (11, true)),
  ((6, false), (29, true), (13, true)),
  ((11, false), (13, false), (17, false)),
  ((13, false), (19, false), (26, false)),
  ((20, true), (24, false), (29, true)),
  ((1, true), (10, true), (8, true)),
  ((6, false), (19, true), (23, false)),
  ((8, false), (19, true), (12, false)),
  ((10, false), (12, false), (18, false)),
  ((11, false), (23, false), (14, true)),
  ((23, false), (25, false), (26, false)),
  ((12, false), (21, false), (25, false)),
  ((7, false), (21, true), (23, true)),
  ((3, false), (22, true), (7, false)),
  ((3, false), (26, true), (15, true)),
  ((5, true), (15, true), (6, true)),
  ((5, false), (9, false), (22, true)),
  ((0, true), (3, false), (5, true)),
  ((0, true), (1, false), (24, true)),
  ((1, false), (3, true), (4, false)),
  ((1, false), (5, false), (2, false)),
  ((2, true), (16, true), (3, true)),
  ((5, true), (7, true), (14, true)),
  ((10, true), (16, false), (14, false)),
  ((1, false), (8, true), (10, true)),
  ((1, false), (8, false), (6, false)),
  ((1, false), (10, false), (17, false)),
  ((2, true), (6, false), (20, true)),
  ((2, true), (14, true), (25, true)),
  ((2, true), (17, false), (19, true)),
  ((4, true), (8, false), (29, false)),
  ((5, true), (28, false), (8, true)),
  ((11, false), (15, false), (16, true)),
  ((0, true), (18, true), (7, true)),
  ((2, true), (6, true), (9, true)),
  ((3, false), (8, true), (7, true)),
  ((4, true), (10, true), (7, true)),
  ((5, true), (10, false), (19, true)),
  ((0, true), (12, true), (4, true)),
  ((1, true), (4, false), (3, true)),
  ((1, true), (17, false), (10, false)),
  ((4, false), (29, false), (8, false)),
  ((8, true), (12, false), (19, true)),
  ((10, true), (28, false), (12, true)),
  ((2, false), (19, true), (17, false)),
  ((5, true), (22, true), (9, false)),
  ((0, true), (14, false), (27, true)),
  ((4, false), (22, false), (25, false)),
  ((3, true), (10, false), (25, true)),
  ((4, false), (7, true), (10, true)),
  ((9, false), (21, true), (13, false)),
  ((10, false), (23, true), (15, true)),
  ((23, true), (26, false), (25, false)),
  ((2, false), (3, true), (16, true)),
  ((2, false), (20, true), (6, false)),
  ((2, false), (25, true), (14, true)),
  ((5, false), (14, true), (7, true)),
  ((1, true), (2, false), (5, false)),
  ((1, false), (4, false), (13, true)),
  ((1, false), (12, false), (23, false)),
  ((4, false), (11, true), (6, true)),
  ((6, true), (13, true), (29, true)),
  ((6, true), (23, false), (19, true)),
  ((11, true), (17, false), (13, false)),
  ((13, true), (26, false), (19, false)),
  ((20, false), (29, true), (24, false)),
  ((3, false), (25, true), (10, false)),
  ((5, false), (6, true), (15, true)),
  ((5, false), (19, true), (10, false)),
  ((11, false), (13, true), (27, false)),
  ((10, true), (15, true), (23, true)),
  ((1, false), (20, false), (19, false)),
  ((4, false), (26, false), (20, false)),
  ((0, true), (19, false), (29, false)),
  ((5, true), (8, false), (20, true)),
  ((5, false), (11, false), (21, true)),
  ((5, false), (27, false), (9, true)),
  ((2, false), (9, true), (6, true)),
  ((0, true), (21, false), (22, false)),
  ((3, true), (7, false), (22, true))
]

/-- The 11-leaf sign-obstruction tree starting from `var_0 > 1`. -/
def nonLOTree : SignTree :=
  .branch [] 4
    (.branch [((2, true), 0)] 1
      (.branch [((13, false), 1)] 11
        (.leaf [((9, true), 2), ((18, true), 3), ((21, true), 4), ((27, true), 5),
          ((7, true), 6), ((3, true), 7), ((5, false), 8), ((8, true), 9),
          ((28, false), 10), ((20, false), 11), ((6, true), 12), ((15, true), 13),
          ((26, true), 14)] 15)
        (.leaf [((26, true), 16), ((6, false), 17), ((20, true), 15), ((29, false), 18),
          ((17, false), 19), ((19, true), 20), ((24, true), 21), ((8, false), 12),
          ((10, false), 22), ((23, false), 23), ((12, false), 24), ((18, false), 25),
          ((14, true), 26), ((25, true), 27), ((21, true), 28), ((7, true), 29),
          ((3, false), 9), ((22, false), 30), ((15, true), 31), ((5, false), 32),
          ((9, true), 33)] 34))
      (.branch [((24, true), 35), ((3, false), 36), ((5, true), 37), ((16, false), 38)] 7
        (.leaf [((22, false), 30), ((14, true), 39), ((10, false), 40), ((8, false), 41),
          ((6, false), 42), ((17, false), 43), ((20, true), 44), ((25, true), 45),
          ((19, true), 46), ((29, false), 47), ((15, false), 32), ((28, true), 48),
          ((23, false), 23), ((12, false), 24), ((18, false), 25), ((11, true), 49),
          ((21, true), 28), ((9, true), 2)] 3)
        (.leaf [((9, false), 6), ((11, false), 2), ((18, false), 50), ((6, false), 51),
          ((20, true), 44), ((26, true), 16), ((8, false), 52), ((15, true), 31),
          ((29, false), 47), ((10, false), 53), ((19, true), 54)] 32)))
    (.branch [((12, false), 55)] 1
      (.branch [((3, true), 56)] 10
        (.leaf [((8, true), 22), ((17, true), 57), ((29, true), 58), ((19, true), 59),
          ((28, true), 60), ((6, true), 12), ((2, true), 61), ((5, true), 10),
          ((9, true), 51), ((27, false), 8), ((22, false), 62), ((7, true), 6),
          ((14, true), 63), ((25, true), 45)] 64)
        (.leaf [((25, true), 65), ((7, false), 66), ((22, true), 64), ((18, false), 25),
          ((21, true), 28), ((9, false), 6), ((11, false), 2), ((23, true), 29),
          ((13, false), 67), ((15, true), 68), ((17, false), 19), ((26, true), 69),
          ((19, true), 20), ((6, true), 23), ((2, false), 51), ((16, true), 70),
          ((20, false), 71), ((14, true), 72), ((5, true), 73)] 74))
      (.branch [((24, true), 35), ((13, true), 75), ((23, false), 76)] 11
        (.leaf [((9, true), 2), ((18, true), 3), ((6, true), 77), ((29, true), 78),
          ((19, true), 79), ((10, true), 25), ((17, true), 80), ((26, true), 81),
          ((20, true), 82), ((25, true), 27), ((7, true), 6), ((8, true), 42),
          ((2, true), 61), ((3, true), 83), ((22, true), 64), ((5, false), 62),
          ((15, true), 84), ((28, false), 10)] 85)
        (.branch [((27, false), 86), ((14, true), 26)] 10
          (.branch [((15, false), 87), ((16, true), 40), ((28, true), 60)] 5
            (.branch [] 19
              (.leaf [((20, true), 88), ((26, true), 89), ((25, true), 27), ((3, true), 83),
                ((22, true), 64), ((9, false), 62), ((21, false), 67)] 28)
              (.leaf [((29, false), 90), ((8, false), 58), ((20, true), 91), ((6, false), 78),
                ((26, true), 89), ((25, true), 27), ((3, true), 83), ((22, true), 64),
                ((9, false), 62), ((21, false), 67)] 28))
            (.leaf [((3, true), 34), ((2, false), 37), ((6, false), 84), ((8, false), 10),
              ((21, true), 92), ((7, true), 73), ((19, false), 85), ((9, true), 93),
              ((29, false), 90)] 94))
          (.leaf [((8, false), 41), ((6, false), 42), ((17, false), 43), ((7, false), 66),
            ((5, true), 73), ((21, false), 29), ((18, false), 25), ((25, false), 28),
            ((26, false), 27), ((9, false), 6), ((22, false), 95), ((2, false), 16),
            ((3, false), 96), ((20, false), 89)] 91))))

def evalLitAlg (words : List M036Alg) (l : Lit) : M036Alg :=
  match words[l.1]? with
  | some m => if l.2 then m else inv m
  | none => eOne

def nonLOAlgs : List M036Alg :=
  nonLOWords.map evalCoverWord

def negLit (l : Lit) : Lit := (l.1, !l.2)

/-- Check that triple `ti` `(a, b, c)` forces literal `l` given current true literals `env`.
The clause `{neg a, neg b, c}` forces `l` whenever the other two literals are falsified (their
negations lie in `env`). -/
def checkStep (env : List Lit) (l : Lit) (ti : Nat) : Bool :=
  match nonLOTriples[ti]? with
  | none => false
  | some (a, b, c) =>
    (l == c && env.contains a && env.contains b) ||
    (l == negLit a && env.contains b && env.contains (negLit c)) ||
    (l == negLit b && env.contains a && env.contains (negLit c))

/-- Check that triple `ti` `(a, b, c)` is contradicted by `env` (`a, b, neg c ∈ env`). -/
def checkContra (env : List Lit) (ti : Nat) : Bool :=
  match nonLOTriples[ti]? with
  | none => false
  | some (a, b, c) =>
    env.contains a && env.contains b && env.contains (negLit c)

def applySteps (env : List Lit) : List (Lit × Nat) → Option (List Lit)
  | [] => some env
  | (l, ti) :: rest =>
    if checkStep env l ti then applySteps (l :: env) rest else none

def checkTree (env : List Lit) : SignTree → Bool
  | .leaf steps ti =>
    match applySteps env steps with
    | some env' => checkContra env' ti
    | none => false
  | .branch steps v tPos tNeg =>
    match applySteps env steps with
    | some env' =>
      (v < nonLOWords.length) &&
      checkTree ((v, true) :: env') tPos &&
      checkTree ((v, false) :: env') tNeg
    | none => false

/-- Check all 97 multiplication triples hold in `M036Alg` and all 30 words have `tr ≠ 2`. -/
def checkTriplesAndTraces : Bool :=
  nonLOAlgs.all (fun m ↦ tr m != Eis.two) &&
  nonLOTriples.all (fun (a, b, c) ↦
    a.1 < nonLOAlgs.length && b.1 < nonLOAlgs.length && c.1 < nonLOAlgs.length &&
    mul (evalLitAlg nonLOAlgs a) (evalLitAlg nonLOAlgs b) == evalLitAlg nonLOAlgs c)

/-- Check `P2` closure over all `16 × 16` pairs of `S₂` representatives (using coordinates in
`{0, 1}`). -/
def s2Elems : List M036Alg :=
  let f4 : List Eis := [⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩]
  f4.flatMap fun c1 ↦ f4.map fun c3 ↦
    let c0 : Eis := ⟨(1 + c3.a) % 2, c3.b % 2⟩
    let c2 : Eis := ⟨(c1.a - c3.b) % 2, (c1.b + c3.a + c3.b) % 2⟩
    ⟨c0, c1, c2, c3⟩

/-- Master kernel-decided certificate for `m036(-3, 2)` and its index-5 cover `M036MatCover5`. -/
theorem m036_algebraic_cert :
    evalWord rel1Word = eOne ∧
    evalWord rel2Word = eOne ∧
    gx1 = mul (mul (mul (mul g3 g0) (inv g5)) (inv g4)) (inv g2) ∧
    tr (mul eA eBInv) = ⟨-2, 2⟩ ∧
    (P3 g0 && P3 g1 && P3 g2 && P3 g3 && P3 g4 && P3 g5) = true ∧
    (P2 g0 && P2 g1 && P2 g2 && P2 g3 && P2 g4 && P2 g5) = true ∧
    (s2Elems.all fun x ↦ s2Elems.all fun y ↦ P2 (mul x y)) = true ∧
    checkTriplesAndTraces = true ∧
    checkTree [(0, true)] nonLOTree = true := by
  decide +kernel

end M036Alg
end HyperbolicUP.M036Data
end
