module

public import Order.Hyperbolic3.CayleyHamilton

/-!
# Witness data for the Weeks manifold `m003(-3,1)`

This data module isolates the `24 × 55` non-unique-product witness and relator evaluations for the
Weeks manifold `m003(-3,1)` inside the computable 4-dimensional Cayley–Hamilton algebra `WCHMat`
over `ℤ[θ] / (θ³ - θ - 1)` (with traces `x = θ`, `y = θ`, `z = θ² - θ`). All combinatorial
identities are verified by `decide +kernel` and exposed behind the single theorem
`weeks_ch_witness`.
-/

@[expose] public section

namespace Collision.CraiLin.Proof

/-! ### Computable ring `ℤ[θ] / (θ³ - θ - 1)` -/

/-- Elements of `ℤ[θ] / (θ³ - θ - 1)` represented as triples `(c0, c1, c2)`. -/
structure WPoly where
  /-- Constant coefficient. -/
  c0 : ℤ
  /-- Coefficient of `θ`. -/
  c1 : ℤ
  /-- Coefficient of `θ²`. -/
  c2 : ℤ
  deriving DecidableEq

namespace WPoly

/-- Zero in `WPoly`. -/
def zero : WPoly := ⟨0, 0, 0⟩

/-- One in `WPoly`. -/
def one : WPoly := ⟨1, 0, 0⟩

/-- Addition in `WPoly`. -/
def add (p q : WPoly) : WPoly := ⟨p.c0 + q.c0, p.c1 + q.c1, p.c2 + q.c2⟩

/-- Subtraction in `WPoly`. -/
def sub (p q : WPoly) : WPoly := ⟨p.c0 - q.c0, p.c1 - q.c1, p.c2 - q.c2⟩

/-- Negation in `WPoly`. -/
def neg (p : WPoly) : WPoly := ⟨-p.c0, -p.c1, -p.c2⟩

/-- Multiplication in `ℤ[θ] / (θ³ - θ - 1)`, using `θ³ = θ + 1` and `θ⁴ = θ² + θ`. -/
def mul (p q : WPoly) : WPoly :=
  let d0 := p.c0 * q.c0
  let d1 := p.c0 * q.c1 + p.c1 * q.c0
  let d2 := p.c0 * q.c2 + p.c1 * q.c1 + p.c2 * q.c0
  let d3 := p.c1 * q.c2 + p.c2 * q.c1
  let d4 := p.c2 * q.c2
  ⟨d0 + d3, d1 + d3 + d4, d2 + d4⟩

/-- Multiplication by `x = y = θ` in `ℤ[θ] / (θ³ - θ - 1)`. -/
def mulX (p : WPoly) : WPoly := ⟨p.c2, p.c0 + p.c2, p.c1⟩

/-- Multiplication by `z = θ² - θ` in `ℤ[θ] / (θ³ - θ - 1)`. -/
def mulZ (p : WPoly) : WPoly := ⟨p.c1 - p.c2, p.c1 - p.c0, p.c0 - p.c1 + p.c2⟩

/-- Strict lexicographic order on `WPoly` as a `Bool`. -/
def ltB (p q : WPoly) : Bool :=
  decide (p.c0 < q.c0) ||
    (decide (p.c0 = q.c0) &&
      (decide (p.c1 < q.c1) || (decide (p.c1 = q.c1) && decide (p.c2 < q.c2))))

/-- Strict lexicographic order on `WPoly` as a `Prop`. -/
def Lt (p q : WPoly) : Prop :=
  p.c0 < q.c0 ∨ (p.c0 = q.c0 ∧ (p.c1 < q.c1 ∨ (p.c1 = q.c1 ∧ p.c2 < q.c2)))

lemma ltB_eq_true_iff (p q : WPoly) : ltB p q = true ↔ Lt p q := by
  simp [ltB, Lt]

lemma lt_irrefl (p : WPoly) : ¬ Lt p p := by
  simp [Lt]

lemma lt_trans {a b c : WPoly} (h1 : Lt a b) (h2 : Lt b c) : Lt a c := by
  simp only [Lt] at h1 h2 ⊢
  omega

end WPoly

/-! ### 4-dimensional Cayley–Hamilton algebra for Weeks -/

/-- Elements of the 4-dimensional Cayley–Hamilton algebra spanned by `{1, a, b, ab}` over
`ℤ[θ] / (θ³ - θ - 1)` for `(x, y, z) = (θ, θ, θ² - θ)`. -/
structure WCHMat where
  /-- Coefficient of `1`. -/
  k0 : WPoly
  /-- Coefficient of `a`. -/
  k1 : WPoly
  /-- Coefficient of `b`. -/
  k2 : WPoly
  /-- Coefficient of `a * b`. -/
  k3 : WPoly
  deriving DecidableEq

namespace WCHMat

/-- Zero element in `WCHMat`. -/
def zero : WCHMat := ⟨WPoly.zero, WPoly.zero, WPoly.zero, WPoly.zero⟩

/-- Identity element `1` in `WCHMat`. -/
def one : WCHMat := ⟨WPoly.one, WPoly.zero, WPoly.zero, WPoly.zero⟩

/-- Addition in `WCHMat`. -/
def add (u v : WCHMat) : WCHMat :=
  ⟨WPoly.add u.k0 v.k0, WPoly.add u.k1 v.k1, WPoly.add u.k2 v.k2, WPoly.add u.k3 v.k3⟩

/-- Negation in `WCHMat`. -/
def neg (u : WCHMat) : WCHMat :=
  ⟨WPoly.neg u.k0, WPoly.neg u.k1, WPoly.neg u.k2, WPoly.neg u.k3⟩

/-- Scalar multiplication by `WPoly` in `WCHMat`. -/
def smul (c : WPoly) (u : WCHMat) : WCHMat :=
  ⟨WPoly.mul c u.k0, WPoly.mul c u.k1, WPoly.mul c u.k2, WPoly.mul c u.k3⟩

/-- Right multiplication by `a` in `WCHMat` (using `z - x y = -θ`). -/
def mulA (u : WCHMat) : WCHMat :=
  ⟨WPoly.sub (WPoly.sub (WPoly.neg (WPoly.mulX u.k2)) (WPoly.mulX u.k3)) u.k1,
   WPoly.add (WPoly.add u.k0 (WPoly.mulX u.k1)) (WPoly.add (WPoly.mulX u.k2) (WPoly.mulZ u.k3)),
   WPoly.add (WPoly.mulX u.k2) u.k3,
   WPoly.neg u.k2⟩

/-- Right multiplication by `b` in `WCHMat`. -/
def mulB (u : WCHMat) : WCHMat :=
  ⟨WPoly.neg u.k2,
   WPoly.neg u.k3,
   WPoly.add u.k0 (WPoly.mulX u.k2),
   WPoly.add u.k1 (WPoly.mulX u.k3)⟩

/-- Right multiplication by `a⁻¹ = θ · 1 - a` in `WCHMat`. -/
def mulAi (u : WCHMat) : WCHMat :=
  ⟨WPoly.add (WPoly.add (WPoly.mulX u.k0) u.k1) (WPoly.add (WPoly.mulX u.k2) (WPoly.mulX u.k3)),
   WPoly.sub (WPoly.sub (WPoly.neg u.k0) (WPoly.mulX u.k2)) (WPoly.mulZ u.k3),
   WPoly.neg u.k3,
   WPoly.add u.k2 (WPoly.mulX u.k3)⟩

/-- Right multiplication by `b⁻¹ = θ · 1 - b` in `WCHMat`. -/
def mulBi (u : WCHMat) : WCHMat :=
  ⟨WPoly.add (WPoly.mulX u.k0) u.k2,
   WPoly.add (WPoly.mulX u.k1) u.k3,
   WPoly.neg u.k0,
   WPoly.neg u.k1⟩

/-- Single generator step in `WCHMat`. -/
def step (u : WCHMat) : Gen → WCHMat
  | .a => mulA u
  | .ai => mulAi u
  | .b => mulB u
  | .bi => mulBi u

/-- Evaluate a word `List Gen` in `WCHMat`. -/
def evalWord (w : List Gen) : WCHMat :=
  w.foldl step one

/-- Precomputed right-action basis `(u, u a, u b, u a b)` for fast table multiplication. -/
structure Quad where
  /-- `u`. -/
  u : WCHMat
  /-- `u * a`. -/
  uA : WCHMat
  /-- `u * b`. -/
  uB : WCHMat
  /-- `u * a * b`. -/
  uAB : WCHMat

/-- Build the precomputed basis `Quad` for `u`. -/
def toQuad (u : WCHMat) : Quad :=
  let uA := mulA u
  ⟨u, uA, mulB u, mulB uA⟩

/-- Multiply using a precomputed `Quad`. -/
def mulQuad (q : Quad) (v : WCHMat) : WCHMat :=
  add (add (smul v.k0 q.u) (smul v.k1 q.uA))
    (add (smul v.k2 q.uB) (smul v.k3 q.uAB))

/-- Multiplication in `WCHMat`. -/
def mul (u v : WCHMat) : WCHMat :=
  mulQuad (toQuad u) v

/-- Strict lexicographic order on `WCHMat` as a `Bool`. -/
def ltB (u v : WCHMat) : Bool :=
  WPoly.ltB u.k0 v.k0 || (decide (u.k0 = v.k0) &&
    (WPoly.ltB u.k1 v.k1 || (decide (u.k1 = v.k1) &&
      (WPoly.ltB u.k2 v.k2 || (decide (u.k2 = v.k2) && WPoly.ltB u.k3 v.k3)))))

/-- Strict lexicographic order on `WCHMat` as a `Prop`. -/
def Lt (u v : WCHMat) : Prop :=
  WPoly.Lt u.k0 v.k0 ∨ (u.k0 = v.k0 ∧
    (WPoly.Lt u.k1 v.k1 ∨ (u.k1 = v.k1 ∧
      (WPoly.Lt u.k2 v.k2 ∨ (u.k2 = v.k2 ∧ WPoly.Lt u.k3 v.k3)))))

lemma ltB_eq_true_iff (u v : WCHMat) : ltB u v = true ↔ Lt u v := by
  simp [ltB, Lt, WPoly.ltB_eq_true_iff]

lemma lt_irrefl (u : WCHMat) : ¬ Lt u u := by
  rintro (h0 | ⟨-, h1 | ⟨-, h2 | ⟨-, h3⟩⟩⟩)
  · exact WPoly.lt_irrefl _ h0
  · exact WPoly.lt_irrefl _ h1
  · exact WPoly.lt_irrefl _ h2
  · exact WPoly.lt_irrefl _ h3

lemma lt_trans {a b c : WCHMat} (h1 : Lt a b) (h2 : Lt b c) : Lt a c := by
  rcases h1 with h0 | ⟨e0, h1 | ⟨e1, h2' | ⟨e2, h3⟩⟩⟩
  · rcases h2 with g0 | ⟨f0, -⟩
    · exact Or.inl (WPoly.lt_trans h0 g0)
    · exact Or.inl (f0 ▸ h0)
  · rcases h2 with g0 | ⟨f0, g1 | ⟨f1, -⟩⟩
    · exact Or.inl (e0.symm ▸ g0)
    · exact Or.inr ⟨e0.trans f0, Or.inl (WPoly.lt_trans h1 g1)⟩
    · exact Or.inr ⟨e0.trans f0, Or.inl (f1 ▸ h1)⟩
  · rcases h2 with g0 | ⟨f0, g1 | ⟨f1, g2 | ⟨f2, -⟩⟩⟩
    · exact Or.inl (e0.symm ▸ g0)
    · exact Or.inr ⟨e0.trans f0, Or.inl (e1.symm ▸ g1)⟩
    · exact Or.inr ⟨e0.trans f0, Or.inr ⟨e1.trans f1, Or.inl (WPoly.lt_trans h2' g2)⟩⟩
    · exact Or.inr ⟨e0.trans f0, Or.inr ⟨e1.trans f1, Or.inl (f2 ▸ h2')⟩⟩
  · rcases h2 with g0 | ⟨f0, g1 | ⟨f1, g2 | ⟨f2, g3⟩⟩⟩
    · exact Or.inl (e0.symm ▸ g0)
    · exact Or.inr ⟨e0.trans f0, Or.inl (e1.symm ▸ g1)⟩
    · exact Or.inr ⟨e0.trans f0, Or.inr ⟨e1.trans f1, Or.inl (e2.symm ▸ g2)⟩⟩
    · exact Or.inr ⟨e0.trans f0, Or.inr ⟨e1.trans f1, Or.inr ⟨e2.trans f2, WPoly.lt_trans h3 g3⟩⟩⟩

private lemma strict_of_adj {n : ℕ} (f : Fin n → WCHMat)
    (hadj : ∀ k : Fin (n - 1),
      Lt (f ⟨k.val, by omega⟩) (f ⟨k.val + 1, by omega⟩)) :
    Function.Injective f := by
  have hlt : ∀ {i j : Fin n}, i.val < j.val → Lt (f i) (f j) := by
    intro i j hij
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hij
    induction d generalizing j with
    | zero =>
      have hj : j = ⟨i.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hj]
      exact hadj ⟨i.val, by omega⟩
    | succ d ih =>
      have hmid : i.val + 1 + d < n := by omega
      have h1 : Lt (f i) (f ⟨i.val + 1 + d, hmid⟩) :=
        ih (j := ⟨i.val + 1 + d, hmid⟩) (by dsimp; omega) (by dsimp; omega)
      have hj : j = ⟨(i.val + 1 + d) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hj]
      exact lt_trans h1 (hadj ⟨i.val + 1 + d, by omega⟩)
  intro i j hij
  rcases Nat.lt_trichotomy i.val j.val with h | h | h
  · exfalso; exact lt_irrefl _ (hij ▸ hlt h)
  · exact Fin.ext h
  · exfalso; exact lt_irrefl _ (hij.symm ▸ hlt h)

end WCHMat

/-! ### Weeks relators and `24 × 55` witness tables -/

/-- First defining relator `a² b² a² b⁻¹ a b⁻¹` of SnapPy's Weeks manifold presentation. -/
def weeksRel1 : List Gen := [.a, .a, .b, .b, .a, .a, .bi, .a, .bi]

/-- Second defining relator `a² b² a⁻¹ b a⁻¹ b²` of SnapPy's Weeks manifold presentation. -/
def weeksRel2 : List Gen := [.a, .a, .b, .b, .ai, .b, .ai, .b, .b]

/-- The 24 left-factor words of the Weeks non-UP witness, sorted by `WCHMat` normal form. -/
def weeksAWord (i : Fin 24) : List Gen :=
  match i.val with
  | 0 => [.ai, .b, .ai, .b]
  | 1 => [.b, .ai, .b, .a, .a, .b]
  | 2 => [.bi, .a, .a, .b]
  | 3 => [.bi, .bi]
  | 4 => [.ai, .b, .ai, .ai, .ai]
  | 5 => [.bi, .ai, .b, .ai, .b]
  | 6 => [.b, .a, .b]
  | 7 => [.b, .ai, .ai, .ai, .bi]
  | 8 => [.bi, .ai, .ai, .bi]
  | 9 => [.a, .a, .b]
  | 10 => [.b, .b, .b, .a, .a]
  | 11 => [.bi, .bi, .ai, .b]
  | 12 => [.b, .ai, .bi, .ai, .ai, .bi]
  | 13 => [.b, .ai, .bi]
  | 14 => [.b, .ai]
  | 15 => [.bi]
  | 16 => [.bi, .bi, .bi]
  | 17 => [.bi, .bi, .ai, .b, .ai, .b]
  | 18 => [.b, .ai, .bi, .a, .a, .b]
  | 19 => [.b, .ai, .ai, .b]
  | 20 => [.bi, .bi, .a, .a, .b]
  | 21 => []
  | 22 => [.bi, .bi, .bi, .a, .a, .b]
  | _ => [.b, .ai, .bi, .a, .bi]

/-- The 55 right-factor words of the Weeks non-UP witness, sorted by `WCHMat` normal form. -/
def weeksBWord (j : Fin 55) : List Gen :=
  match j.val with
  | 0 => [.bi, .ai, .bi, .a, .b, .b]
  | 1 => [.bi, .ai, .bi, .ai]
  | 2 => [.b, .a, .a, .bi]
  | 3 => [.b, .a, .b, .a]
  | 4 => [.b, .a, .bi, .a, .b, .b]
  | 5 => [.bi, .ai, .b, .a]
  | 6 => [.b, .a, .bi, .ai]
  | 7 => [.bi, .ai, .b, .ai, .ai]
  | 8 => [.bi, .ai, .bi, .a, .a]
  | 9 => [.b, .a, .b, .ai, .ai]
  | 10 => [.bi, .ai, .bi, .bi, .bi]
  | 11 => [.b, .a, .b, .ai, .bi, .bi]
  | 12 => [.bi, .ai, .b, .ai, .bi, .bi]
  | 13 => [.a, .a, .b, .a, .a]
  | 14 => [.bi, .ai, .b, .b, .b]
  | 15 => [.ai, .ai, .bi, .ai, .ai]
  | 16 => [.b, .a, .bi, .a, .a]
  | 17 => [.b, .b]
  | 18 => [.bi, .ai, .ai, .b]
  | 19 => [.b, .a, .b, .b, .b]
  | 20 => [.bi, .bi]
  | 21 => [.b, .b, .ai, .bi, .bi]
  | 22 => [.b, .a]
  | 23 => [.b, .a, .b]
  | 24 => [.bi, .ai]
  | 25 => [.b, .b, .ai]
  | 26 => [.b, .b, .a]
  | 27 => [.a, .b, .b]
  | 28 => [.bi, .ai, .b]
  | 29 => [.a]
  | 30 => [.bi, .bi, .a]
  | 31 => [.b, .a, .bi]
  | 32 => [.ai]
  | 33 => [.b, .a, .bi, .bi, .bi]
  | 34 => [.b, .b, .b, .b]
  | 35 => [.b, .a, .bi, .a]
  | 36 => [.bi, .bi, .ai]
  | 37 => []
  | 38 => [.ai, .bi, .bi]
  | 39 => [.bi, .bi, .bi, .bi]
  | 40 => [.bi, .ai, .bi]
  | 41 => [.bi, .bi, .a, .b, .b]
  | 42 => [.b, .a, .bi, .ai, .bi, .bi]
  | 43 => [.b, .a, .a, .bi, .ai]
  | 44 => [.bi, .ai, .ai, .b, .a]
  | 45 => [.bi, .ai, .ai, .b, .b, .b]
  | 46 => [.b, .a, .b, .ai]
  | 47 => [.bi, .ai, .b, .ai]
  | 48 => [.b, .b, .ai, .ai]
  | 49 => [.bi, .ai, .bi, .a]
  | 50 => [.bi, .bi, .a, .a]
  | 51 => [.bi, .ai, .bi, .ai, .bi, .bi]
  | 52 => [.b, .a, .a, .bi, .bi, .bi]
  | 53 => [.b, .a, .b, .a, .b, .b]
  | _ => [.bi, .ai, .b, .a, .b, .b]

private def weeksACH (i : Fin 24) : WCHMat :=
  match i.val with
  | 0 => ⟨⟨-1, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, -1, 0⟩⟩
  | 1 => ⟨⟨-1, 0, 0⟩, ⟨0, 0, 1⟩, ⟨-1, 1, 0⟩, ⟨1, 0, -1⟩⟩
  | 2 => ⟨⟨-1, 0, 1⟩, ⟨0, -1, 0⟩, ⟨-1, -1, 1⟩, ⟨0, 0, 1⟩⟩
  | 3 => ⟨⟨-1, 0, 1⟩, ⟨0, 0, 0⟩, ⟨0, -1, 0⟩, ⟨0, 0, 0⟩⟩
  | 4 => ⟨⟨-1, 1, 0⟩, ⟨-1, 0, 0⟩, ⟨-1, 0, 0⟩, ⟨0, 1, 0⟩⟩
  | 5 => ⟨⟨0, -1, 0⟩, ⟨0, 1, 0⟩, ⟨2, 1, -1⟩, ⟨0, 0, -1⟩⟩
  | 6 => ⟨⟨0, -1, 0⟩, ⟨1, 0, 0⟩, ⟨0, -1, 1⟩, ⟨0, 0, 0⟩⟩
  | 7 => ⟨⟨0, 0, 0⟩, ⟨-1, -1, 1⟩, ⟨-1, 0, 0⟩, ⟨1, 0, 0⟩⟩
  | 8 => ⟨⟨0, 0, 0⟩, ⟨0, -1, 0⟩, ⟨-1, 0, 1⟩, ⟨0, 0, 0⟩⟩
  | 9 => ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨-1, 0, 0⟩, ⟨0, 1, 0⟩⟩
  | 10 => ⟨⟨0, 0, 0⟩, ⟨0, 1, -1⟩, ⟨1, 1, -1⟩, ⟨-1, 0, 0⟩⟩
  | 11 => ⟨⟨0, 0, 0⟩, ⟨0, 1, 0⟩, ⟨1, 0, -1⟩, ⟨1, 0, -1⟩⟩
  | 12 => ⟨⟨0, 0, 0⟩, ⟨1, 0, -1⟩, ⟨1, -1, 0⟩, ⟨0, 0, 0⟩⟩
  | 13 => ⟨⟨0, 0, 1⟩, ⟨1, 0, -1⟩, ⟨0, -1, 0⟩, ⟨0, 1, 0⟩⟩
  | 14 => ⟨⟨0, 1, 0⟩, ⟨0, -1, 0⟩, ⟨0, 0, 0⟩, ⟨1, 0, 0⟩⟩
  | 15 => ⟨⟨0, 1, 0⟩, ⟨0, 0, 0⟩, ⟨-1, 0, 0⟩, ⟨0, 0, 0⟩⟩
  | 16 => ⟨⟨1, -1, 0⟩, ⟨0, 0, 0⟩, ⟨1, 0, -1⟩, ⟨0, 0, 0⟩⟩
  | 17 => ⟨⟨1, 0, -1⟩, ⟨0, 0, 1⟩, ⟨-1, 1, 0⟩, ⟨-1, 0, 0⟩⟩
  | 18 => ⟨⟨1, 0, -1⟩, ⟨0, 1, -1⟩, ⟨2, 0, -1⟩, ⟨-1, 0, 1⟩⟩
  | 19 => ⟨⟨1, 0, 0⟩, ⟨0, -1, 0⟩, ⟨0, -1, 1⟩, ⟨0, 0, 0⟩⟩
  | 20 => ⟨⟨1, 0, 0⟩, ⟨0, 0, -1⟩, ⟨2, 0, -1⟩, ⟨1, 0, 0⟩⟩
  | 21 => ⟨⟨1, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩
  | 22 => ⟨⟨1, 1, -1⟩, ⟨-1, 0, 0⟩, ⟨0, 2, -1⟩, ⟨0, 1, -1⟩⟩
  | _ => ⟨⟨1, 1, -1⟩, ⟨-1, 0, 1⟩, ⟨1, 0, -1⟩, ⟨0, -1, 1⟩⟩

private def weeksBCH (j : Fin 55) : WCHMat :=
  match j.val with
  | 0 => ⟨⟨-3, -1, 2⟩, ⟨-1, 0, 1⟩, ⟨-1, 2, 0⟩, ⟨-1, 1, -1⟩⟩
  | 1 => ⟨⟨-3, -1, 2⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 1, -1⟩⟩
  | 2 => ⟨⟨-2, -1, 1⟩, ⟨1, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 0, -1⟩⟩
  | 3 => ⟨⟨-2, -1, 1⟩, ⟨1, 1, -1⟩, ⟨1, 1, -1⟩, ⟨0, 1, -1⟩⟩
  | 4 => ⟨⟨-2, -1, 2⟩, ⟨0, 0, 0⟩, ⟨-2, 1, 0⟩, ⟨0, 1, 0⟩⟩
  | 5 => ⟨⟨-2, -1, 2⟩, ⟨0, 1, 0⟩, ⟨1, 0, -1⟩, ⟨0, 1, -1⟩⟩
  | 6 => ⟨⟨-2, -1, 2⟩, ⟨1, 0, -1⟩, ⟨0, 1, 0⟩, ⟨0, 1, -1⟩⟩
  | 7 => ⟨⟨-2, 0, 1⟩, ⟨-1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 1, -1⟩⟩
  | 8 => ⟨⟨-2, 0, 2⟩, ⟨1, 0, -1⟩, ⟨1, -1, 0⟩, ⟨1, 1, -1⟩⟩
  | 9 => ⟨⟨-2, 1, 1⟩, ⟨0, 0, 0⟩, ⟨0, 1, -1⟩, ⟨1, 1, -1⟩⟩
  | 10 => ⟨⟨-1, -2, 2⟩, ⟨1, 0, -1⟩, ⟨1, -1, 0⟩, ⟨0, 1, 0⟩⟩
  | 11 => ⟨⟨-1, -2, 2⟩, ⟨2, 2, -2⟩, ⟨2, 0, -1⟩, ⟨-1, 1, -1⟩⟩
  | 12 => ⟨⟨-1, -2, 3⟩, ⟨0, 0, -1⟩, ⟨2, -1, -1⟩, ⟨0, 1, 0⟩⟩
  | 13 => ⟨⟨-1, -1, 1⟩, ⟨-1, 0, 0⟩, ⟨1, 0, 0⟩, ⟨0, 0, 0⟩⟩
  | 14 => ⟨⟨-1, -1, 1⟩, ⟨-1, 0, 1⟩, ⟨-1, 1, 0⟩, ⟨-1, 1, 0⟩⟩
  | 15 => ⟨⟨-1, -1, 1⟩, ⟨1, 0, 0⟩, ⟨-1, 0, 0⟩, ⟨0, 0, 0⟩⟩
  | 16 => ⟨⟨-1, -1, 1⟩, ⟨2, 1, -1⟩, ⟨1, 0, -1⟩, ⟨0, 1, -1⟩⟩
  | 17 => ⟨⟨-1, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 0⟩⟩
  | 18 => ⟨⟨-1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨1, 1, -1⟩, ⟨0, 0, -1⟩⟩
  | 19 => ⟨⟨-1, 0, 1⟩, ⟨-1, 0, 0⟩, ⟨-1, 1, -1⟩, ⟨0, 1, 0⟩⟩
  | 20 => ⟨⟨-1, 0, 1⟩, ⟨0, 0, 0⟩, ⟨0, -1, 0⟩, ⟨0, 0, 0⟩⟩
  | 21 => ⟨⟨-1, 1, 0⟩, ⟨-1, -1, 2⟩, ⟨-1, -1, 1⟩, ⟨1, -1, 0⟩⟩
  | 22 => ⟨⟨0, -1, 0⟩, ⟨0, 1, 0⟩, ⟨0, 1, 0⟩, ⟨-1, 0, 0⟩⟩
  | 23 => ⟨⟨0, -1, 0⟩, ⟨1, 0, 0⟩, ⟨0, -1, 1⟩, ⟨0, 0, 0⟩⟩
  | 24 => ⟨⟨0, -1, 1⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨-1, 0, 0⟩⟩
  | 25 => ⟨⟨0, -1, 1⟩, ⟨1, 0, -1⟩, ⟨0, 0, 0⟩, ⟨0, 1, 0⟩⟩
  | 26 => ⟨⟨0, 0, -1⟩, ⟨-1, 0, 1⟩, ⟨0, 0, 1⟩, ⟨0, -1, 0⟩⟩
  | 27 => ⟨⟨0, 0, 0⟩, ⟨-1, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 1, 0⟩⟩
  | 28 => ⟨⟨0, 0, 0⟩, ⟨1, 0, 0⟩, ⟨0, -1, 1⟩, ⟨0, -1, 0⟩⟩
  | 29 => ⟨⟨0, 0, 0⟩, ⟨1, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩
  | 30 => ⟨⟨0, 0, 1⟩, ⟨-1, 0, 0⟩, ⟨0, 0, -1⟩, ⟨0, 1, 0⟩⟩
  | 31 => ⟨⟨0, 1, -1⟩, ⟨-1, 0, 1⟩, ⟨0, 1, 0⟩, ⟨0, -1, 0⟩⟩
  | 32 => ⟨⟨0, 1, 0⟩, ⟨-1, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩
  | 33 => ⟨⟨1, -1, 1⟩, ⟨1, 1, -2⟩, ⟨1, 0, -1⟩, ⟨-1, 1, 0⟩⟩
  | 34 => ⟨⟨1, 0, -1⟩, ⟨0, 0, 0⟩, ⟨1, -1, 0⟩, ⟨0, 0, 0⟩⟩
  | 35 => ⟨⟨1, 0, -1⟩, ⟨0, 0, 1⟩, ⟨0, -1, 1⟩, ⟨0, -1, 0⟩⟩
  | 36 => ⟨⟨1, 0, -1⟩, ⟨1, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, -1, 0⟩⟩
  | 37 => ⟨⟨1, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩
  | 38 => ⟨⟨1, 0, 0⟩, ⟨1, 0, -1⟩, ⟨0, 0, -1⟩, ⟨0, 1, 0⟩⟩
  | 39 => ⟨⟨1, 1, -2⟩, ⟨0, 0, 0⟩, ⟨-1, 1, 0⟩, ⟨0, 0, 0⟩⟩
  | 40 => ⟨⟨1, 1, -1⟩, ⟨-1, 0, 0⟩, ⟨0, 1, -1⟩, ⟨0, 0, 0⟩⟩
  | 41 => ⟨⟨1, 1, -1⟩, ⟨1, 0, -1⟩, ⟨1, 0, 0⟩, ⟨1, -1, 0⟩⟩
  | 42 => ⟨⟨1, 2, -1⟩, ⟨-2, -2, 2⟩, ⟨-2, -1, 1⟩, ⟨1, -1, 1⟩⟩
  | 43 => ⟨⟨2, -1, -1⟩, ⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ⟨-1, -1, 1⟩⟩
  | 44 => ⟨⟨2, 0, -1⟩, ⟨-1, 0, 1⟩, ⟨-1, 0, 0⟩, ⟨-1, -1, 1⟩⟩
  | 45 => ⟨⟨2, 0, -1⟩, ⟨1, 0, 0⟩, ⟨0, -2, 1⟩, ⟨0, -1, 1⟩⟩
  | 46 => ⟨⟨2, 1, -2⟩, ⟨-1, 0, 1⟩, ⟨0, 0, 0⟩, ⟨0, -1, 1⟩⟩
  | 47 => ⟨⟨2, 1, -2⟩, ⟨0, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, -1, 0⟩⟩
  | 48 => ⟨⟨2, 1, -1⟩, ⟨-1, 0, 0⟩, ⟨0, -1, 0⟩, ⟨0, 0, 1⟩⟩
  | 49 => ⟨⟨2, 1, -1⟩, ⟨0, -1, 0⟩, ⟨-1, -1, 1⟩, ⟨0, -1, 1⟩⟩
  | 50 => ⟨⟨2, 1, -1⟩, ⟨0, -1, 0⟩, ⟨-1, 0, 0⟩, ⟨0, 0, 1⟩⟩
  | 51 => ⟨⟨2, 2, -3⟩, ⟨-1, -1, 1⟩, ⟨-2, 1, 1⟩, ⟨0, -1, 1⟩⟩
  | 52 => ⟨⟨2, 2, -2⟩, ⟨-2, -1, 1⟩, ⟨-1, 1, 0⟩, ⟨0, -1, 1⟩⟩
  | 53 => ⟨⟨3, 1, -2⟩, ⟨0, 0, 0⟩, ⟨1, -2, 0⟩, ⟨0, -1, 1⟩⟩
  | _ => ⟨⟨3, 1, -2⟩, ⟨1, 0, -1⟩, ⟨1, -1, 0⟩, ⟨1, -1, 1⟩⟩

/-- Row `i` of the partner index table for the Weeks `24 × 55` witness. -/
def weeksPartnerRow (i : Fin 24) : List (Fin 24 × Fin 55) :=
  match i.val with
  | 0 =>
    [(2, 27), (2, 32), (15, 20), (11, 29), (11, 41), (2, 26), (11, 36), (2, 48),
     (15, 13), (15, 7), (2, 20), (11, 38), (2, 21), (2, 42), (2, 34), (9, 7),
     (9, 13), (2, 19), (15, 30), (4, 18), (2, 31), (9, 39), (3, 32), (11, 37),
     (4, 29), (8, 10), (9, 50), (2, 53), (2, 17), (2, 3), (2, 35), (11, 20),
     (2, 46), (11, 39), (9, 41), (11, 30), (2, 6), (2, 23), (2, 11), (2, 33),
     (2, 37), (2, 4), (11, 13), (3, 24), (4, 22), (15, 41), (11, 32), (2, 25),
     (9, 36), (2, 29), (2, 16), (2, 38), (15, 39), (11, 27), (2, 15)]
  | 1 =>
    [(14, 4), (14, 6), (14, 25), (7, 29), (7, 41), (14, 3), (7, 36), (12, 15),
     (14, 16), (14, 15), (14, 33), (7, 38), (14, 11), (12, 16), (14, 19), (7, 54),
     (7, 50), (7, 28), (14, 17), (7, 17), (7, 10), (7, 12), (18, 8), (7, 37),
     (6, 44), (7, 47), (7, 5), (7, 0), (14, 23), (7, 49), (6, 19), (7, 20),
     (7, 1), (7, 39), (7, 14), (7, 30), (12, 48), (7, 40), (7, 51), (12, 21),
     (14, 31), (12, 34), (7, 13), (14, 48), (14, 26), (14, 34), (7, 32), (14, 46),
     (7, 7), (14, 35), (12, 26), (14, 42), (14, 21), (7, 27), (14, 53)]
  | 2 =>
    [(3, 4), (3, 6), (3, 25), (11, 49), (0, 41), (3, 3), (0, 36), (3, 9),
     (3, 16), (3, 15), (3, 33), (11, 51), (3, 11), (3, 8), (3, 19), (0, 54),
     (0, 50), (0, 28), (3, 17), (9, 30), (3, 2), (0, 12), (22, 8), (11, 40),
     (3, 22), (0, 47), (0, 5), (0, 0), (3, 23), (0, 49), (3, 18), (11, 10),
     (0, 1), (0, 39), (0, 14), (0, 30), (3, 43), (0, 40), (0, 51), (3, 52),
     (3, 31), (3, 45), (0, 13), (3, 48), (3, 26), (3, 34), (11, 1), (3, 46),
     (0, 7), (3, 35), (3, 44), (3, 42), (3, 21), (11, 0), (3, 53)]
  | 3 =>
    [(5, 4), (5, 6), (5, 25), (2, 5), (2, 0), (5, 3), (2, 1), (5, 9),
     (5, 16), (5, 15), (5, 33), (2, 12), (5, 11), (5, 8), (5, 19), (6, 0),
     (2, 8), (6, 40), (5, 17), (2, 14), (5, 2), (6, 51), (15, 29), (2, 28),
     (5, 22), (6, 1), (6, 49), (8, 45), (5, 23), (8, 18), (5, 18), (2, 40),
     (8, 43), (2, 10), (6, 28), (2, 49), (5, 43), (6, 10), (8, 8), (5, 52),
     (5, 31), (5, 45), (2, 51), (5, 48), (5, 26), (5, 34), (2, 47), (5, 46),
     (2, 43), (5, 35), (5, 44), (5, 42), (5, 21), (2, 54), (5, 53)]
  | 4 =>
    [(11, 4), (11, 6), (11, 25), (17, 49), (22, 41), (11, 3), (22, 36), (11, 9),
     (11, 16), (11, 15), (11, 33), (17, 51), (11, 11), (11, 8), (11, 19), (22, 54),
     (22, 50), (22, 28), (11, 17), (17, 28), (11, 2), (22, 12), (15, 50), (17, 40),
     (11, 22), (22, 47), (22, 5), (22, 0), (11, 23), (22, 49), (11, 18), (17, 10),
     (22, 1), (22, 39), (22, 14), (22, 30), (11, 43), (22, 40), (22, 51), (11, 52),
     (11, 31), (11, 45), (22, 13), (11, 48), (11, 26), (11, 34), (17, 1), (11, 46),
     (22, 7), (11, 35), (11, 44), (11, 42), (11, 21), (17, 0), (11, 53)]
  | 5 =>
    [(20, 27), (20, 32), (8, 52), (3, 5), (3, 0), (20, 26), (3, 1), (20, 48),
     (3, 13), (3, 7), (16, 2), (3, 12), (20, 21), (20, 42), (20, 34), (2, 7),
     (2, 13), (20, 19), (3, 30), (3, 14), (20, 31), (2, 39), (15, 36), (3, 28),
     (8, 9), (0, 10), (2, 50), (20, 53), (20, 17), (20, 3), (20, 35), (3, 40),
     (20, 46), (3, 10), (2, 41), (3, 49), (20, 6), (20, 23), (20, 11), (20, 33),
     (20, 37), (20, 4), (3, 51), (16, 24), (3, 50), (3, 41), (3, 47), (20, 25),
     (2, 36), (20, 29), (20, 16), (20, 38), (3, 39), (3, 54), (20, 15)]
  | 6 =>
    [(13, 4), (13, 6), (9, 22), (12, 29), (12, 41), (13, 3), (12, 36), (10, 15),
     (13, 16), (13, 15), (8, 2), (12, 38), (13, 11), (10, 16), (13, 19), (12, 54),
     (12, 50), (12, 28), (13, 17), (12, 17), (10, 25), (12, 12), (8, 32), (12, 37),
     (9, 18), (12, 47), (12, 5), (12, 0), (13, 23), (12, 49), (10, 17), (12, 20),
     (12, 1), (12, 39), (12, 14), (12, 30), (10, 48), (12, 40), (12, 51), (10, 21),
     (13, 31), (10, 34), (12, 13), (8, 24), (13, 26), (13, 34), (12, 32), (13, 46),
     (12, 7), (9, 24), (10, 26), (13, 42), (13, 21), (12, 27), (13, 53)]
  | 7 =>
    [(1, 27), (1, 32), (13, 37), (19, 29), (19, 41), (1, 26), (19, 36), (1, 48),
     (13, 38), (10, 24), (12, 25), (19, 38), (1, 21), (1, 42), (1, 34), (19, 54),
     (19, 50), (19, 28), (13, 29), (19, 17), (19, 10), (19, 12), (9, 43), (19, 37),
     (18, 49), (9, 10), (19, 5), (19, 0), (1, 17), (19, 49), (1, 35), (19, 20),
     (19, 1), (19, 39), (19, 14), (19, 30), (1, 6), (19, 40), (19, 51), (1, 33),
     (1, 37), (1, 4), (19, 13), (12, 22), (23, 22), (13, 27), (18, 22), (1, 25),
     (19, 7), (1, 29), (1, 16), (1, 38), (10, 2), (19, 27), (1, 15)]
  | 8 =>
    [(9, 27), (9, 32), (13, 33), (21, 5), (21, 0), (9, 26), (21, 1), (9, 48),
     (21, 13), (21, 7), (9, 20), (21, 12), (9, 21), (9, 42), (9, 34), (21, 9),
     (21, 8), (9, 19), (16, 22), (21, 14), (9, 31), (21, 52), (15, 32), (21, 28),
     (13, 48), (21, 2), (21, 44), (9, 53), (9, 17), (9, 3), (9, 35), (21, 40),
     (9, 46), (21, 10), (21, 45), (21, 49), (9, 6), (9, 23), (9, 11), (9, 33),
     (9, 37), (9, 4), (21, 51), (15, 24), (21, 50), (21, 41), (20, 22), (9, 25),
     (21, 43), (9, 29), (9, 16), (9, 38), (21, 39), (21, 54), (9, 15)]
  | 9 =>
    [(15, 4), (15, 6), (14, 37), (8, 29), (8, 41), (15, 3), (8, 36), (11, 54),
     (14, 38), (12, 24), (15, 33), (8, 38), (15, 11), (11, 50), (15, 19), (8, 54),
     (8, 50), (8, 28), (13, 22), (21, 18), (11, 47), (8, 12), (13, 25), (8, 37),
     (13, 35), (8, 47), (8, 5), (8, 0), (15, 23), (8, 49), (11, 28), (8, 20),
     (8, 1), (8, 39), (8, 14), (8, 30), (11, 7), (8, 40), (8, 51), (11, 12),
     (15, 31), (11, 14), (8, 13), (14, 32), (15, 26), (14, 27), (6, 22), (15, 46),
     (8, 7), (15, 35), (11, 5), (15, 42), (12, 2), (8, 27), (15, 53)]
  | 10 =>
    [(18, 27), (18, 32), (13, 20), (13, 5), (13, 0), (18, 26), (13, 1), (18, 48),
     (13, 13), (13, 7), (18, 20), (13, 12), (18, 21), (18, 42), (18, 34), (13, 9),
     (13, 8), (13, 18), (13, 30), (13, 14), (18, 31), (13, 52), (12, 43), (13, 28),
     (7, 9), (12, 10), (13, 44), (18, 53), (18, 17), (18, 3), (18, 35), (13, 40),
     (18, 46), (13, 10), (13, 45), (13, 49), (18, 6), (18, 23), (18, 11), (18, 33),
     (18, 37), (18, 4), (13, 51), (13, 36), (13, 50), (13, 41), (13, 47), (18, 25),
     (13, 43), (18, 29), (18, 16), (18, 38), (13, 39), (13, 54), (18, 15)]
  | 11 =>
    [(0, 27), (0, 32), (22, 10), (4, 5), (4, 0), (15, 44), (4, 1), (15, 43),
     (4, 13), (4, 7), (0, 20), (4, 12), (15, 52), (15, 51), (15, 45), (4, 9),
     (4, 8), (15, 14), (4, 30), (4, 14), (15, 40), (4, 52), (4, 24), (4, 28),
     (22, 43), (4, 2), (4, 44), (15, 54), (15, 18), (15, 5), (15, 49), (4, 40),
     (15, 47), (4, 10), (4, 45), (4, 49), (15, 1), (15, 28), (15, 12), (15, 10),
     (0, 37), (15, 0), (4, 51), (4, 36), (4, 50), (4, 41), (4, 47), (15, 2),
     (4, 43), (0, 29), (15, 8), (0, 38), (4, 39), (4, 54), (15, 9)]
  | 12 =>
    [(21, 53), (21, 46), (14, 20), (14, 5), (14, 0), (6, 26), (14, 1), (6, 48),
     (14, 13), (14, 7), (13, 2), (14, 12), (6, 21), (6, 42), (6, 34), (14, 9),
     (14, 8), (14, 18), (14, 30), (14, 14), (6, 31), (14, 52), (13, 32), (14, 28),
     (15, 15), (14, 2), (14, 44), (6, 53), (21, 19), (6, 3), (6, 35), (14, 40),
     (6, 46), (14, 10), (14, 45), (14, 49), (6, 6), (6, 23), (6, 11), (6, 33),
     (21, 23), (6, 4), (14, 51), (13, 24), (14, 50), (14, 41), (14, 47), (6, 25),
     (14, 43), (21, 3), (6, 16), (21, 11), (14, 39), (14, 54), (6, 15)]
  | 13 =>
    [(10, 4), (10, 6), (21, 31), (21, 26), (21, 27), (10, 3), (21, 32), (10, 9),
     (21, 42), (21, 48), (10, 33), (21, 21), (10, 11), (10, 8), (10, 19), (6, 9),
     (6, 8), (6, 18), (18, 19), (21, 34), (7, 52), (6, 52), (14, 29), (21, 17),
     (14, 36), (16, 16), (14, 22), (7, 45), (10, 23), (18, 24), (10, 18), (21, 37),
     (14, 24), (21, 20), (6, 45), (15, 22), (10, 43), (7, 2), (7, 8), (10, 52),
     (10, 31), (10, 45), (21, 38), (21, 6), (21, 16), (21, 4), (21, 25), (10, 46),
     (16, 35), (10, 35), (10, 44), (10, 42), (21, 33), (21, 15), (10, 53)]
  | 14 =>
    [(12, 4), (12, 6), (1, 20), (1, 5), (1, 0), (12, 3), (1, 1), (12, 9),
     (1, 13), (1, 7), (12, 33), (1, 12), (12, 11), (12, 8), (12, 19), (1, 9),
     (1, 8), (18, 45), (1, 30), (1, 14), (15, 21), (1, 52), (1, 24), (1, 28),
     (7, 43), (1, 2), (1, 44), (15, 34), (12, 23), (15, 17), (12, 18), (1, 40),
     (15, 48), (1, 10), (1, 45), (1, 49), (10, 22), (15, 25), (15, 16), (12, 52),
     (12, 31), (12, 45), (1, 51), (1, 36), (1, 50), (1, 41), (1, 47), (12, 46),
     (1, 43), (12, 35), (12, 44), (12, 42), (1, 39), (1, 54), (12, 53)]
  | 15 =>
    [(0, 4), (0, 6), (0, 25), (9, 5), (9, 0), (0, 3), (9, 1), (17, 24),
     (0, 16), (0, 15), (0, 33), (9, 12), (0, 11), (16, 38), (0, 19), (9, 9),
     (18, 52), (16, 34), (0, 17), (9, 14), (16, 37), (9, 52), (21, 29), (9, 28),
     (21, 36), (18, 18), (21, 22), (16, 15), (0, 23), (16, 26), (16, 29), (9, 40),
     (16, 25), (19, 47), (18, 9), (9, 49), (16, 32), (16, 17), (16, 21), (16, 20),
     (0, 31), (16, 27), (9, 51), (0, 48), (0, 26), (0, 34), (9, 47), (22, 22),
     (18, 2), (0, 35), (0, 44), (0, 42), (0, 21), (9, 54), (0, 53)]
  | 16 =>
    [(17, 4), (17, 6), (17, 25), (20, 5), (20, 0), (17, 3), (20, 1), (17, 9),
     (17, 16), (17, 15), (17, 33), (20, 12), (17, 11), (17, 8), (17, 19), (20, 9),
     (20, 8), (20, 18), (17, 17), (20, 14), (17, 2), (20, 52), (20, 24), (20, 28),
     (17, 22), (20, 2), (20, 44), (0, 45), (17, 23), (22, 24), (17, 18), (20, 40),
     (0, 43), (20, 10), (18, 44), (20, 49), (17, 43), (0, 2), (0, 8), (17, 52),
     (17, 31), (17, 45), (20, 51), (17, 48), (17, 26), (17, 34), (20, 47), (17, 46),
     (20, 43), (17, 35), (17, 44), (17, 42), (17, 21), (20, 54), (17, 53)]
  | 17 =>
    [(22, 27), (22, 32), (0, 52), (16, 5), (16, 0), (22, 26), (16, 1), (22, 48),
     (16, 13), (16, 7), (22, 20), (16, 12), (22, 21), (22, 42), (22, 34), (20, 7),
     (20, 13), (20, 30), (16, 30), (16, 14), (22, 31), (20, 39), (3, 36), (16, 28),
     (0, 9), (20, 20), (20, 50), (22, 53), (22, 17), (22, 3), (22, 35), (16, 40),
     (22, 46), (16, 10), (20, 41), (16, 49), (22, 6), (22, 23), (22, 11), (22, 33),
     (22, 37), (22, 4), (16, 51), (16, 36), (16, 50), (16, 41), (16, 47), (22, 25),
     (20, 36), (22, 29), (22, 16), (22, 38), (16, 39), (16, 54), (22, 15)]
  | 18 =>
    [(23, 27), (23, 32), (7, 22), (10, 29), (10, 41), (23, 26), (10, 36), (23, 48),
     (1, 22), (9, 45), (19, 2), (10, 38), (23, 21), (23, 42), (23, 34), (10, 54),
     (10, 50), (23, 19), (9, 2), (21, 35), (23, 31), (10, 12), (19, 32), (10, 37),
     (7, 18), (10, 47), (10, 5), (23, 53), (23, 17), (23, 3), (23, 35), (10, 20),
     (23, 46), (10, 39), (10, 14), (10, 30), (23, 6), (23, 23), (23, 11), (23, 33),
     (23, 37), (23, 4), (10, 13), (19, 24), (20, 45), (1, 18), (10, 32), (23, 25),
     (10, 7), (23, 29), (23, 16), (23, 38), (9, 8), (10, 27), (23, 15)]
  | 19 =>
    [(1, 53), (1, 46), (23, 20), (23, 5), (23, 0), (7, 26), (23, 1), (7, 48),
     (23, 13), (23, 7), (1, 31), (23, 12), (7, 21), (7, 42), (7, 34), (23, 9),
     (23, 8), (23, 18), (23, 30), (23, 14), (7, 31), (23, 52), (23, 24), (23, 28),
     (18, 43), (23, 2), (23, 44), (7, 53), (1, 19), (7, 3), (7, 35), (23, 40),
     (7, 46), (23, 10), (23, 45), (23, 49), (7, 6), (7, 23), (7, 11), (7, 33),
     (1, 23), (7, 4), (23, 51), (23, 36), (23, 50), (23, 41), (23, 47), (7, 25),
     (23, 43), (1, 3), (7, 16), (1, 11), (23, 39), (23, 54), (7, 15)]
  | 20 =>
    [(16, 4), (16, 6), (21, 24), (5, 29), (5, 41), (16, 3), (5, 36), (16, 9),
     (6, 2), (15, 27), (16, 33), (5, 38), (16, 11), (16, 8), (16, 19), (5, 54),
     (5, 50), (5, 28), (15, 37), (2, 30), (5, 10), (5, 12), (21, 47), (5, 37),
     (21, 30), (5, 47), (5, 5), (5, 0), (16, 23), (5, 49), (22, 19), (5, 20),
     (5, 1), (5, 39), (5, 14), (5, 30), (16, 43), (5, 40), (5, 51), (16, 52),
     (16, 31), (16, 45), (5, 13), (16, 48), (2, 24), (6, 24), (5, 32), (16, 46),
     (5, 7), (6, 43), (16, 44), (16, 42), (15, 38), (5, 27), (16, 53)]
  | 21 =>
    [(8, 4), (8, 6), (8, 25), (6, 29), (6, 41), (8, 3), (6, 36), (5, 24),
     (8, 16), (8, 15), (8, 33), (6, 38), (8, 11), (22, 52), (8, 19), (6, 54),
     (6, 50), (2, 45), (8, 17), (6, 17), (22, 18), (6, 12), (9, 44), (6, 37),
     (8, 22), (6, 47), (6, 5), (2, 9), (8, 23), (2, 44), (22, 44), (6, 20),
     (2, 2), (6, 39), (6, 14), (6, 30), (22, 2), (22, 45), (2, 52), (3, 20),
     (8, 31), (22, 9), (6, 13), (8, 48), (8, 26), (8, 34), (6, 32), (8, 46),
     (6, 7), (8, 35), (8, 44), (8, 42), (8, 21), (6, 27), (8, 53)]
  | 22 =>
    [(4, 27), (4, 32), (0, 22), (17, 29), (17, 41), (4, 26), (17, 36), (4, 48),
     (2, 22), (3, 27), (4, 20), (17, 38), (4, 21), (4, 42), (4, 34), (17, 54),
     (17, 50), (4, 19), (3, 37), (16, 18), (4, 31), (17, 12), (0, 46), (17, 37),
     (0, 18), (17, 47), (17, 5), (4, 53), (4, 17), (4, 3), (4, 35), (17, 20),
     (4, 46), (17, 39), (17, 14), (17, 30), (4, 6), (4, 23), (4, 11), (4, 33),
     (4, 37), (4, 4), (17, 13), (11, 24), (3, 29), (2, 18), (17, 32), (4, 25),
     (17, 7), (0, 24), (4, 16), (4, 38), (3, 38), (17, 27), (4, 15)]
  | _ =>
    [(19, 4), (19, 6), (19, 25), (10, 49), (18, 41), (19, 3), (18, 36), (19, 9),
     (19, 16), (19, 15), (19, 33), (10, 51), (19, 11), (19, 8), (19, 19), (18, 54),
     (18, 50), (18, 28), (7, 19), (10, 28), (18, 10), (18, 12), (7, 44), (10, 40),
     (19, 22), (18, 47), (18, 5), (18, 0), (19, 23), (7, 24), (19, 18), (10, 10),
     (18, 1), (18, 39), (18, 14), (18, 30), (19, 43), (18, 40), (18, 51), (19, 52),
     (19, 31), (19, 45), (18, 13), (19, 48), (19, 26), (19, 34), (10, 1), (19, 46),
     (18, 7), (19, 35), (19, 44), (19, 42), (19, 21), (10, 0), (19, 53)]

/-- Partner index `(i', j') ≠ (i, j)` with `A[i'] * B[j'] = A[i] * B[j]` in `WCHMat`. -/
def weeksPartner (i : Fin 24) (j : Fin 55) : Fin 24 × Fin 55 :=
  (weeksPartnerRow i).getD j.val (0, 0)

private def checkWeeksA : Bool :=
  checkFin 24 fun i => decide (WCHMat.evalWord (weeksAWord i) = weeksACH i)

private def checkWeeksB : Bool :=
  checkFin 55 fun j => decide (WCHMat.evalWord (weeksBWord j) = weeksBCH j)

private def checkWeeksASorted : Bool :=
  checkFin 23 fun k => WCHMat.ltB (weeksACH ⟨k.val, by omega⟩) (weeksACH ⟨k.val + 1, by omega⟩)

private def checkWeeksBSorted : Bool :=
  checkFin 54 fun k => WCHMat.ltB (weeksBCH ⟨k.val, by omega⟩) (weeksBCH ⟨k.val + 1, by omega⟩)

private def checkWeeksRowAux (q : WCHMat.Quad) (i : Fin 24) :
    ℕ → List (Fin 24 × Fin 55) → Bool
  | _, [] => true
  | j, p :: ps =>
    if hj : j < 55 then
      let okNe := decide (p ≠ (i, ⟨j, hj⟩))
      let okMul := decide (WCHMat.mulQuad q (weeksBCH ⟨j, hj⟩) =
        WCHMat.mul (weeksACH p.1) (weeksBCH p.2))
      okNe && okMul && checkWeeksRowAux q i (j + 1) ps
    else
      false

private lemma checkWeeksRowAux_sound (q : WCHMat.Quad) (i : Fin 24) :
    ∀ (k : ℕ) (ps : List (Fin 24 × Fin 55)),
      checkWeeksRowAux q i k ps = true →
      ∀ (r : ℕ), r < ps.length → (hkr : k + r < 55) →
        let p := ps.getD r (0, 0)
        p ≠ (i, ⟨k + r, hkr⟩) ∧
        WCHMat.mulQuad q (weeksBCH ⟨k + r, hkr⟩) =
          WCHMat.mul (weeksACH p.1) (weeksBCH p.2) := by
  intro k ps
  induction ps generalizing k with
  | nil => intro _ r hr; simp at hr
  | cons hd tl ih =>
    intro h r hr hkr
    unfold checkWeeksRowAux at h
    have hk : k < 55 := by omega
    simp only [hk, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hne, hmul⟩, htl⟩
    cases r with
    | zero =>
      simp only [List.getD_cons_zero]
      exact ⟨hne, hmul⟩
    | succ r' =>
      simp only [List.getD_cons_succ]
      have hr' : r' < tl.length := by simpa using hr
      have hkr' : (k + 1) + r' < 55 := by omega
      have hres := ih (k + 1) htl r' hr' hkr'
      have hfin : (⟨(k + 1) + r', hkr'⟩ : Fin 55) = ⟨k + (r' + 1), hkr⟩ :=
        Fin.ext (by dsimp; omega)
      simpa [hfin] using hres

private def checkWeeksRow (i : Fin 24) : Bool :=
  decide ((weeksPartnerRow i).length = 55) &&
    checkWeeksRowAux (WCHMat.toQuad (weeksACH i)) i 0 (weeksPartnerRow i)

private lemma weeksRel1_ch : WCHMat.evalWord weeksRel1 = WCHMat.one := by decide +kernel
private lemma weeksRel2_ch : WCHMat.evalWord weeksRel2 = WCHMat.one := by decide +kernel
private lemma checkWeeksA_ok : checkWeeksA = true := by decide +kernel
private lemma checkWeeksB_ok : checkWeeksB = true := by decide +kernel
private lemma checkWeeksASorted_ok : checkWeeksASorted = true := by decide +kernel
private lemma checkWeeksBSorted_ok : checkWeeksBSorted = true := by decide +kernel
private lemma checkWeeksRow_ok : checkFin 24 checkWeeksRow = true := by decide +kernel

/-- Single exported kernel-checked witness theorem for the Weeks manifold `m003(-3,1)`:
both defining relators vanish in `WCHMat`, the 24 left factors and 55 right factors are pairwise
distinct in `WCHMat`, and every `(i, j)` cell shares its product with a distinct partner cell. -/
theorem weeks_ch_witness :
    WCHMat.evalWord weeksRel1 = WCHMat.one ∧
    WCHMat.evalWord weeksRel2 = WCHMat.one ∧
    Function.Injective (fun i : Fin 24 => WCHMat.evalWord (weeksAWord i)) ∧
    Function.Injective (fun j : Fin 55 => WCHMat.evalWord (weeksBWord j)) ∧
    ∀ (i : Fin 24) (j : Fin 55),
      let p := weeksPartner i j
      p ≠ (i, j) ∧
      WCHMat.mul (WCHMat.evalWord (weeksAWord i)) (WCHMat.evalWord (weeksBWord j)) =
        WCHMat.mul (WCHMat.evalWord (weeksAWord p.1)) (WCHMat.evalWord (weeksBWord p.2)) := by
  have hA : ∀ i : Fin 24, WCHMat.evalWord (weeksAWord i) = weeksACH i := fun i =>
    of_decide_eq_true (checkFin_eq_true checkWeeksA_ok i)
  have hB : ∀ j : Fin 55, WCHMat.evalWord (weeksBWord j) = weeksBCH j := fun j =>
    of_decide_eq_true (checkFin_eq_true checkWeeksB_ok j)
  have hA_inj : Function.Injective weeksACH :=
    WCHMat.strict_of_adj weeksACH fun k =>
      (WCHMat.ltB_eq_true_iff _ _).mp (checkFin_eq_true checkWeeksASorted_ok k)
  have hB_inj : Function.Injective weeksBCH :=
    WCHMat.strict_of_adj weeksBCH fun k =>
      (WCHMat.ltB_eq_true_iff _ _).mp (checkFin_eq_true checkWeeksBSorted_ok k)
  refine ⟨weeksRel1_ch, weeksRel2_ch, ?_, ?_, ?_⟩
  · intro i₁ i₂ h
    dsimp only at h
    rw [hA, hA] at h
    exact hA_inj h
  · intro j₁ j₂ h
    dsimp only at h
    rw [hB, hB] at h
    exact hB_inj h
  · intro i j
    have hrow := checkFin_eq_true checkWeeksRow_ok i
    simp only [checkWeeksRow, Bool.and_eq_true, decide_eq_true_eq] at hrow
    have hres := checkWeeksRowAux_sound (WCHMat.toQuad (weeksACH i)) i 0 (weeksPartnerRow i)
      hrow.2 j.val (by omega) (by omega)
    have hj : (⟨0 + j.val, by omega⟩ : Fin 55) = j := Fin.ext (by dsimp; omega)
    simpa only [weeksPartner, hj, hA, hB, WCHMat.mul] using hres

end Collision.CraiLin.Proof
