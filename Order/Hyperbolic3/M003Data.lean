module

public import Order.Hyperbolic3.CayleyHamilton

/-!
# Witness data for the closed hyperbolic 3-manifold `m003(-4,3)`

This data module isolates the `15 × 21` non-unique-product witness and relator evaluations for
`m003(-4,3)` inside the computable 4-dimensional Cayley–Hamilton algebra `MCHMat` over
`ℤ[θ] / (θ⁴ - θ³ - θ² + θ - 1)` (with traces `x = θ`, `y = 1 + 2θ - θ³`, `z = -1 + θ + θ² - θ³`).
All combinatorial identities are verified by `decide +kernel` and exposed behind the single
theorem `m003_ch_witness`.
-/

@[expose] public section

namespace Collision.CraiLin.Proof

/-! ### Computable ring `ℤ[θ] / (θ⁴ - θ³ - θ² + θ - 1)` -/

/-- Elements of `ℤ[θ] / (θ⁴ - θ³ - θ² + θ - 1)` represented as 4-tuples `(c0, c1, c2, c3)`. -/
structure MPoly where
  /-- Constant coefficient. -/
  c0 : ℤ
  /-- Coefficient of `θ`. -/
  c1 : ℤ
  /-- Coefficient of `θ²`. -/
  c2 : ℤ
  /-- Coefficient of `θ³`. -/
  c3 : ℤ
  deriving DecidableEq

namespace MPoly

/-- Zero in `MPoly`. -/
def zero : MPoly := ⟨0, 0, 0, 0⟩

/-- One in `MPoly`. -/
def one : MPoly := ⟨1, 0, 0, 0⟩

/-- Addition in `MPoly`. -/
def add (p q : MPoly) : MPoly :=
  ⟨p.c0 + q.c0, p.c1 + q.c1, p.c2 + q.c2, p.c3 + q.c3⟩

/-- Subtraction in `MPoly`. -/
def sub (p q : MPoly) : MPoly :=
  ⟨p.c0 - q.c0, p.c1 - q.c1, p.c2 - q.c2, p.c3 - q.c3⟩

/-- Negation in `MPoly`. -/
def neg (p : MPoly) : MPoly := ⟨-p.c0, -p.c1, -p.c2, -p.c3⟩

/-- Multiplication in `ℤ[θ] / (θ⁴ - θ³ - θ² + θ - 1)`. -/
def mul (p q : MPoly) : MPoly :=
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

/-- Multiplication by `x = θ`. -/
def mulX (p : MPoly) : MPoly :=
  ⟨p.c3, p.c0 - p.c3, p.c1 + p.c3, p.c2 + p.c3⟩

/-- Multiplication by `y = 1 + 2θ - θ³`. -/
def mulY (p : MPoly) : MPoly :=
  ⟨p.c0 - p.c1 - p.c2, 2 * p.c0 + 2 * p.c1 - p.c3, p.c1 + p.c2, -p.c0 - p.c1 + p.c3⟩

/-- Multiplication by `z = -1 + θ + θ² - θ³`. -/
def mulZ (p : MPoly) : MPoly :=
  ⟨-p.c0 - p.c1, p.c0 - p.c2, p.c0 - p.c3, -p.c0⟩

/-- Strict lexicographic order on `MPoly` as a `Bool`. -/
def ltB (p q : MPoly) : Bool :=
  decide (p.c0 < q.c0) ||
    (decide (p.c0 = q.c0) &&
      (decide (p.c1 < q.c1) ||
        (decide (p.c1 = q.c1) &&
          (decide (p.c2 < q.c2) || (decide (p.c2 = q.c2) && decide (p.c3 < q.c3))))))

/-- Strict lexicographic order on `MPoly` as a `Prop`. -/
def Lt (p q : MPoly) : Prop :=
  p.c0 < q.c0 ∨ (p.c0 = q.c0 ∧
    (p.c1 < q.c1 ∨ (p.c1 = q.c1 ∧ (p.c2 < q.c2 ∨ (p.c2 = q.c2 ∧ p.c3 < q.c3)))))

lemma ltB_eq_true_iff (p q : MPoly) : ltB p q = true ↔ Lt p q := by
  simp [ltB, Lt]

lemma lt_irrefl (p : MPoly) : ¬ Lt p p := by
  simp [Lt]

lemma lt_trans {a b c : MPoly} (h1 : Lt a b) (h2 : Lt b c) : Lt a c := by
  simp only [Lt] at h1 h2 ⊢
  omega

end MPoly

/-! ### 4-dimensional Cayley–Hamilton algebra for `m003(-4,3)` -/

/-- Elements of the 4-dimensional Cayley–Hamilton algebra spanned by `{1, a, b, ab}` over
`ℤ[θ] / (θ⁴ - θ³ - θ² + θ - 1)`. -/
structure MCHMat where
  /-- Coefficient of `1`. -/
  k0 : MPoly
  /-- Coefficient of `a`. -/
  k1 : MPoly
  /-- Coefficient of `b`. -/
  k2 : MPoly
  /-- Coefficient of `a * b`. -/
  k3 : MPoly
  deriving DecidableEq

namespace MCHMat

/-- Zero element in `MCHMat`. -/
def zero : MCHMat := ⟨MPoly.zero, MPoly.zero, MPoly.zero, MPoly.zero⟩

/-- Identity element `1` in `MCHMat`. -/
def one : MCHMat := ⟨MPoly.one, MPoly.zero, MPoly.zero, MPoly.zero⟩

/-- Addition in `MCHMat`. -/
def add (u v : MCHMat) : MCHMat :=
  ⟨MPoly.add u.k0 v.k0, MPoly.add u.k1 v.k1, MPoly.add u.k2 v.k2, MPoly.add u.k3 v.k3⟩

/-- Negation in `MCHMat`. -/
def neg (u : MCHMat) : MCHMat :=
  ⟨MPoly.neg u.k0, MPoly.neg u.k1, MPoly.neg u.k2, MPoly.neg u.k3⟩

/-- Scalar multiplication by `MPoly` in `MCHMat`. -/
def smul (c : MPoly) (u : MCHMat) : MCHMat :=
  ⟨MPoly.mul c u.k0, MPoly.mul c u.k1, MPoly.mul c u.k2, MPoly.mul c u.k3⟩

/-- Right multiplication by `a` in `MCHMat` (using `z - x y = -θ`). -/
def mulA (u : MCHMat) : MCHMat :=
  ⟨MPoly.sub (MPoly.sub (MPoly.neg (MPoly.mulX u.k2)) (MPoly.mulY u.k3)) u.k1,
   MPoly.add (MPoly.add u.k0 (MPoly.mulX u.k1)) (MPoly.add (MPoly.mulY u.k2) (MPoly.mulZ u.k3)),
   MPoly.add (MPoly.mulX u.k2) u.k3,
   MPoly.neg u.k2⟩

/-- Right multiplication by `b` in `MCHMat`. -/
def mulB (u : MCHMat) : MCHMat :=
  ⟨MPoly.neg u.k2,
   MPoly.neg u.k3,
   MPoly.add u.k0 (MPoly.mulY u.k2),
   MPoly.add u.k1 (MPoly.mulY u.k3)⟩

/-- Right multiplication by `a⁻¹ = x · 1 - a` in `MCHMat`. -/
def mulAi (u : MCHMat) : MCHMat :=
  ⟨MPoly.add (MPoly.add (MPoly.mulX u.k0) u.k1) (MPoly.add (MPoly.mulX u.k2) (MPoly.mulY u.k3)),
   MPoly.sub (MPoly.sub (MPoly.neg u.k0) (MPoly.mulY u.k2)) (MPoly.mulZ u.k3),
   MPoly.neg u.k3,
   MPoly.add u.k2 (MPoly.mulX u.k3)⟩

/-- Right multiplication by `b⁻¹ = y · 1 - b` in `MCHMat`. -/
def mulBi (u : MCHMat) : MCHMat :=
  ⟨MPoly.add (MPoly.mulY u.k0) u.k2,
   MPoly.add (MPoly.mulY u.k1) u.k3,
   MPoly.neg u.k0,
   MPoly.neg u.k1⟩

/-- Single generator step in `MCHMat`. -/
def step (u : MCHMat) : Gen → MCHMat
  | .a => mulA u
  | .ai => mulAi u
  | .b => mulB u
  | .bi => mulBi u

/-- Evaluate a word `List Gen` in `MCHMat`. -/
def evalWord (w : List Gen) : MCHMat :=
  w.foldl step one

/-- Precomputed right-action basis `(u, u a, u b, u a b)`. -/
structure Quad where
  /-- `u`. -/
  u : MCHMat
  /-- `u * a`. -/
  uA : MCHMat
  /-- `u * b`. -/
  uB : MCHMat
  /-- `u * a * b`. -/
  uAB : MCHMat

/-- Build the precomputed basis `Quad` for `u`. -/
def toQuad (u : MCHMat) : Quad :=
  let uA := mulA u
  ⟨u, uA, mulB u, mulB uA⟩

/-- Multiply using a precomputed `Quad`. -/
def mulQuad (q : Quad) (v : MCHMat) : MCHMat :=
  add (add (smul v.k0 q.u) (smul v.k1 q.uA))
    (add (smul v.k2 q.uB) (smul v.k3 q.uAB))

/-- Multiplication in `MCHMat`. -/
def mul (u v : MCHMat) : MCHMat :=
  mulQuad (toQuad u) v

/-- Strict lexicographic order on `MCHMat` as a `Bool`. -/
def ltB (u v : MCHMat) : Bool :=
  MPoly.ltB u.k0 v.k0 || (decide (u.k0 = v.k0) &&
    (MPoly.ltB u.k1 v.k1 || (decide (u.k1 = v.k1) &&
      (MPoly.ltB u.k2 v.k2 || (decide (u.k2 = v.k2) && MPoly.ltB u.k3 v.k3)))))

/-- Strict lexicographic order on `MCHMat` as a `Prop`. -/
def Lt (u v : MCHMat) : Prop :=
  MPoly.Lt u.k0 v.k0 ∨ (u.k0 = v.k0 ∧
    (MPoly.Lt u.k1 v.k1 ∨ (u.k1 = v.k1 ∧
      (MPoly.Lt u.k2 v.k2 ∨ (u.k2 = v.k2 ∧ MPoly.Lt u.k3 v.k3)))))

lemma ltB_eq_true_iff (u v : MCHMat) : ltB u v = true ↔ Lt u v := by
  simp [ltB, Lt, MPoly.ltB_eq_true_iff]

lemma lt_irrefl (u : MCHMat) : ¬ Lt u u := by
  rintro (h0 | ⟨-, h1 | ⟨-, h2 | ⟨-, h3⟩⟩⟩)
  · exact MPoly.lt_irrefl _ h0
  · exact MPoly.lt_irrefl _ h1
  · exact MPoly.lt_irrefl _ h2
  · exact MPoly.lt_irrefl _ h3

lemma lt_trans {a b c : MCHMat} (h1 : Lt a b) (h2 : Lt b c) : Lt a c := by
  rcases h1 with h0 | ⟨e0, h1 | ⟨e1, h2' | ⟨e2, h3⟩⟩⟩
  · rcases h2 with g0 | ⟨f0, -⟩
    · exact Or.inl (MPoly.lt_trans h0 g0)
    · exact Or.inl (f0 ▸ h0)
  · rcases h2 with g0 | ⟨f0, g1 | ⟨f1, -⟩⟩
    · exact Or.inl (e0.symm ▸ g0)
    · exact Or.inr ⟨e0.trans f0, Or.inl (MPoly.lt_trans h1 g1)⟩
    · exact Or.inr ⟨e0.trans f0, Or.inl (f1 ▸ h1)⟩
  · rcases h2 with g0 | ⟨f0, g1 | ⟨f1, g2 | ⟨f2, -⟩⟩⟩
    · exact Or.inl (e0.symm ▸ g0)
    · exact Or.inr ⟨e0.trans f0, Or.inl (e1.symm ▸ g1)⟩
    · exact Or.inr ⟨e0.trans f0, Or.inr ⟨e1.trans f1, Or.inl (MPoly.lt_trans h2' g2)⟩⟩
    · exact Or.inr ⟨e0.trans f0, Or.inr ⟨e1.trans f1, Or.inl (f2 ▸ h2')⟩⟩
  · rcases h2 with g0 | ⟨f0, g1 | ⟨f1, g2 | ⟨f2, g3⟩⟩⟩
    · exact Or.inl (e0.symm ▸ g0)
    · exact Or.inr ⟨e0.trans f0, Or.inl (e1.symm ▸ g1)⟩
    · exact Or.inr ⟨e0.trans f0, Or.inr ⟨e1.trans f1, Or.inl (e2.symm ▸ g2)⟩⟩
    · exact Or.inr ⟨e0.trans f0, Or.inr ⟨e1.trans f1, Or.inr ⟨e2.trans f2, MPoly.lt_trans h3 g3⟩⟩⟩

private lemma strict_of_adj {n : ℕ} (f : Fin n → MCHMat)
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

end MCHMat

/-! ### `m003(-4,3)` relators and `15 × 21` witness tables -/

/-- First defining relator `a b a b a⁻¹ b² a⁻¹ b` of SnapPy's `m003(-4,3)` presentation. -/
def m003Rel1 : List Gen := [.a, .b, .a, .b, .ai, .b, .b, .ai, .b]

/-- Second defining relator `(a² b a⁻¹ b)³ a² b⁻¹` of SnapPy's `m003(-4,3)` presentation. -/
def m003Rel2 : List Gen :=
  [.a, .a, .b, .ai, .b, .a, .a, .b, .ai, .b, .a, .a, .b, .ai, .b, .a, .a, .bi]

/-- The 15 left-factor words of the `m003(-4,3)` non-UP witness, sorted by `MCHMat` normal form. -/
def m003AWord (i : Fin 15) : List Gen :=
  match i.val with
  | 0 => [.ai, .ai, .b, .a, .bi, .a]
  | 1 => [.ai, .ai, .ai, .bi, .a, .bi, .a, .a, .bi, .a]
  | 2 => [.ai, .bi, .bi, .a]
  | 3 => [.ai, .ai, .b, .a, .a, .bi, .a]
  | 4 => [.ai, .ai, .b, .ai, .bi, .a, .bi, .ai]
  | 5 => [.b, .ai, .b, .ai, .ai, .bi, .a, .bi, .ai]
  | 6 => [.ai, .bi, .ai]
  | 7 => [.b, .ai, .b, .ai]
  | 8 => [.b, .ai, .b, .ai, .bi, .a, .bi, .ai]
  | 9 => [.b, .ai, .ai, .bi, .a, .bi, .a, .a, .bi, .a]
  | 10 => [.ai, .bi, .ai, .ai, .bi, .a, .bi, .ai]
  | 11 => [.ai, .bi, .a, .bi, .a]
  | 12 => [.b]
  | 13 => [.ai]
  | _ => [.b, .ai, .b, .a, .bi, .a]

/-- The 21 right-factor words of the `m003(-4,3)` non-UP witness, sorted by `MCHMat` normal form. -/
def m003BWord (j : Fin 21) : List Gen :=
  match j.val with
  | 0 => [.ai, .b, .ai, .b]
  | 1 => [.ai, .ai]
  | 2 => [.ai, .ai, .bi, .a, .bi, .ai]
  | 3 => [.bi, .ai]
  | 4 => [.ai, .b, .ai, .b, .a]
  | 5 => [.a, .b, .ai, .b, .ai]
  | 6 => [.ai, .b, .ai, .ai, .bi, .a, .bi, .ai]
  | 7 => [.bi, .ai, .bi, .a]
  | 8 => [.ai, .b]
  | 9 => [.ai]
  | 10 => [.bi, .ai, .b, .ai, .b, .a, .a, .bi, .ai]
  | 11 => [.ai, .b, .ai, .ai, .bi, .a, .bi, .a]
  | 12 => [.a, .b, .ai, .b, .a, .bi, .ai]
  | 13 => [.ai, .b, .ai, .ai, .bi, .a, .bi, .ai, .ai, .ai]
  | 14 => [.bi, .ai, .b, .ai, .b, .a, .a, .bi, .a]
  | 15 => [.a, .b, .ai, .b]
  | 16 => [.ai, .b, .a]
  | 17 => [.bi]
  | 18 => [.ai, .ai, .bi, .a, .bi, .a]
  | 19 => [.bi, .ai, .bi, .a, .a]
  | _ => [.a, .b, .ai, .b, .a, .bi]

private def m003ACH (i : Fin 15) : MCHMat :=
  match i.val with
  | 0 => ⟨⟨-3, 1, 2, -1⟩, ⟨1, -3, -1, 2⟩, ⟨3, 1, -2, 0⟩, ⟨-1, 3, 1, -2⟩⟩
  | 1 => ⟨⟨-2, -2, 1, 1⟩, ⟨2, -2, -2, 1⟩, ⟨1, 3, 0, -1⟩, ⟨-2, 2, 1, -1⟩⟩
  | 2 => ⟨⟨-2, 0, 1, 0⟩, ⟨1, -2, -1, 1⟩, ⟨2, 2, -1, -1⟩, ⟨-1, 2, 1, -1⟩⟩
  | 3 => ⟨⟨-1, -3, 0, 1⟩, ⟨3, -1, -1, 1⟩, ⟨0, 3, 1, -2⟩, ⟨-2, 1, 1, -1⟩⟩
  | 4 => ⟨⟨-1, -2, 0, 1⟩, ⟨2, -1, -1, 1⟩, ⟨-1, 2, 1, -2⟩, ⟨-1, 0, 1, 0⟩⟩
  | 5 => ⟨⟨-1, -1, 0, 0⟩, ⟨2, -1, -1, 1⟩, ⟨0, 1, 0, 0⟩, ⟨-1, 1, 0, -1⟩⟩
  | 6 => ⟨⟨-1, 0, 0, 0⟩, ⟨1, -1, -1, 1⟩, ⟨-1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩
  | 7 => ⟨⟨-1, 0, 1, 0⟩, ⟨1, -2, -1, 1⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩⟩
  | 8 => ⟨⟨-1, 1, 1, -1⟩, ⟨0, -2, 0, 1⟩, ⟨1, 0, 0, 0⟩, ⟨0, 1, 0, -1⟩⟩
  | 9 => ⟨⟨-1, 2, 1, -1⟩, ⟨0, -2, 0, 1⟩, ⟨1, -1, -1, 0⟩, ⟨1, 1, 0, 0⟩⟩
  | 10 => ⟨⟨0, -3, 0, 2⟩, ⟨2, 0, -2, 0⟩, ⟨-1, 2, 1, -1⟩, ⟨-1, 0, 1, 0⟩⟩
  | 11 => ⟨⟨0, -1, 0, 1⟩, ⟨1, 0, -1, 0⟩, ⟨0, 1, 0, -1⟩, ⟨0, 0, 1, 0⟩⟩
  | 12 => ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩
  | 13 => ⟨⟨0, 1, 0, 0⟩, ⟨-1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩
  | _ => ⟨⟨0, 2, 0, -1⟩, ⟨-1, 0, 0, 0⟩, ⟨1, -2, -1, 2⟩, ⟨1, 0, -1, 0⟩⟩

private def m003BCH (j : Fin 21) : MCHMat :=
  match j.val with
  | 0 => ⟨⟨-1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, -1, 0, 0⟩⟩
  | 1 => ⟨⟨-1, 0, 1, 0⟩, ⟨0, -1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩
  | 2 => ⟨⟨-1, 1, 1, -1⟩, ⟨0, -1, 0, 1⟩, ⟨0, 0, -1, 0⟩, ⟨0, 1, 0, 0⟩⟩
  | 3 => ⟨⟨-1, 1, 1, -1⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩⟩
  | 4 => ⟨⟨-1, 2, 1, -2⟩, ⟨-1, 0, 1, 0⟩, ⟨0, -1, 0, 1⟩, ⟨0, 0, -1, 0⟩⟩
  | 5 => ⟨⟨-1, 2, 1, -1⟩, ⟨0, 0, 0, 0⟩, ⟨0, -1, 0, 0⟩, ⟨0, 0, 1, 0⟩⟩
  | 6 => ⟨⟨0, -2, -1, 1⟩, ⟨1, -1, 0, 1⟩, ⟨0, 1, 0, -1⟩, ⟨0, 0, 0, 0⟩⟩
  | 7 => ⟨⟨0, 0, 0, 0⟩, ⟨0, -1, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨-1, 1, 1, -1⟩⟩
  | 8 => ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨-1, 0, 0, 0⟩⟩
  | 9 => ⟨⟨0, 1, 0, 0⟩, ⟨-1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩
  | 10 => ⟨⟨0, 2, 0, -1⟩, ⟨0, 0, 0, 0⟩, ⟨0, -1, 0, 1⟩, ⟨0, 1, 0, -1⟩⟩
  | 11 => ⟨⟨0, 2, 1, -1⟩, ⟨-1, 1, 1, -1⟩, ⟨-1, -1, 0, 0⟩, ⟨1, -1, 0, 1⟩⟩
  | 12 => ⟨⟨0, 2, 1, -1⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, -1, 0⟩, ⟨-1, 1, 1, 0⟩⟩
  | 13 => ⟨⟨0, 3, 0, -2⟩, ⟨0, 1, 0, 0⟩, ⟨0, -1, 0, 1⟩, ⟨-1, 1, 0, -1⟩⟩
  | 14 => ⟨⟨1, -3, -1, 1⟩, ⟨1, -1, 0, 1⟩, ⟨0, 2, 0, -1⟩, ⟨-1, 0, 0, 0⟩⟩
  | 15 => ⟨⟨1, 0, 0, 0⟩, ⟨0, -1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩⟩
  | 16 => ⟨⟨1, 2, -1, -1⟩, ⟨0, 1, 0, 0⟩, ⟨-1, 0, 1, 0⟩, ⟨0, -1, 0, 0⟩⟩
  | 17 => ⟨⟨1, 2, 0, -1⟩, ⟨0, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩
  | 18 => ⟨⟨2, -1, -1, 1⟩, ⟨0, 1, 0, -1⟩, ⟨-1, 1, 1, -1⟩, ⟨0, -1, 0, 1⟩⟩
  | 19 => ⟨⟨3, -1, -2, 1⟩, ⟨1, 0, -1, 0⟩, ⟨-1, 2, 1, -1⟩, ⟨-1, 0, 0, 0⟩⟩
  | _ => ⟨⟨3, 0, -2, 1⟩, ⟨1, 0, -1, 0⟩, ⟨-1, 1, 1, -1⟩, ⟨0, 0, 1, 0⟩⟩

/-- Row `i` of the partner index table for the `m003(-4,3)` `15 × 21` witness. -/
def m003PartnerRow (i : Fin 15) : List (Fin 15 × Fin 21) :=
  match i.val with
  | 0 =>
    [(6, 7), (6, 12), (6, 13), (1, 0), (6, 19), (1, 1), (6, 10), (1, 8),
     (10, 6), (6, 20), (1, 2), (6, 14), (1, 3), (1, 5), (1, 18), (1, 9),
     (1, 11), (1, 4), (6, 6), (1, 16), (1, 17)]
  | 1 =>
    [(0, 3), (0, 5), (0, 10), (4, 0), (0, 17), (4, 1), (6, 15), (4, 8),
     (0, 7), (0, 15), (4, 2), (2, 7), (4, 3), (4, 5), (4, 18), (4, 9),
     (4, 11), (4, 4), (0, 14), (4, 16), (4, 17)]
  | 2 =>
    [(7, 7), (7, 12), (7, 13), (3, 0), (7, 19), (3, 1), (7, 10), (3, 8),
     (5, 6), (7, 20), (3, 2), (7, 14), (3, 3), (3, 5), (3, 18), (3, 9),
     (3, 11), (3, 4), (7, 6), (3, 16), (3, 17)]
  | 3 =>
    [(2, 3), (2, 5), (2, 10), (10, 0), (2, 17), (10, 1), (7, 15), (10, 8),
     (0, 16), (2, 15), (10, 2), (11, 8), (6, 0), (6, 1), (10, 18), (10, 9),
     (10, 11), (10, 4), (2, 14), (6, 11), (6, 4)]
  | 4 =>
    [(0, 12), (0, 13), (1, 10), (1, 12), (0, 20), (1, 13), (13, 18), (13, 0),
     (1, 7), (1, 15), (13, 6), (0, 19), (13, 1), (13, 2), (13, 11), (6, 5),
     (1, 19), (1, 20), (1, 14), (13, 4), (13, 9)]
  | 5 =>
    [(11, 3), (11, 5), (11, 10), (7, 0), (11, 17), (7, 1), (13, 17), (7, 8),
     (11, 7), (11, 15), (7, 2), (11, 16), (7, 3), (6, 9), (7, 18), (7, 9),
     (7, 11), (7, 4), (11, 14), (7, 16), (7, 17)]
  | 6 =>
    [(10, 3), (10, 5), (10, 10), (10, 12), (10, 17), (10, 13), (0, 18), (0, 0),
     (10, 7), (7, 5), (0, 6), (10, 16), (0, 1), (0, 2), (0, 11), (13, 8),
     (10, 19), (10, 20), (10, 14), (0, 4), (0, 9)]
  | 7 =>
    [(11, 12), (11, 13), (5, 10), (5, 12), (11, 20), (10, 15), (2, 18), (2, 0),
     (5, 7), (8, 5), (2, 6), (11, 19), (2, 1), (2, 2), (2, 11), (13, 3),
     (5, 19), (5, 20), (5, 14), (2, 4), (2, 9)]
  | 8 =>
    [(9, 3), (9, 5), (9, 10), (9, 12), (9, 17), (9, 13), (12, 18), (12, 0),
     (9, 7), (9, 15), (12, 6), (9, 16), (12, 1), (12, 2), (12, 11), (11, 6),
     (9, 19), (9, 20), (9, 14), (12, 4), (12, 9)]
  | 9 =>
    [(14, 3), (14, 5), (14, 10), (14, 12), (14, 17), (14, 13), (12, 8), (8, 8),
     (14, 7), (14, 15), (8, 2), (14, 16), (8, 3), (5, 15), (8, 18), (8, 9),
     (14, 19), (14, 20), (14, 14), (8, 16), (8, 17)]
  | 10 =>
    [(2, 12), (2, 13), (3, 10), (3, 12), (2, 20), (3, 13), (13, 16), (6, 8),
     (3, 7), (3, 15), (6, 2), (2, 19), (6, 3), (4, 15), (6, 18), (5, 13),
     (3, 19), (3, 20), (3, 14), (6, 16), (6, 17)]
  | 11 =>
    [(12, 3), (12, 5), (12, 10), (12, 12), (12, 17), (12, 13), (13, 5), (5, 8),
     (12, 7), (12, 15), (5, 2), (12, 16), (5, 3), (5, 5), (5, 18), (5, 9),
     (12, 19), (12, 20), (12, 14), (5, 16), (5, 17)]
  | 12 =>
    [(8, 7), (8, 12), (8, 13), (11, 0), (8, 19), (11, 1), (8, 10), (2, 16),
     (13, 15), (8, 20), (11, 2), (8, 14), (5, 0), (5, 1), (11, 18), (11, 9),
     (14, 8), (11, 4), (8, 6), (5, 11), (5, 4)]
  | 13 =>
    [(4, 7), (4, 12), (4, 13), (3, 6), (4, 19), (8, 15), (14, 18), (14, 0),
     (1, 6), (4, 20), (14, 6), (4, 14), (14, 1), (14, 2), (14, 11), (9, 6),
     (0, 8), (2, 8), (4, 6), (14, 4), (14, 9)]
  | _ =>
    [(13, 7), (13, 12), (13, 13), (9, 0), (13, 19), (9, 1), (13, 10), (9, 8),
     (11, 11), (13, 20), (9, 2), (13, 14), (8, 0), (8, 1), (9, 18), (9, 9),
     (9, 11), (9, 4), (4, 10), (8, 11), (8, 4)]

/-- Partner index `(i', j') ≠ (i, j)` with `A[i'] * B[j'] = A[i] * B[j]` in `MCHMat`. -/
def m003Partner (i : Fin 15) (j : Fin 21) : Fin 15 × Fin 21 :=
  (m003PartnerRow i).getD j.val (0, 0)

private def checkM003A : Bool :=
  checkFin 15 fun i => decide (MCHMat.evalWord (m003AWord i) = m003ACH i)

private def checkM003B : Bool :=
  checkFin 21 fun j => decide (MCHMat.evalWord (m003BWord j) = m003BCH j)

private def checkM003ASorted : Bool :=
  checkFin 14 fun k => MCHMat.ltB (m003ACH ⟨k.val, by omega⟩) (m003ACH ⟨k.val + 1, by omega⟩)

private def checkM003BSorted : Bool :=
  checkFin 20 fun k => MCHMat.ltB (m003BCH ⟨k.val, by omega⟩) (m003BCH ⟨k.val + 1, by omega⟩)

private def checkM003RowAux (q : MCHMat.Quad) (i : Fin 15) :
    ℕ → List (Fin 15 × Fin 21) → Bool
  | _, [] => true
  | j, p :: ps =>
    if hj : j < 21 then
      let okNe := decide (p ≠ (i, ⟨j, hj⟩))
      let okMul := decide (MCHMat.mulQuad q (m003BCH ⟨j, hj⟩) =
        MCHMat.mul (m003ACH p.1) (m003BCH p.2))
      okNe && okMul && checkM003RowAux q i (j + 1) ps
    else
      false

private lemma checkM003RowAux_sound (q : MCHMat.Quad) (i : Fin 15) :
    ∀ (k : ℕ) (ps : List (Fin 15 × Fin 21)),
      checkM003RowAux q i k ps = true →
      ∀ (r : ℕ), r < ps.length → (hkr : k + r < 21) →
        let p := ps.getD r (0, 0)
        p ≠ (i, ⟨k + r, hkr⟩) ∧
        MCHMat.mulQuad q (m003BCH ⟨k + r, hkr⟩) =
          MCHMat.mul (m003ACH p.1) (m003BCH p.2) := by
  intro k ps
  induction ps generalizing k with
  | nil => intro _ r hr; simp at hr
  | cons hd tl ih =>
    intro h r hr hkr
    unfold checkM003RowAux at h
    have hk : k < 21 := by omega
    simp only [hk, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hne, hmul⟩, htl⟩
    cases r with
    | zero =>
      simp only [List.getD_cons_zero]
      exact ⟨hne, hmul⟩
    | succ r' =>
      simp only [List.getD_cons_succ]
      have hr' : r' < tl.length := by simpa using hr
      have hkr' : (k + 1) + r' < 21 := by omega
      have hres := ih (k + 1) htl r' hr' hkr'
      have hfin : (⟨(k + 1) + r', hkr'⟩ : Fin 21) = ⟨k + (r' + 1), hkr⟩ :=
        Fin.ext (by dsimp; omega)
      simpa [hfin] using hres

private def checkM003Row (i : Fin 15) : Bool :=
  decide ((m003PartnerRow i).length = 21) &&
    checkM003RowAux (MCHMat.toQuad (m003ACH i)) i 0 (m003PartnerRow i)

private lemma m003Rel1_ch : MCHMat.evalWord m003Rel1 = MCHMat.one := by decide +kernel
private lemma m003Rel2_ch : MCHMat.evalWord m003Rel2 = MCHMat.one := by decide +kernel
private lemma checkM003A_ok : checkM003A = true := by decide +kernel
private lemma checkM003B_ok : checkM003B = true := by decide +kernel
private lemma checkM003ASorted_ok : checkM003ASorted = true := by decide +kernel
private lemma checkM003BSorted_ok : checkM003BSorted = true := by decide +kernel
private lemma checkM003Row_ok : checkFin 15 checkM003Row = true := by decide +kernel

/-- Single exported kernel-checked witness theorem for `m003(-4,3)`:
both defining relators vanish in `MCHMat`, the 15 left factors and 21 right factors are pairwise
distinct in `MCHMat`, and every `(i, j)` cell shares its product with a distinct partner cell. -/
theorem m003_ch_witness :
    MCHMat.evalWord m003Rel1 = MCHMat.one ∧
    MCHMat.evalWord m003Rel2 = MCHMat.one ∧
    Function.Injective (fun i : Fin 15 => MCHMat.evalWord (m003AWord i)) ∧
    Function.Injective (fun j : Fin 21 => MCHMat.evalWord (m003BWord j)) ∧
    ∀ (i : Fin 15) (j : Fin 21),
      let p := m003Partner i j
      p ≠ (i, j) ∧
      MCHMat.mul (MCHMat.evalWord (m003AWord i)) (MCHMat.evalWord (m003BWord j)) =
        MCHMat.mul (MCHMat.evalWord (m003AWord p.1)) (MCHMat.evalWord (m003BWord p.2)) := by
  have hA : ∀ i : Fin 15, MCHMat.evalWord (m003AWord i) = m003ACH i := fun i =>
    of_decide_eq_true (checkFin_eq_true checkM003A_ok i)
  have hB : ∀ j : Fin 21, MCHMat.evalWord (m003BWord j) = m003BCH j := fun j =>
    of_decide_eq_true (checkFin_eq_true checkM003B_ok j)
  have hA_inj : Function.Injective m003ACH :=
    MCHMat.strict_of_adj m003ACH fun k =>
      (MCHMat.ltB_eq_true_iff _ _).mp (checkFin_eq_true checkM003ASorted_ok k)
  have hB_inj : Function.Injective m003BCH :=
    MCHMat.strict_of_adj m003BCH fun k =>
      (MCHMat.ltB_eq_true_iff _ _).mp (checkFin_eq_true checkM003BSorted_ok k)
  refine ⟨m003Rel1_ch, m003Rel2_ch, ?_, ?_, ?_⟩
  · intro i₁ i₂ h
    dsimp only at h
    rw [hA, hA] at h
    exact hA_inj h
  · intro j₁ j₂ h
    dsimp only at h
    rw [hB, hB] at h
    exact hB_inj h
  · intro i j
    have hrow := checkFin_eq_true checkM003Row_ok i
    simp only [checkM003Row, Bool.and_eq_true, decide_eq_true_eq] at hrow
    have hres := checkM003RowAux_sound (MCHMat.toQuad (m003ACH i)) i 0 (m003PartnerRow i)
      hrow.2 j.val (by omega) (by omega)
    have hj : (⟨0 + j.val, by omega⟩ : Fin 21) = j := Fin.ext (by dsimp; omega)
    simpa only [m003Partner, hj, hA, hB, MCHMat.mul] using hres

end Collision.CraiLin.Proof
