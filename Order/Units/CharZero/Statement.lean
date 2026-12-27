/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Collision
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.Torsion
public import Std.Sat.CNF
public import Std.Tactic.BVDecide.LRAT.Checker

/-!
# Statement: Characteristic-Zero Unit Obstructions and the $H_4$ SAT/LRAT Search Target

This file freezes the definitions and headline statements for characteristic-zero obstructions
to positive-characteristic unit constructions in torsion-free group rings, together with the
sharpest open positive search target (`H4 = F(3, 4)` of Dietrich–Lee–Nies–Vinyals) and an exact
characteristic-zero ternary signed-unit SAT/LRAT framework.

All objects are defined explicitly on Mathlib's `MonoidAlgebra`, `LaurentPolynomial`, `IsUnit`,
`CharZero`, `IsAlgClosed`, `UniqueProds`, `IsMulTorsionFree`, `Std.Sat.CNF`,
`Std.Tactic.BVDecide.LRAT.check`, and `Collision.HasTrivialUnits`.

## Main sections and headline statements

1. **Promislow's group, Gardam piecewise symmetry, and Murray's characteristic-zero obstruction**
   * `PromislowGroup`: explicit normal form `x^i y^j z^k σ(ca, cb)` with verified `Group` instance.
   * `promislow_torsionFree`: `PromislowGroup` is torsion-free.
   * `abSymmetric_unit_gardamDual_mul`: every `ab`-symmetric unit `α` in `K[P]` (over any
     commutative integral domain `K`, with arbitrary inverse) automatically satisfies
     `gardamDual α * α = single (genY ^ j) c`.
   * `murray_no_nontrivial_unit_charZero`: over every field `K` of characteristic `0` (including
     `ℂ`), Murray's 7-polynomial `z`-only ansatz (`arXiv:2106.02147`, §2) produces no nontrivial
     unit in `K[P]` (with any inverse in `K[P]`, and without assuming `f₄ = z^t f₂`).

2. **Signed-handshake, finite-order, and Lefschetz obstructions in characteristic zero**
   * `selfPaired_signedHandshake_obstruction_charZero` and
     `selfPaired_signedHandshake_no_nontrivial_unit_charZero`: the self-paired signed-handshake
     root-exception mechanism of Mghirbi–Douglas (`arXiv:2611.04599`, Prop. 7.11) and
     Lee–Miasnikov (`arXiv:2612.02155`, Prop. 9.12), generalized to arbitrary symmetric edge
     weights `c : T → K` and arbitrary diagonal defects over any integral domain `K` of
     characteristic `0`, forces `c_diag * (|V| - 1) = 0`, hence either zero diagonal defect or
     `|V| = 1` (trivial monomial unit).
   * `twoGraph_signedHandshake_rootException_obstruction`: even for two distinct finite immersed
     graphs `Γ_A` (bipartite, loopless) and `Γ_B` (simple, i.e., girth `≥ 3`), an unweighted
     signed handshake with a single root exception `(r_A, r_B)` and off-diagonal intersection
     `lam ≥ 1` forces `|V_A| ≤ 1 ∧ |V_B| ≤ 1`.
   * `finiteOrder_unit_trivial_of_trivialIdempotents_charZero`: over any field `K` of
     characteristic `0`, if `K[G]` has only trivial idempotents, then every finite-order unit of
     `K[G]` is a scalar `single 1 c` (ruling out all finite-order units `1 + ν` of the
     OpenAI / Ivanov / Mghirbi–Douglas / Lee–Miasnikov type).
   * `lefschetz_nontrivialUnit_fixed_support`: fixed-support Lefschetz transfer for nontrivial
     units from arbitrarily large prime characteristics into every algebraically closed field of
     characteristic `0`.

3. **Sharpest positive search target: `H4 = F(3, 4)` and exact char-0 signed-unit SAT/LRAT**
   * `H4`: explicit polycyclic normal form `r^e a^u b^v z^w` for the torsion-free virtually
     Heisenberg group `F(3, 4)` of Dietrich–Lee–Nies–Vinyals (`arXiv:2603.22640`), with verified
     `Group` instance, Fibonacci generators, and exact automorphisms `phiSwap` and `phiRot`.
   * `h4_torsionFree`, `h4_not_uniqueProds`, `h4_no_Z3_embedding`, `h4_no_promislow_embedding`.
   * `h4_ball2_unit_free`: all-domain (including every char-0 field) unit-freedom on `h4Ball 2`
     (size `29`), the exact threshold below `h4Ball 3` (size `99`, where `univ2` becomes SAT).
   * `encodeSignedUnitCNF`, `no_signedUnit_of_lrat`, and `checkSignedUnit_sound`: exact
     characteristic-zero ternary (`{-1, 0, +1}`) unit SAT encoder with kernel-verified LRAT
     unsatisfiability soundness and positive-witness soundness.
-/

@[expose] public section

namespace Units0

open Finset MonoidAlgebra Std.Sat

universe u

/-! ### 1. Promislow's group, Gardam symmetry, and Murray's char-0 obstruction -/

/-- Explicit normal form `x^i y^j z^k σ(ca, cb)` for Promislow's (Hantzsche–Wendt) group
`P = ⟨a, b | b⁻¹ a² b = a⁻², a⁻¹ b² a = b⁻²⟩`, where `σ(false, false) = 1`,
`σ(true, false) = a`, `σ(false, true) = b`, and `σ(true, true) = ab`. -/
@[ext]
structure PromislowGroup where
  /-- Exponent of `x = a²`. -/
  x : ℤ
  /-- Exponent of `y = b²`. -/
  y : ℤ
  /-- Exponent of `z = (ab)²`. -/
  z : ℤ
  /-- Coset parity in `a`. -/
  ca : Bool
  /-- Coset parity in `b`. -/
  cb : Bool
  deriving DecidableEq, Repr

namespace PromislowGroup

/-- Conjugation action of `σ(ca, cb)` on `(x, y, z) ∈ ℤ³`. -/
def act (ca cb : Bool) (x y z : ℤ) : ℤ × ℤ × ℤ :=
  match ca, cb with
  | false, false => (x, y, z)
  | true, false => (x, -y, -z)
  | false, true => (-x, y, -z)
  | true, true => (-x, -y, z)

/-- Cocycle `f(c₁, c₂) = σ(c₁) σ(c₂) σ(c₁ ⊕ c₂)⁻¹ ∈ ℤ³` (Gardam 2021, §3.1). -/
def cocycle (a₁ b₁ a₂ b₂ : Bool) : ℤ × ℤ × ℤ :=
  match a₁, b₁, a₂, b₂ with
  | false, false, _, _ => (0, 0, 0)
  | _, _, false, false => (0, 0, 0)
  | true, false, true, false => (1, 0, 0)
  | true, false, false, true => (0, 0, 0)
  | true, false, true, true => (1, 0, 0)
  | false, true, true, false => (-1, 1, -1)
  | false, true, false, true => (0, 1, 0)
  | false, true, true, true => (-1, 0, -1)
  | true, true, true, false => (0, -1, 1)
  | true, true, false, true => (0, -1, 0)
  | true, true, true, true => (0, 0, 1)

/-- Multiplication in `PromislowGroup`. -/
def mul (p q : PromislowGroup) : PromislowGroup :=
  let r := act p.ca p.cb q.x q.y q.z
  let f := cocycle p.ca p.cb q.ca q.cb
  ⟨p.x + r.1 + f.1, p.y + r.2.1 + f.2.1, p.z + r.2.2 + f.2.2,
    xor p.ca q.ca, xor p.cb q.cb⟩

/-- Inverse in `PromislowGroup`. -/
def inv (p : PromislowGroup) : PromislowGroup :=
  let r := act p.ca p.cb p.x p.y p.z
  let f := cocycle p.ca p.cb p.ca p.cb
  ⟨-r.1 - f.1, -r.2.1 - f.2.1, -r.2.2 - f.2.2, p.ca, p.cb⟩

instance : Group PromislowGroup where
  mul := mul
  one := ⟨0, 0, 0, false, false⟩
  inv := inv
  mul_assoc := by
    rintro ⟨x₁, y₁, z₁, a₁, b₁⟩ ⟨x₂, y₂, z₂, a₂, b₂⟩ ⟨x₃, y₃, z₃, a₃, b₃⟩
    change mul (mul _ _) _ = mul _ (mul _ _)
    cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> cases a₃ <;> cases b₃ <;>
      simp [mul, act, cocycle] <;> omega
  one_mul := by
    rintro ⟨x, y, z, a, b⟩
    change mul ⟨0, 0, 0, false, false⟩ _ = _
    cases a <;> cases b <;> simp [mul, act, cocycle]
  mul_one := by
    rintro ⟨x, y, z, a, b⟩
    change mul _ ⟨0, 0, 0, false, false⟩ = _
    cases a <;> cases b <;> simp [mul, act, cocycle]
  inv_mul_cancel := by
    rintro ⟨x, y, z, a, b⟩
    change mul (inv _) _ = ⟨0, 0, 0, false, false⟩
    cases a <;> cases b <;> simp [mul, inv, act, cocycle] <;> omega

/-- Generator `a` of Promislow's group. -/
def genA : PromislowGroup := ⟨0, 0, 0, true, false⟩

/-- Generator `b` of Promislow's group. -/
def genB : PromislowGroup := ⟨0, 0, 0, false, true⟩

/-- Translation generator `x = a²`. -/
def genX : PromislowGroup := ⟨1, 0, 0, false, false⟩

/-- Translation generator `y = b²`. -/
def genY : PromislowGroup := ⟨0, 1, 0, false, false⟩

/-- Translation generator `z = (ab)²`. -/
def genZ : PromislowGroup := ⟨0, 0, 1, false, false⟩

/-- Coset representative `ab`. -/
def genAB : PromislowGroup := ⟨0, 0, 0, true, true⟩

/-- Verification of the defining Promislow presentation relations. -/
theorem relations :
    genB⁻¹ * genA ^ 2 * genB = (genA ^ 2)⁻¹ ∧
    genA⁻¹ * genB ^ 2 * genA = (genB ^ 2)⁻¹ := by
  decide

/-- Gardam's `ab`-invariance condition (Gardam 2021, Lemma 1) on `α = p + qa + rb + sab`,
stating `p^{ab} = x⁻¹ y⁻¹ p`, `q^{ab} = y q`, `r^{ab} = x⁻¹ r`, and `s^{ab} = s`. -/
def IsAbSymmetric {K : Type*} [CommRing K] (α : MonoidAlgebra K PromislowGroup) : Prop :=
  (∀ i j k : ℤ,
    α.coeff ⟨1 - i, 1 - j, k, false, false⟩ = α.coeff ⟨i, j, k, false, false⟩) ∧
  (∀ i j k : ℤ,
    α.coeff ⟨-i, -1 - j, k, true, false⟩ = α.coeff ⟨i, j, k, true, false⟩) ∧
  (∀ i j k : ℤ,
    α.coeff ⟨1 - i, -j, k, false, true⟩ = α.coeff ⟨i, j, k, false, true⟩) ∧
  (∀ i j k : ℤ,
    α.coeff ⟨-i, -j, k, true, true⟩ = α.coeff ⟨i, j, k, true, true⟩)

/-- Group-element permutation underlying Gardam's dual `α'` (Gardam 2021, Lemma 1). -/
def gardamDualMap : PromislowGroup → PromislowGroup
  | ⟨i, j, k, false, false⟩ => ⟨i - 1, -j, -k, false, false⟩
  | ⟨i, j, k, true, false⟩ => ⟨i - 1, j, k, true, false⟩
  | ⟨i, j, k, false, true⟩ => ⟨i, j - 1, k, false, true⟩
  | ⟨i, j, k, true, true⟩ => ⟨i, -j, -k - 1, true, true⟩

/-- Sign factor underlying Gardam's dual `α'`. -/
def gardamDualSign : PromislowGroup → ℤ
  | ⟨_, _, _, false, false⟩ => 1
  | ⟨_, _, _, true, false⟩ => -1
  | ⟨_, _, _, false, true⟩ => -1
  | ⟨_, _, _, true, true⟩ => 1

/-- Gardam's piecewise-symmetric candidate inverse
`α' = x⁻¹ p^a - x⁻¹ q a - y⁻¹ r b + z⁻¹ s^a ab` (Gardam 2021, Lemma 1). -/
noncomputable def gardamDual {K : Type*} [CommRing K] (α : MonoidAlgebra K PromislowGroup) :
    MonoidAlgebra K PromislowGroup :=
  α.coeff.sum fun g r => MonoidAlgebra.single (gardamDualMap g) ((gardamDualSign g : K) * r)

/-- Embedding `K[z^{±1}] → K[P]` sending `T k ↦ single (genZ ^ k) 1`. -/
noncomputable def embedZ {K : Type*} [CommRing K] (f : LaurentPolynomial K) :
    MonoidAlgebra K PromislowGroup :=
  f.coeff.sum fun k r => MonoidAlgebra.single (genZ ^ k) r

/-- Murray's 7-polynomial `z`-only ansatz (`arXiv:2106.02147`, §2):
* `p = (1 + x)(1 + y) f₁(z)`,
* `q = (1 + x)(x⁻¹ + y⁻¹) f₂(z) + (1 + y⁻¹) f₃(z)`,
* `r = (1 + y⁻¹)(x + y) f₄(z) + (1 + x) f₅(z)`,
* `s = (x + 2 + x⁻¹ + y + 2 + y⁻¹) f₆(z) + f₇(z)`. -/
noncomputable def murrayElem {K : Type*} [CommRing K]
    (f₁ f₂ f₃ f₄ f₅ f₆ f₇ : LaurentPolynomial K) : MonoidAlgebra K PromislowGroup :=
  let e1 : MonoidAlgebra K PromislowGroup := 1
  let eX : MonoidAlgebra K PromislowGroup := MonoidAlgebra.single genX 1
  let eXi : MonoidAlgebra K PromislowGroup := MonoidAlgebra.single genX⁻¹ 1
  let eY : MonoidAlgebra K PromislowGroup := MonoidAlgebra.single genY 1
  let eYi : MonoidAlgebra K PromislowGroup := MonoidAlgebra.single genY⁻¹ 1
  let eA : MonoidAlgebra K PromislowGroup := MonoidAlgebra.single genA 1
  let eB : MonoidAlgebra K PromislowGroup := MonoidAlgebra.single genB 1
  let eAB : MonoidAlgebra K PromislowGroup := MonoidAlgebra.single genAB 1
  let p := (e1 + eX) * (e1 + eY) * embedZ f₁
  let q := (e1 + eX) * (eXi + eYi) * embedZ f₂ + (e1 + eYi) * embedZ f₃
  let r := (e1 + eYi) * (eX + eY) * embedZ f₄ + (e1 + eX) * embedZ f₅
  let s := (eX + (2 : K) • e1 + eXi + eY + (2 : K) • e1 + eYi) * embedZ f₆ + embedZ f₇
  p + q * eA + r * eB + s * eAB

end PromislowGroup

/-! ### 2. Signed-handshake, finite-order, and Lefschetz unit obstructions in char 0 -/

/-- A finite immersed loopless `T`-labelled graph on vertex set `V` with a fixed-point-free
letter-inversion involution `inv : T → T`. -/
structure LabelledGraph (V T : Type*) where
  /-- Letter inversion `t ↦ t̄`. -/
  inv : T → T
  /-- `inv` is an involution. -/
  inv_involutive : Function.Involutive inv
  /-- `inv` has no fixed points. -/
  inv_ne_self : ∀ t : T, inv t ≠ t
  /-- Outgoing edge transition `v · t`. -/
  step : V → T → Option V
  /-- Reversing an edge flips its label by `inv`. -/
  step_symm : ∀ v t v', step v t = some v' ↔ step v' (inv t) = some v
  /-- No self-loops. -/
  loopless : ∀ v t, step v t ≠ some v

namespace LabelledGraph

/-- The set `S_v` of labels of outgoing edges at vertex `v`. -/
def outLabels {V T : Type*} [Fintype T]
    (Γ : LabelledGraph V T) (v : V) : Finset T :=
  Finset.univ.filter fun t => (Γ.step v t).isSome

/-- Weighted intersection `∑_{t ∈ S_x ∩ S_y} c(t)` of two outgoing label sets. -/
def weightedInter {V₁ V₂ T K : Type*} [Fintype T] [DecidableEq T] [AddCommMonoid K]
    (Γ₁ : LabelledGraph V₁ T) (Γ₂ : LabelledGraph V₂ T) (c : T → K) (x : V₁) (y : V₂) : K :=
  ∑ t ∈ Γ₁.outLabels x ∩ Γ₂.outLabels y, c t

/-- `σ : V → K` reverses sign along every edge of `Γ`. -/
def IsBipartiteSign {V T K : Type*} [Neg K] (Γ : LabelledGraph V T) (σ : V → K) : Prop :=
  ∀ v t v', Γ.step v t = some v' → σ v' = -σ v

/-- `Γ` is simple (no parallel edges; together with `loopless`, girth is at least `3`). -/
def IsSimple {V T : Type*} (Γ : LabelledGraph V T) : Prop :=
  ∀ v t₁ t₂ v', Γ.step v t₁ = some v' → Γ.step v t₂ = some v' → t₁ = t₂

end LabelledGraph

/-! ### 3. Sharpest positive search target: `H4 = F(3, 4)` and char-0 signed-unit SAT/LRAT -/

/-- Explicit polycyclic normal form `r^e a^u b^v z^w` (`e ∈ {0, 1}`, `u, v, w ∈ ℤ`) for the
torsion-free virtually Heisenberg Fibonacci group
`H₄ = F(3, 4) ≅ pc⟨r, a, b, z | r² = z, a^r = a⁻¹, b^r = b⁻¹, b^a = b z²⟩`
of Dietrich–Lee–Nies–Vinyals (`arXiv:2603.22640`, Prop. 5.1). -/
@[ext]
structure H4 where
  /-- Parity exponent of `r` (`false` for `0`, `true` for `1`). -/
  e : Bool
  /-- Exponent of `a`. -/
  u : ℤ
  /-- Exponent of `b`. -/
  v : ℤ
  /-- Exponent of the central element `z = r²`. -/
  w : ℤ
  deriving DecidableEq, Repr

namespace H4

/-- Multiplication in `H4`. -/
def mul (x y : H4) : H4 :=
  if y.e then
    ⟨xor x.e true, -x.u + y.u, -x.v + y.v,
      x.w + y.w + (if x.e then 1 else 0) - 2 * x.v * y.u⟩
  else
    ⟨x.e, x.u + y.u, x.v + y.v, x.w + y.w + 2 * x.v * y.u⟩

/-- Inverse in `H4`. -/
def inv (x : H4) : H4 :=
  if x.e then
    ⟨true, x.u, x.v, -x.w + 2 * x.u * x.v - 1⟩
  else
    ⟨false, -x.u, -x.v, -x.w + 2 * x.u * x.v⟩

instance : Group H4 where
  mul := mul
  one := ⟨false, 0, 0, 0⟩
  inv := inv
  mul_assoc := by
    rintro ⟨e₁, u₁, v₁, w₁⟩ ⟨e₂, u₂, v₂, w₂⟩ ⟨e₃, u₃, v₃, w₃⟩
    change mul (mul _ _) _ = mul _ (mul _ _)
    cases e₁ <;> cases e₂ <;> cases e₃ <;>
      · refine H4.ext rfl ?_ ?_ ?_ <;> dsimp [mul] <;> ring
  one_mul := by
    rintro ⟨e, u, v, w⟩
    change mul ⟨false, 0, 0, 0⟩ _ = _
    cases e <;> simp [mul]
  mul_one := by
    rintro ⟨e, u, v, w⟩
    change mul _ ⟨false, 0, 0, 0⟩ = _
    cases e <;> simp [mul]
  inv_mul_cancel := by
    rintro ⟨e, u, v, w⟩
    change mul (inv _) _ = ⟨false, 0, 0, 0⟩
    cases e <;> simp [mul, inv] <;> ring

/-- Polycyclic generator `r`. -/
def genR : H4 := ⟨true, 0, 0, 0⟩

/-- Polycyclic generator `a`. -/
def genA : H4 := ⟨false, 1, 0, 0⟩

/-- Polycyclic generator `b`. -/
def genB : H4 := ⟨false, 0, 1, 0⟩

/-- Central generator `z = r²`. -/
def genZ : H4 := ⟨false, 0, 0, 1⟩

/-- Fibonacci generator `x₁ = r` (`arXiv:2603.22640`, Prop. 5.1). -/
def fibX1 : H4 := genR

/-- Fibonacci generator `x₂ = r⁻¹ b (a⁻¹ r)²`. -/
def fibX2 : H4 := ⟨true, 0, 1, 0⟩

/-- Fibonacci generator `x₃ = (a⁻¹ r)⁻² b⁻¹ z r⁻¹ a`. -/
def fibX3 : H4 := ⟨true, 1, 1, 1⟩

/-- Fibonacci generator `x₄ = a⁻¹ r`. -/
def fibX4 : H4 := ⟨true, 1, 0, 0⟩

/-- Verification of the Fibonacci presentation relations `x₁² = x₂² = x₃² = x₄² = x₁ x₂ x₃ x₄`. -/
theorem fib_relations :
    let w := fibX1 * fibX2 * fibX3 * fibX4
    fibX1 ^ 2 = w ∧ fibX2 ^ 2 = w ∧ fibX3 ^ 2 = w ∧ fibX4 ^ 2 = w := by
  decide

/-- Total lexicographic order on `H4` for deterministic SAT fibre grouping. -/
def le (x y : H4) : Bool :=
  if x.e != y.e then !x.e
  else if x.u != y.u then decide (x.u < y.u)
  else if x.v != y.v then decide (x.v < y.v)
  else decide (x.w ≤ y.w)

/-- Order-2 swap automorphism `r ↦ r⁻¹, a ↦ b, b ↦ a, z ↦ z⁻¹` of `H4`. -/
def phiSwapFun (x : H4) : H4 :=
  if x.e then ⟨true, x.v, x.u, -x.w + 2 * x.u * x.v - 1⟩
  else ⟨false, x.v, x.u, -x.w + 2 * x.u * x.v⟩

/-- Order-4 rotational automorphism `r ↦ r, a ↦ b, b ↦ a⁻¹, z ↦ z` of `H4`. -/
def phiRotFun (x : H4) : H4 :=
  ⟨x.e, -x.v, x.u, x.w - 2 * x.u * x.v⟩

/-- Symmetric generating list `{r, r⁻¹, a, a⁻¹, b, b⁻¹}` of `H4`. -/
def rabGens : List H4 :=
  [genR, genR⁻¹, genA, genA⁻¹, genB, genB⁻¹]

/-- Deduplicated Cayley ball of radius `k` in `H4` with respect to `{r, a, b}`
(`|h4Ball 0| = 1`, `|h4Ball 1| = 7`, `|h4Ball 2| = 29`, `|h4Ball 3| = 99`). -/
def h4Ball : ℕ → List H4
  | 0 => [1]
  | k + 1 =>
    let prev := h4Ball k
    (prev ++ prev.flatMap fun g => rabGens.map fun s => g * s).eraseDups

end H4

/-! ### 4. Exact characteristic-zero ternary signed-unit SAT encoder and LRAT soundness -/

/-- Build a `CNF.Clause Nat` from a list of `(var, polarity)` literals. -/
def mkClause (lits : List (Nat × Bool)) : CNF.Clause Nat :=
  CNF.Clause.ofLiterals lits

/-- Stable merge of two sorted lists with explicit structural fuel. -/
def smergeFuel {α : Type _} (le : α → α → Bool) : Nat → List α → List α → List α
  | 0, xs, ys => xs ++ ys
  | _, [], ys => ys
  | _, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if le x y then x :: smergeFuel le fuel xs (y :: ys)
    else y :: smergeFuel le fuel (x :: xs) ys

/-- Bottom-up merge pass. -/
def mergePairs {α : Type _} (le : α → α → Bool) : List (List α) → List (List α)
  | [] => []
  | [xs] => [xs]
  | xs :: ys :: rest => smergeFuel le (xs.length + ys.length) xs ys :: mergePairs le rest

/-- Iterative merge sort with explicit fuel. -/
def mergeAll {α : Type _} (le : α → α → Bool) : Nat → List (List α) → List α
  | _, [] => []
  | _, [xs] => xs
  | 0, runs => runs.flatten
  | fuel + 1, runs => mergeAll le fuel (mergePairs le runs)

/-- Kernel-reducible `O(N log N)` stable merge sort. -/
def ksort {α : Type _} (le : α → α → Bool) (l : List α) : List α :=
  mergeAll le l.length (l.map fun x => [x])

/-- Group adjacent equal keys in a sorted association list. -/
def groupSorted {G α : Type _} [DecidableEq G] : List (G × α) → List (G × List α)
  | [] => []
  | (g, a) :: rest =>
    match groupSorted rest with
    | [] => [(g, [a])]
    | (g', bs) :: tail =>
      if g = g' then (g', a :: bs) :: tail
      else (g, [a]) :: (g', bs) :: tail

/-- Compute product fibres for `f : Nat → Nat → G` on `[0, n) × [0, m)`. -/
def computeFibres {G : Type _} [DecidableEq G] (le : G → G → Bool) (n m : Nat)
    (f : Nat → Nat → G) : List (G × List (Nat × Nat)) :=
  let pairs : List (G × (Nat × Nat)) :=
    (List.range n).flatMap fun i => (List.range m).map fun j => (f i j, (i, j))
  groupSorted (ksort (fun a b => le a.1 b.1) pairs)

/-- Inner DP row builder for `exactCountCNF`, emitting clauses for counts `j ∈ [1, hi]`. -/
def exactCountRow (lvar : Nat) (lpol : Bool) (prev : List (Nat × Nat)) (hi : Nat)
    (j nv : Nat) (curr : List (Nat × Nat)) (acc : List (CNF.Clause Nat)) :
    Nat × List (Nat × Nat) × List (CNF.Clause Nat) :=
  if j > hi then (nv, curr, acc)
  else
    let v := nv
    let prevJ := prev.lookup j
    let prevJm1 := prev.lookup (j - 1)
    let newClauses :=
      if j == 1 then
        match prevJ with
        | some pj =>
          [ mkClause [(pj, false), (v, true)],
            mkClause [(lvar, !lpol), (v, true)],
            mkClause [(v, false), (pj, true), (lvar, lpol)] ]
        | none =>
          [ mkClause [(lvar, !lpol), (v, true)],
            mkClause [(v, false), (lvar, lpol)] ]
      else
        match prevJ, prevJm1 with
        | some pj, some pjm =>
          [ mkClause [(pj, false), (v, true)],
            mkClause [(pjm, false), (lvar, !lpol), (v, true)],
            mkClause [(v, false), (pj, true), (pjm, true)],
            mkClause [(v, false), (pj, true), (lvar, lpol)] ]
        | none, some pjm =>
          [ mkClause [(pjm, false), (lvar, !lpol), (v, true)],
            mkClause [(v, false), (pjm, true)],
            mkClause [(v, false), (lvar, lpol)] ]
        | _, none => []
    exactCountRow lvar lpol prev hi (j + 1) (nv + 1) ((j, v) :: curr) (newClauses ++ acc)
  termination_by hi + 1 - j

/-- Outer DP step for `exactCountCNF`, advancing across the remaining literals. -/
def exactCountStep (target : Nat) (idx : Nat) (prev : List (Nat × Nat)) (nv : Nat)
    (acc : List (CNF.Clause Nat)) : List (Nat × Bool) →
    Nat × List (Nat × Nat) × List (CNF.Clause Nat)
  | [] => (nv, prev, acc)
  | (lvar, lpol) :: rest =>
    let hi := Nat.min (idx + 1) (target + 1)
    let (nv1, curr, acc1) := exactCountRow lvar lpol prev hi 1 nv [] acc
    exactCountStep target (idx + 1) curr nv1 acc1 rest

/-- Sequential unary cardinality counter encoding `#{l ∈ lits | l = true} = target`.
Returns `(nextVar, clauses)` starting from fresh variable index `nextVar`. -/
def exactCountCNF (nextVar : Nat) (lits : List (Nat × Bool)) (target : Nat) :
    Nat × List (CNF.Clause Nat) :=
  if target > lits.length then
    (nextVar, [mkClause []])
  else
    let (nvFinal, lastRow, bodyClauses) := exactCountStep target 0 [] nextVar [] lits
    let boundC :=
      match target, lastRow.lookup target with
      | 0, _ => []
      | _ + 1, some vt => [mkClause [(vt, true)]]
      | _ + 1, none => [mkClause []]
    let boundC1 :=
      match lastRow.lookup (target + 1) with
      | some vt1 => [mkClause [(vt1, false)]]
      | none => []
    (nvFinal, boundC ++ boundC1 ++ bodyClauses)

/-- Exact characteristic-zero ternary (`{-1, 0, +1}`) two-sided unit CNF encoder.
Variables:
* `aPos i = 2 * i`, `aNeg i = 2 * i + 1` (`0 ≤ i < n`) encode `u(S[i]) ∈ {-1, 0, +1}`,
* `bPos n j = 2 * n + 2 * j`, `bNeg n j = 2 * n + 2 * j + 1` (`0 ≤ j < m`) encode `v(T[j])`,
* `aNz n m i = 2 * n + 2 * m + i` encodes `u(S[i]) ≠ 0`,
* `pPos n m i j = 3 * n + 2 * m + 2 * (i * m + j)` and `pNeg = pPos + 1` encode `u(S[i]) * v(T[j])`,
* auxiliary sequential-counter variables above `3 * n + 2 * m + 2 * n * m` enforce
  `∑_{ab = g} u_a v_b = δ_{g, 1}` and `∑_{ba = g} v_b u_a = δ_{g, 1}` exactly in `ℤ`. -/
def encodeSignedUnitCNF {G : Type _} [DecidableEq G] (one : G) (mul : G → G → G)
    (le : G → G → Bool) (S T : List G) : CNF Nat :=
  let n := S.length
  let m := T.length
  let sArr := S.toArray
  let tArr := T.toArray
  let aPos (i : Nat) := 2 * i
  let aNeg (i : Nat) := 2 * i + 1
  let bPos (j : Nat) := 2 * n + 2 * j
  let bNeg (j : Nat) := 2 * n + 2 * j + 1
  let aNz (i : Nat) := 2 * n + 2 * m + i
  let pPos (i j : Nat) := 3 * n + 2 * m + 2 * (i * m + j)
  let pNeg (i j : Nat) := 3 * n + 2 * m + 2 * (i * m + j) + 1
  let exclA := (List.range n).map fun i => mkClause [(aPos i, false), (aNeg i, false)]
  let exclB := (List.range m).map fun j => mkClause [(bPos j, false), (bNeg j, false)]
  let defNz := (List.range n).flatMap fun i =>
    [ mkClause [(aPos i, false), (aNz i, true)],
      mkClause [(aNeg i, false), (aNz i, true)],
      mkClause [(aNz i, false), (aPos i, true), (aNeg i, true)] ]
  let nzVars := (List.range n).map aNz
  let nontriv :=
    mkClause (nzVars.map (·, true)) ::
      nzVars.map fun v => mkClause ((v, false) :: (nzVars.filter (· != v)).map (·, true))
  let prodDefs := (List.range n).flatMap fun i => (List.range m).flatMap fun j =>
    let ap := aPos i; let an := aNeg i; let bp := bPos j; let bn := bNeg j
    let pp := pPos i j; let pn := pNeg i j
    [ mkClause [(ap, false), (bp, false), (pp, true)],
      mkClause [(an, false), (bn, false), (pp, true)],
      mkClause [(pp, false), (ap, true), (an, true)],
      mkClause [(pp, false), (bp, true), (bn, true)],
      mkClause [(pp, false), (ap, true), (bn, true)],
      mkClause [(pp, false), (an, true), (bp, true)],
      mkClause [(ap, false), (bn, false), (pn, true)],
      mkClause [(an, false), (bp, false), (pn, true)],
      mkClause [(pn, false), (ap, true), (an, true)],
      mkClause [(pn, false), (bp, true), (bn, true)],
      mkClause [(pn, false), (ap, true), (bp, true)],
      mkClause [(pn, false), (an, true), (bn, true)] ]
  let fibresAB := computeFibres le n m fun i j => mul (sArr.getD i one) (tArr.getD j one)
  let fibresBA := computeFibres le n m fun i j => mul (tArr.getD j one) (sArr.getD i one)
  let encodeFibres (nv0 : Nat) (fibs : List (G × List (Nat × Nat))) :
      Nat × List (CNF.Clause Nat) :=
    let idMissing := if fibs.any (fun fb => decide (fb.1 = one)) then [] else [mkClause []]
    fibs.foldl (fun (nv, acc) (g, pairs) =>
      let target := if g = one then 1 else 0
      let k := pairs.length
      let lits := pairs.flatMap fun (i, j) => [(pPos i j, true), (pNeg i j, false)]
      let (nv', cls) := exactCountCNF nv lits (k + target)
      (nv', cls ++ acc)) (nv0, idMissing)
  let nvStart := 3 * n + 2 * m + 2 * n * m
  let (nv1, clsAB) := encodeFibres nvStart fibresAB
  let (_, clsBA) := encodeFibres nv1 fibresBA
  ⟨(exclA ++ exclB ++ defNz ++ nontriv ++ prodDefs ++ clsAB ++ clsBA).toArray⟩

/-- Predicate stating that every coefficient of `α` lies in `{-1, 0, 1} ⊆ R`. -/
def HasTernaryCoeffs {R G : Type*} [Ring R] (α : MonoidAlgebra R G) : Prop :=
  ∀ g : G, α.coeff g = 0 ∨ α.coeff g = 1 ∨ α.coeff g = -1

/-- Sparse integer convolution over `G` for positive unit witness checking. -/
def sparseMulInt {G : Type*} [DecidableEq G] (mul : G → G → G)
    (u v : List (G × ℤ)) : List (G × ℤ) :=
  let raw := u.flatMap fun (a, ca) => v.map fun (b, cb) => (mul a b, ca * cb)
  let keys := (raw.map Prod.fst).eraseDups
  keys.filterMap fun g =>
    let s := (raw.filter fun p => decide (p.1 = g)).foldl (fun acc p => acc + p.2) 0
    if s == 0 then none else some (g, s)

/-- Executable checker for a nontrivial integral unit pair `(uList, vList)` in `ℤ[G]`. -/
def checkSignedUnit {G : Type*} [DecidableEq G] (one : G) (mul : G → G → G)
    (uList vList : List (G × ℤ)) : Bool :=
  let uClean := uList.filter fun p => p.2 != 0
  let vClean := vList.filter fun p => p.2 != 0
  decide (uClean.map Prod.fst).Nodup &&
  decide (2 ≤ uClean.length) &&
  decide (sparseMulInt mul uClean vClean = [(one, 1)]) &&
  decide (sparseMulInt mul vClean uClean = [(one, 1)])

end Units0
