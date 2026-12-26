module

public import Order.Flagship2.Charter

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Torsion-free reflections in `GL₂(ℤ)` and the trace identity

This file normalizes the two reflection lifts `a_s, a_t` in a torsion-free extension
`1 → L → G → D_∞ → 1` with `L ≃* ℤ²` and proves the hyperbolic trace identity.

## Main definitions

* `Flagship2.Lattice`: the rank-2 lattice `ℤ × ℤ`.
* `Flagship2.LinearForm`: an additive functional `ℤ × ℤ →+ ℤ`.
* `Flagship2.ReflectionAxis`: a primitive rank-1 reflection datum `(y, φ, σ)` on `ℤ²`
  satisfying `φ y = 1`, `φ ∘ σ = φ`, and `σ v + v = (2 * φ v) • y`.
* `Flagship2.Transverse`: two reflection axes satisfying `a.φ b.y ≠ 0` and `b.φ a.y ≠ 0`.
* `Flagship2.ReflectionLift`: a normalized reflection lift `a ∈ G` with `a^2 = y` and
  conjugation action `σ`.

## Main results

* `Flagship2.normalize_reflection`: in a torsion-free `D_∞`-extension, every reflection lift
  with `det(σ) = -1` can be shifted by `L` to a `ReflectionLift` with the same conjugation matrix.
* `Flagship2.trace_reflection_product`: `tr(σ₁ σ₂) + 2 = 4 * φ₁(y₂) * φ₂(y₁)`.
* `Flagship2.transverse_of_hyperbolic`: `|tr(σ₁ σ₂)| > 2` implies `Transverse a₁ a₂`.
* `Flagship2.flipVec_det_ne_zero`: `|tr(σ₁ σ₂)| > 2` implies the `-1`-eigenvectors
  `a₁.flipVec` and `a₂.flipVec` are linearly independent.
-/

@[expose] public section

namespace Flagship2

universe u

/-- The rank-2 integer lattice `ℤ²`, realized as `ℤ × ℤ`. -/
abbrev Lattice := ℤ × ℤ

/-- An integer linear functional on `Lattice`. -/
abbrev LinearForm := Lattice →+ ℤ

/-! ### Reflection axes on `ℤ²` -/

/-- A normalized integer reflection datum on `ℤ²`: a primitive `+1`-eigenvector `y`, an invariant
functional `φ` with `φ y = 1`, and the reflection `σ(v) = 2 φ(v) y - v`. -/
structure ReflectionAxis where
  /-- Primitive `+1`-eigenvector of `σ` (equal to the square of the normalized glide lift). -/
  y : Lattice
  /-- Primitive `σ`-invariant linear functional dual to `y`. -/
  φ : LinearForm
  /-- The reflection automorphism of `ℤ²`. -/
  σ : Lattice ≃+ Lattice
  /-- Normalization `φ(y) = 1`. -/
  eval_y : φ y = 1
  /-- Invariance `φ(σ v) = φ(v)`. -/
  φ_σ : ∀ v, φ (σ v) = φ v
  /-- Reflection identity `σ(v) + v = (2 * φ v) • y`. -/
  σ_add_self : ∀ v, σ v + v = (2 * φ v) • y

namespace ReflectionAxis

variable (a : ReflectionAxis)

/-- The reflection `σ` is an involution. -/
theorem σ_involutive (v : Lattice) : a.σ (a.σ v) = v := by
  have h := a.σ_add_self (a.σ v)
  rw [a.φ_σ, ← a.σ_add_self v, add_comm (a.σ v)] at h
  exact add_right_cancel h

/-- The axis vector `y` is fixed by `σ`. -/
theorem σ_y : a.σ a.y = a.y := by
  have hr := a.σ_add_self a.y
  rw [a.eval_y, mul_one, two_smul] at hr
  exact add_right_cancel hr

/-- Coordinate expansion of the linear functional `φ`. -/
theorem eval_eq (v : Lattice) : a.φ v = a.φ (1, 0) * v.1 + a.φ (0, 1) * v.2 := by
  have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul]
  ring

/-- Canonical `-1`-eigenvector `u = (-φ(0, 1), φ(1, 0))` of `σ`. -/
def flipVec : Lattice :=
  (-a.φ (0, 1), a.φ (1, 0))

/-- The functional `φ` vanishes on `flipVec`. -/
theorem φ_flipVec : a.φ a.flipVec = 0 := by
  rw [a.eval_eq]
  dsimp [flipVec]
  ring

/-- The reflection `σ` negates `flipVec`. -/
theorem σ_flipVec : a.σ a.flipVec = -a.flipVec := by
  have hr := a.σ_add_self a.flipVec
  rw [a.φ_flipVec, mul_zero, zero_smul] at hr
  exact eq_neg_of_add_eq_zero_left hr

end ReflectionAxis

/-- Two reflection axes are *transverse* if each functional is nonzero on the other axis vector. -/
structure Transverse (a b : ReflectionAxis) : Prop where
  /-- `a.φ` does not vanish on `b.y`. -/
  left : a.φ b.y ≠ 0
  /-- `b.φ` does not vanish on `a.y`. -/
  right : b.φ a.y ≠ 0

/-! ### Converting between `Fin 2 → ℤ`, `Lattice`, and `2 × 2` matrices -/

/-- Additive equivalence between `Fin 2 → ℤ` and `Lattice = ℤ × ℤ`. -/
def fin2ToLattice : (Fin 2 → ℤ) ≃+ Lattice where
  toFun v := (v 0, v 1)
  invFun p i := if i = 0 then p.1 else p.2
  left_inv v := by
    funext i
    fin_cases i <;> rfl
  right_inv _ := by
    ext <;> rfl
  map_add' _ _ := by
    ext <;> rfl

/-- Left action of a `2 × 2` integer matrix on `Lattice = ℤ × ℤ`. -/
def matMap (M : Matrix (Fin 2) (Fin 2) ℤ) : Lattice →+ Lattice where
  toFun v := (M 0 0 * v.1 + M 0 1 * v.2, M 1 0 * v.1 + M 1 1 * v.2)
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp <;> ring

/-- The identity matrix acts trivially on `Lattice`. -/
@[simp]
theorem matMap_one (v : Lattice) : matMap 1 v = v := by
  ext <;> simp [matMap]

/-- Matrix multiplication composes `matMap`. -/
theorem matMap_mul (M N : Matrix (Fin 2) (Fin 2) ℤ) (v : Lattice) :
    matMap (M * N) v = matMap M (matMap N v) := by
  ext <;> simp [matMap, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Two `2 × 2` integer matrices are equal if they agree on all vectors in `Lattice`. -/
theorem matMap_ext {M N : Matrix (Fin 2) (Fin 2) ℤ}
    (h : ∀ v : Lattice, matMap M v = matMap N v) : M = N := by
  have h0 := h (1, 0)
  have h1 := h (0, 1)
  simp only [matMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mul_one, mul_zero, add_zero, zero_add,
    Prod.mk.injEq] at h0 h1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h0, h1]

/-! ### Lattice embedding and conjugation matrices -/

section LatticeEmbedding

variable {G : Type u} [Group G] (L : Subgroup G)
  (e : L ≃* Multiplicative (Fin 2 → ℤ))

/-- Multiplicative equivalence `L ≃* Multiplicative Lattice` induced by `e`. -/
noncomputable def latticeEquiv : L ≃* Multiplicative Lattice where
  toFun x := Multiplicative.ofAdd (fin2ToLattice (Multiplicative.toAdd (e x)))
  invFun m := e.symm (Multiplicative.ofAdd (fin2ToLattice.symm (Multiplicative.toAdd m)))
  left_inv _ := by simp
  right_inv _ := by simp
  map_mul' _ _ := by rw [map_mul, toAdd_mul, map_add, ofAdd_add]

/-- Group homomorphism embedding `Multiplicative Lattice` into `G` as `L`. -/
noncomputable def latticeHom : Multiplicative Lattice →* G :=
  L.subtype.comp (latticeEquiv L e).symm.toMonoidHom

/-- The lattice embedding `latticeHom` is injective. -/
theorem latticeHom_injective : Function.Injective (latticeHom L e) :=
  L.subtype_injective.comp (latticeEquiv L e).symm.injective

/-- Every image of `latticeHom` lies in `L`. -/
theorem latticeHom_mem (v : Lattice) : latticeHom L e (Multiplicative.ofAdd v) ∈ L :=
  ((latticeEquiv L e).symm (Multiplicative.ofAdd v)).2

/-- `latticeHom` converts lattice addition into group multiplication. -/
theorem latticeHom_add (v w : Lattice) :
    latticeHom L e (Multiplicative.ofAdd (v + w)) =
      latticeHom L e (Multiplicative.ofAdd v) * latticeHom L e (Multiplicative.ofAdd w) := by
  rw [ofAdd_add, map_mul]

/-- `latticeHom` maps `0` to `1`. -/
theorem latticeHom_zero : latticeHom L e (Multiplicative.ofAdd (0 : Lattice)) = 1 := by
  rw [ofAdd_zero, map_one]

/-- Conjugation by `g` on `latticeHom L e` agrees with `matMap (conjMatrix L e g)`. -/
theorem conj_latticeHom [L.Normal] (g : G) (v : Lattice) :
    g * latticeHom L e (Multiplicative.ofAdd v) * g⁻¹ =
      latticeHom L e (Multiplicative.ofAdd (matMap (QuantitativeCollision.conjMatrix L e g) v)) :=
  by
  let e0 : Fin 2 → ℤ := Pi.single 0 1
  let e1 : Fin 2 → ℤ := Pi.single 1 1
  have hv : fin2ToLattice.symm v = v.1 • e0 + v.2 • e1 := by
    funext i
    fin_cases i <;> simp [fin2ToLattice, e0, e1]
  let x0 : L := e.symm (Multiplicative.ofAdd e0)
  let x1 : L := e.symm (Multiplicative.ofAdd e1)
  have hx : (latticeEquiv L e).symm (Multiplicative.ofAdd v) = x0 ^ v.1 * x1 ^ v.2 := by
    change e.symm (Multiplicative.ofAdd (fin2ToLattice.symm v)) = _
    rw [hv, ofAdd_add, ofAdd_zsmul, ofAdd_zsmul, map_mul, map_zpow, map_zpow]
  have hval : latticeHom L e (Multiplicative.ofAdd v) = (x0 : G) ^ v.1 * (x1 : G) ^ v.2 := by
    change ((latticeEquiv L e).symm (Multiplicative.ofAdd v) : G) = _
    rw [hx, Subgroup.coe_mul, Subgroup.coe_zpow, Subgroup.coe_zpow]
  let y0 : L := ⟨g * x0.1 * g⁻¹, Subgroup.Normal.conj_mem ‹_› x0.1 x0.2 g⟩
  let y1 : L := ⟨g * x1.1 * g⁻¹, Subgroup.Normal.conj_mem ‹_› x1.1 x1.2 g⟩
  have hconj : g * latticeHom L e (Multiplicative.ofAdd v) * g⁻¹ =
      (y0 : G) ^ v.1 * (y1 : G) ^ v.2 := by
    rw [hval]
    have h1 : g * ((x0 : G) ^ v.1 * (x1 : G) ^ v.2) * g⁻¹ =
        (g * (x0 : G) ^ v.1 * g⁻¹) * (g * (x1 : G) ^ v.2 * g⁻¹) := by group
    rw [h1, conj_zpow, conj_zpow]
  have hL_eq : (⟨g * latticeHom L e (Multiplicative.ofAdd v) * g⁻¹,
      Subgroup.Normal.conj_mem ‹_› _ (latticeHom_mem L e v) g⟩ : L) =
      y0 ^ v.1 * y1 ^ v.2 := by
    apply Subtype.ext
    simpa [Subgroup.coe_mul, Subgroup.coe_zpow] using hconj
  have he_eq := congrArg (fun z : L ↦ Multiplicative.toAdd (e z)) hL_eq
  rw [map_mul, map_zpow, map_zpow, toAdd_mul, toAdd_zpow, toAdd_zpow] at he_eq
  have hfin : Multiplicative.toAdd (e ⟨g * latticeHom L e (Multiplicative.ofAdd v) * g⁻¹,
      Subgroup.Normal.conj_mem ‹_› _ (latticeHom_mem L e v) g⟩) =
      fin2ToLattice.symm (matMap (QuantitativeCollision.conjMatrix L e g) v) := by
    rw [he_eq]
    funext i
    fin_cases i <;>
      simp [fin2ToLattice, matMap, QuantitativeCollision.conjMatrix, y0, y1, x0, x1, e0, e1,
        mul_comm]
  have hback : (⟨g * latticeHom L e (Multiplicative.ofAdd v) * g⁻¹,
      Subgroup.Normal.conj_mem ‹_› _ (latticeHom_mem L e v) g⟩ : L) =
      (latticeEquiv L e).symm
        (Multiplicative.ofAdd (matMap (QuantitativeCollision.conjMatrix L e g) v)) := by
    apply e.injective
    have hrhs : e ((latticeEquiv L e).symm
        (Multiplicative.ofAdd (matMap (QuantitativeCollision.conjMatrix L e g) v))) =
        Multiplicative.ofAdd
          (fin2ToLattice.symm (matMap (QuantitativeCollision.conjMatrix L e g) v)) := by
      simp [latticeEquiv]
    rw [hrhs, ← hfin, ofAdd_toAdd]
  exact congrArg Subtype.val hback

/-- Commutation law moving a lattice translation past `g`. -/
theorem mul_latticeHom [L.Normal] (g : G) (v : Lattice) :
    g * latticeHom L e (Multiplicative.ofAdd v) =
      latticeHom L e (Multiplicative.ofAdd (matMap (QuantitativeCollision.conjMatrix L e g) v)) *
        g := by
  have h := conj_latticeHom L e g v
  calc
    g * latticeHom L e (Multiplicative.ofAdd v)
        = (g * latticeHom L e (Multiplicative.ofAdd v) * g⁻¹) * g := by group
    _ = latticeHom L e
          (Multiplicative.ofAdd (matMap (QuantitativeCollision.conjMatrix L e g) v)) * g := by
        rw [h]

/-- `conjMatrix` is a group homomorphism `G →* GL₂(ℤ)`. -/
theorem conjMatrix_mul [L.Normal] (g h : G) :
    QuantitativeCollision.conjMatrix L e (g * h) =
      QuantitativeCollision.conjMatrix L e g * QuantitativeCollision.conjMatrix L e h := by
  apply matMap_ext
  intro v
  apply Multiplicative.ofAdd.injective
  apply latticeHom_injective L e
  rw [matMap_mul, ← conj_latticeHom L e, ← conj_latticeHom L e, ← conj_latticeHom L e]
  group

/-- Elements of the abelian normal subgroup `L` act trivially by conjugation. -/
theorem conjMatrix_of_mem [L.Normal] {g : G} (hg : g ∈ L) :
    QuantitativeCollision.conjMatrix L e g = 1 := by
  apply matMap_ext
  intro v
  rw [matMap_one]
  apply Multiplicative.ofAdd.injective
  apply latticeHom_injective L e
  rw [← conj_latticeHom L e]
  have hcomm : g * latticeHom L e (Multiplicative.ofAdd v) =
      latticeHom L e (Multiplicative.ofAdd v) * g := by
    let gL : L := ⟨g, hg⟩
    let vL : L := (latticeEquiv L e).symm (Multiplicative.ofAdd v)
    have hL : gL * vL = vL * gL := by
      apply e.injective
      rw [map_mul, map_mul, mul_comm]
    exact congrArg Subtype.val hL
  rw [hcomm, mul_inv_cancel_right]

/-- The identity element acts by the identity matrix. -/
theorem conjMatrix_one [L.Normal] : QuantitativeCollision.conjMatrix L e 1 = 1 :=
  conjMatrix_of_mem L e L.one_mem

end LatticeEmbedding

/-! ### Elementary factorization of integer reflections -/

/-- Any `M ∈ GL₂(ℤ)` with `M² = 1` and `det M = -1` has trace `0` and `a² + bc = 1`. -/
private theorem refl_matrix_entries {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hsq : M * M = 1) (hdet : M.det = -1) :
    M 1 1 = -M 0 0 ∧ M 0 0 * M 0 0 + M 0 1 * M 1 0 = 1 := by
  set a := M 0 0
  set b := M 0 1
  set c := M 1 0
  set d := M 1 1
  have hd : a * d - b * c = -1 := by simpa [a, b, c, d, Matrix.det_fin_two] using hdet
  have h00 : a * a + b * c = 1 := by
    have := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℤ ↦ N 0 0) hsq
    simpa [a, b, c, d, Matrix.mul_apply, Fin.sum_univ_two] using this
  have h01 : a * b + b * d = 0 := by
    have := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℤ ↦ N 0 1) hsq
    simpa [a, b, c, d, Matrix.mul_apply, Fin.sum_univ_two] using this
  have h10 : c * a + d * c = 0 := by
    have := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℤ ↦ N 1 0) hsq
    simpa [a, b, c, d, Matrix.mul_apply, Fin.sum_univ_two] using this
  have h11 : c * b + d * d = 1 := by
    have := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℤ ↦ N 1 1) hsq
    simpa [a, b, c, d, Matrix.mul_apply, Fin.sum_univ_two] using this
  have hsum : a + d = 0 := by
    by_contra hne
    have ha : a = 0 := (mul_eq_zero.mp (by nlinarith : a * (a + d) = 0)).resolve_right hne
    have hb : b = 0 := (mul_eq_zero.mp (by linarith : b * (a + d) = 0)).resolve_right hne
    have hc : c = 0 := (mul_eq_zero.mp (by linarith : c * (a + d) = 0)).resolve_right hne
    have hdd : d = 0 := (mul_eq_zero.mp (by nlinarith : d * (a + d) = 0)).resolve_right hne
    rw [ha, hb, hc, hdd] at hd
    omega
  exact ⟨by omega, h00⟩

/-- Primitive Bézout factorization of a nonzero integer pair `(p, r)`. -/
private theorem bezout_primitive {p r : ℤ} (hpr : p ≠ 0 ∨ r ≠ 0) :
    ∃ d v₀ v₁ u₀ u₁ : ℤ, d ≠ 0 ∧ p = v₀ * d ∧ r = v₁ * d ∧ u₀ * v₀ + u₁ * v₁ = 1 := by
  let g : ℕ := Int.gcd p r
  have hg_pos : 0 < g := by
    refine Nat.pos_of_ne_zero fun h ↦ ?_
    rcases hpr with hp | hr
    · have hd0 : (0 : ℤ) ∣ p := by
        have := Int.gcd_dvd_left (a := p) (b := r)
        rwa [show (Int.gcd p r : ℤ) = 0 by exact_mod_cast h] at this
      exact hp (zero_dvd_iff.mp hd0)
    · have hd0 : (0 : ℤ) ∣ r := by
        have := Int.gcd_dvd_right (a := p) (b := r)
        rwa [show (Int.gcd p r : ℤ) = 0 by exact_mod_cast h] at this
      exact hr (zero_dvd_iff.mp hd0)
  have hd_ne : (g : ℤ) ≠ 0 := by exact_mod_cast hg_pos.ne'
  obtain ⟨v₀, hpv⟩ := Int.gcd_dvd_left p r
  obtain ⟨v₁, hrv⟩ := Int.gcd_dvd_right p r
  have hbez : (g : ℤ) = p * Int.gcdA p r + r * Int.gcdB p r := Int.gcd_eq_gcd_ab p r
  have hlin : (g : ℤ) * (Int.gcdA p r * v₀ + Int.gcdB p r * v₁) = (g : ℤ) * 1 := by
    calc
      (g : ℤ) * (Int.gcdA p r * v₀ + Int.gcdB p r * v₁)
          = (g : ℤ) * v₀ * Int.gcdA p r + (g : ℤ) * v₁ * Int.gcdB p r := by ring
      _ = p * Int.gcdA p r + r * Int.gcdB p r := by rw [← hpv, ← hrv]
      _ = (g : ℤ) := hbez.symm
      _ = (g : ℤ) * 1 := by ring
  refine ⟨g, v₀, v₁, Int.gcdA p r, Int.gcdB p r, hd_ne, by linarith, by linarith,
    mul_left_cancel₀ hd_ne hlin⟩

/-- Factor a `2 × 2` rank-1 integer matrix `[[p, q], [r, s]]` as an outer product `v ⊗ μ`. -/
private theorem rank_one_outer {p q r s : ℤ} (hdet : p * s = q * r) (hpr : p ≠ 0 ∨ r ≠ 0) :
    ∃ v₀ v₁ d m u₀ u₁ : ℤ, d ≠ 0 ∧
      p = v₀ * d ∧ q = v₀ * m ∧ r = v₁ * d ∧ s = v₁ * m ∧ u₀ * v₀ + u₁ * v₁ = 1 := by
  obtain ⟨d, v₀, v₁, u₀, u₁, hd, hp, hr, hbez⟩ := bezout_primitive hpr
  have hv : v₀ * s = q * v₁ := by
    apply mul_left_cancel₀ hd
    calc
      d * (v₀ * s) = (v₀ * d) * s := by ring
      _ = p * s := by rw [hp]
      _ = q * r := hdet
      _ = q * (v₁ * d) := by rw [hr]
      _ = d * (q * v₁) := by ring
  let m : ℤ := u₀ * q + u₁ * s
  have hq : q = v₀ * m := by
    calc
      q = (u₀ * v₀ + u₁ * v₁) * q := by rw [hbez, one_mul]
      _ = u₀ * v₀ * q + u₁ * (q * v₁) := by ring
      _ = u₀ * v₀ * q + u₁ * (v₀ * s) := by rw [← hv]
      _ = v₀ * m := by dsimp [m]; ring
  have hs : s = v₁ * m := by
    calc
      s = (u₀ * v₀ + u₁ * v₁) * s := by rw [hbez, one_mul]
      _ = u₀ * (v₀ * s) + u₁ * v₁ * s := by ring
      _ = u₀ * (q * v₁) + u₁ * v₁ * s := by rw [hv]
      _ = v₁ * m := by dsimp [m]; ring
  exact ⟨v₀, v₁, d, m, u₀, u₁, hd, hp, hq, hr, hs, hbez⟩

/-- Every rank-1 integer idempotent `[[p, q], [r, s]]` (`ps = qr`, `p + s = 1`) factors as
`v ⊗ μ` with `μ · v = 1`. -/
private theorem rank_one_idempotent {p q r s : ℤ} (hdet : p * s = q * r) (htr : p + s = 1) :
    ∃ v₀ v₁ μ₀ μ₁ : ℤ,
      p = v₀ * μ₀ ∧ q = v₀ * μ₁ ∧ r = v₁ * μ₀ ∧ s = v₁ * μ₁ ∧ v₀ * μ₀ + v₁ * μ₁ = 1 := by
  by_cases hpr : p = 0 ∧ r = 0
  · obtain ⟨rfl, rfl⟩ := hpr
    have hs : s = 1 := by omega
    subst hs
    exact ⟨q, 1, 0, 1, by ring, by ring, by ring, by ring, by ring⟩
  · have hpr' : p ≠ 0 ∨ r ≠ 0 := by tauto
    obtain ⟨v₀, v₁, d, m, _, _, _, hp, hq, hr, hs, _⟩ := rank_one_outer hdet hpr'
    exact ⟨v₀, v₁, d, m, hp, hq, hr, hs, by linarith⟩

/-- If `I + M` is not divisible by `2` for a reflection `M ∈ GL₂(ℤ)`, then `(I + M) ℤ²` covers
all of `ker(M - I)` (which forces 2-torsion in any lift). -/
private theorem non_split_surjective {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hsq : M * M = 1) (hdet : M.det = -1)
    (hns : ¬ (2 ∣ (M 0 0 + 1) ∧ 2 ∣ M 0 1 ∧ 2 ∣ M 1 0 ∧ 2 ∣ (1 - M 0 0)))
    (y : Lattice) (hy : matMap M y = y) :
    ∃ w : Lattice, matMap M w + w = -y := by
  obtain ⟨h11, habc⟩ := refl_matrix_entries hsq hdet
  set p := M 0 0 + 1
  set q := M 0 1
  set r := M 1 0
  set s := 1 - M 0 0
  have hps : p * s = q * r := by dsimp [p, q, r, s]; nlinarith
  have htr : p + s = 2 := by dsimp [p, s]; omega
  have hy0 : p * y.1 + q * y.2 = 2 * y.1 := by
    have := congrArg Prod.fst hy
    simp only [matMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this
    dsimp [p, q]; linarith
  have hy1 : r * y.1 + s * y.2 = 2 * y.2 := by
    have := congrArg Prod.snd hy
    simp only [matMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h11] at this
    dsimp [r, s]; linarith
  have hmat_add : ∀ w : Lattice, matMap M w + w = (p * w.1 + q * w.2, r * w.1 + s * w.2) := by
    intro w
    ext <;> simp [matMap, h11, p, q, r, s] <;> ring
  by_cases hpr : p = 0 ∧ r = 0
  · obtain ⟨hp0, hr0⟩ := hpr
    have hs2 : s = 2 := by omega
    have hq_odd : ¬ (2 ∣ q) := by
      intro hq2
      apply hns
      exact ⟨by rw [hp0]; exact dvd_zero 2, hq2, by rw [hr0]; exact dvd_zero 2, by rw [hs2]⟩
    have hqy : q * y.2 = 2 * y.1 := by rw [hp0, zero_mul, zero_add] at hy0; exact hy0
    have hy2_even : 2 ∣ y.2 := by
      have hq1 : q % 2 = 1 := by
        rcases Int.emod_two_eq_zero_or_one q with h0 | h1
        · exact (hq_odd (Int.dvd_of_emod_eq_zero h0)).elim
        · exact h1
      have hmod : (q * y.2) % 2 = 0 := by rw [hqy]; omega
      rw [Int.mul_emod, hq1, one_mul] at hmod
      exact Int.dvd_of_emod_eq_zero (by omega)
    obtain ⟨k, hk⟩ := hy2_even
    have hy0_eq : y.1 = q * k := by rw [hk] at hqy; linarith
    refine ⟨(0, -k), ?_⟩
    rw [hmat_add]
    ext <;> simp [hp0, hr0, hs2, hy0_eq, hk]
  · have hpr' : p ≠ 0 ∨ r ≠ 0 := by tauto
    obtain ⟨v₀, v₁, d, m, u₀, u₁, hd, hp, hq, hr, hs, hbez⟩ := rank_one_outer hps hpr'
    have hnot2 : ¬ ((2 : ℤ) ∣ d ∧ (2 : ℤ) ∣ m) := by
      rintro ⟨⟨d', hd'⟩, ⟨m', hm'⟩⟩
      apply hns
      refine ⟨⟨v₀ * d', by rw [hp, hd']; ring⟩, ⟨v₀ * m', by rw [hq, hm']; ring⟩,
        ⟨v₁ * d', by rw [hr, hd']; ring⟩, ⟨v₁ * m', by rw [hs, hm']; ring⟩⟩
    let gdm : ℕ := Int.gcd d m
    have hgdm_dvd2 : (gdm : ℤ) ∣ 2 := by
      have hd' : (gdm : ℤ) ∣ d := Int.gcd_dvd_left d m
      have hm' : (gdm : ℤ) ∣ m := Int.gcd_dvd_right d m
      have hdiv : (gdm : ℤ) ∣ v₀ * d + v₁ * m :=
        dvd_add (dvd_mul_of_dvd_right hd' v₀) (dvd_mul_of_dvd_right hm' v₁)
      rwa [← hp, ← hs, htr] at hdiv
    have hgdm_ne2 : gdm ≠ 2 := by
      intro h2
      apply hnot2
      have h2' : (gdm : ℤ) = 2 := by exact_mod_cast h2
      exact ⟨h2' ▸ Int.gcd_dvd_left d m, h2' ▸ Int.gcd_dvd_right d m⟩
    have hgdm_le : gdm ≤ 2 := Nat.le_of_dvd (by decide) (by exact_mod_cast hgdm_dvd2)
    have hgdm_ne0 : gdm ≠ 0 := by
      intro h0
      have hd0 : (0 : ℤ) ∣ d := by
        have := Int.gcd_dvd_left (a := d) (b := m)
        rwa [show (Int.gcd d m : ℤ) = 0 by exact_mod_cast h0] at this
      exact hd (zero_dvd_iff.mp hd0)
    have hgdm1 : gdm = 1 := by omega
    have hbez2 : d * Int.gcdA d m + m * Int.gcdB d m = 1 := by
      have := Int.gcd_eq_gcd_ab d m
      change (gdm : ℤ) = d * Int.gcdA d m + m * Int.gcdB d m at this
      rw [hgdm1] at this
      exact this.symm
    let T : ℤ := d * y.1 + m * y.2
    have h2y0 : 2 * y.1 = v₀ * T := by dsimp [T]; rw [← hy0, hp, hq]; ring
    have h2y1 : 2 * y.2 = v₁ * T := by dsimp [T]; rw [← hy1, hr, hs]; ring
    let k : ℤ := u₀ * y.1 + u₁ * y.2
    have hT : T = 2 * k := by
      calc
        T = (u₀ * v₀ + u₁ * v₁) * T := by rw [hbez, one_mul]
        _ = u₀ * (v₀ * T) + u₁ * (v₁ * T) := by ring
        _ = u₀ * (2 * y.1) + u₁ * (2 * y.2) := by rw [← h2y0, ← h2y1]
        _ = 2 * k := by dsimp [k]; ring
    have hy0k : y.1 = v₀ * k := by rw [hT] at h2y0; linarith
    have hy1k : y.2 = v₁ * k := by rw [hT] at h2y1; linarith
    refine ⟨(-Int.gcdA d m * k, -Int.gcdB d m * k), ?_⟩
    rw [hmat_add]
    ext
    · change p * (-Int.gcdA d m * k) + q * (-Int.gcdB d m * k) = -y.1
      rw [hp, hq, hy0k]
      calc
        v₀ * d * (-Int.gcdA d m * k) + v₀ * m * (-Int.gcdB d m * k)
            = -(v₀ * k) * (d * Int.gcdA d m + m * Int.gcdB d m) := by ring
        _ = -(v₀ * k) := by rw [hbez2, mul_one]
    · change r * (-Int.gcdA d m * k) + s * (-Int.gcdB d m * k) = -y.2
      rw [hr, hs, hy1k]
      calc
        v₁ * d * (-Int.gcdA d m * k) + v₁ * m * (-Int.gcdB d m * k)
            = -(v₁ * k) * (d * Int.gcdA d m + m * Int.gcdB d m) := by ring
        _ = -(v₁ * k) := by rw [hbez2, mul_one]

/-! ### Normalization of a single reflection lift -/

/-- A normalized reflection lift in a torsion-free `D_∞`-extension: its square is the primitive
`+1`-eigenvector `axis.y` and its conjugation action on `L` is `axis.σ`. -/
structure ReflectionLift {G : Type u} [Group G] (π : G →* DihedralGroup 0)
    (e : π.ker ≃* Multiplicative (Fin 2 → ℤ)) (target : DihedralGroup 0) where
  /-- The normalized lift in `G`. -/
  gen : G
  /-- Projection onto the target reflection in `D_∞`. -/
  proj : π gen = target
  /-- Associated integer reflection datum on `ℤ²`. -/
  axis : ReflectionAxis
  /-- Normalized glide square `gen² = y`. -/
  sq : gen * gen = latticeHom π.ker e (Multiplicative.ofAdd axis.y)
  /-- Commutation relation `gen * t(v) = t(σ v) * gen`. -/
  act : ∀ v : Lattice, gen * latticeHom π.ker e (Multiplicative.ofAdd v) =
    latticeHom π.ker e (Multiplicative.ofAdd (axis.σ v)) * gen
  /-- Agreement of `axis.σ` with the conjugation matrix of `gen`. -/
  mat_eq : ∀ v : Lattice, axis.σ v = matMap (QuantitativeCollision.conjMatrix π.ker e gen) v

/-- No shift of an element outside `ker π` can have order `2` in a torsion-free group. -/
private theorem no_order_two_lift {G : Type u} [Group G] (htf : IsMulTorsionFree G)
    (π : G →* DihedralGroup 0) (e : π.ker ≃* Multiplicative (Fin 2 → ℤ))
    {a : G} (ha : π a ≠ 1) {w : Lattice}
    (hsq : (latticeHom π.ker e (Multiplicative.ofAdd w) * a) *
      (latticeHom π.ker e (Multiplicative.ofAdd w) * a) = 1) : False := by
  let x : G := latticeHom π.ker e (Multiplicative.ofAdd w) * a
  have hx_ne : x ≠ 1 := by
    intro hx1
    apply ha
    have hπ : π x = 1 := by rw [hx1, map_one]
    have hw : π (latticeHom π.ker e (Multiplicative.ofAdd w)) = 1 :=
      latticeHom_mem π.ker e w
    rw [show x = latticeHom π.ker e (Multiplicative.ofAdd w) * a from rfl,
      map_mul, hw, one_mul] at hπ
    exact hπ
  have hx2 : x ^ 2 = 1 := by simpa [pow_two] using hsq
  have : IsMulTorsionFree G := htf
  exact hx_ne <| IsMulTorsionFree.eq_of_pow_eq_pow_of_commute (by decide : (2 : ℕ) ≠ 0)
    (Commute.one_right x) (by rw [hx2, one_pow])

/-- **Reflection normalization**: in a torsion-free extension `1 → L → G → D_∞ → 1` with
`L ≃* ℤ²`, any lift `a` of a reflection `sr k` acting by `det(σ) = -1` can be shifted by `L` to
a normalized `ReflectionLift` with the same conjugation matrix. -/
theorem normalize_reflection {G : Type u} [Group G] (htf : IsMulTorsionFree G)
    (π : G →* DihedralGroup 0) (e : π.ker ≃* Multiplicative (Fin 2 → ℤ))
    (a : G) (k : ZMod 0) (hπ : π a = DihedralGroup.sr k)
    (hdet : (QuantitativeCollision.conjMatrix π.ker e a).det = -1) :
    ∃ L : ReflectionLift π e (DihedralGroup.sr k),
      QuantitativeCollision.conjMatrix π.ker e L.gen =
        QuantitativeCollision.conjMatrix π.ker e a := by
  set M := QuantitativeCollision.conjMatrix π.ker e a
  have ha2_ker : a * a ∈ π.ker := by
    change π (a * a) = 1
    rw [map_mul, hπ]
    change DihedralGroup.r (k - k) = DihedralGroup.r 0
    simp
  have hMsq : M * M = 1 := by
    rw [← conjMatrix_mul π.ker e, conjMatrix_of_mem π.ker e ha2_ker]
  obtain ⟨h11, habc⟩ := refl_matrix_entries hMsq hdet
  let y : Lattice := Multiplicative.toAdd (latticeEquiv π.ker e ⟨a * a, ha2_ker⟩)
  have hsq_a : a * a = latticeHom π.ker e (Multiplicative.ofAdd y) := by
    change a * a = ((latticeEquiv π.ker e).symm (Multiplicative.ofAdd y) : G)
    simp [y]
  have hy_fix : matMap M y = y := by
    apply Multiplicative.ofAdd.injective
    apply latticeHom_injective π.ker e
    rw [← conj_latticeHom π.ker e, ← hsq_a]
    group
  have hshift_sq : ∀ w : Lattice,
      (latticeHom π.ker e (Multiplicative.ofAdd w) * a) *
        (latticeHom π.ker e (Multiplicative.ofAdd w) * a) =
      latticeHom π.ker e (Multiplicative.ofAdd (w + matMap M w + y)) := by
    intro w
    calc
      (latticeHom π.ker e (Multiplicative.ofAdd w) * a) *
          (latticeHom π.ker e (Multiplicative.ofAdd w) * a)
          = latticeHom π.ker e (Multiplicative.ofAdd w) *
              (a * latticeHom π.ker e (Multiplicative.ofAdd w)) * a := by group
      _ = latticeHom π.ker e (Multiplicative.ofAdd w) *
              (latticeHom π.ker e (Multiplicative.ofAdd (matMap M w)) * a) * a := by
            rw [mul_latticeHom π.ker e]
      _ = latticeHom π.ker e (Multiplicative.ofAdd w) *
              latticeHom π.ker e (Multiplicative.ofAdd (matMap M w)) * (a * a) := by group
      _ = latticeHom π.ker e (Multiplicative.ofAdd (w + matMap M w + y)) := by
            rw [hsq_a, ← latticeHom_add, ← latticeHom_add]
  have hπ_ne : π a ≠ 1 := by
    rw [hπ]
    intro h
    cases h
  -- Step 1: torsion-freeness rules out swap-type reflections (`I + M` not divisible by 2).
  have heven : 2 ∣ (M 0 0 + 1) ∧ 2 ∣ M 0 1 ∧ 2 ∣ M 1 0 ∧ 2 ∣ (1 - M 0 0) := by
    by_contra hns
    obtain ⟨w, hw⟩ := non_split_surjective hMsq hdet hns y hy_fix
    apply no_order_two_lift htf π e hπ_ne (w := w)
    rw [hshift_sq w]
    have hz : w + matMap M w + y = 0 := by
      rw [add_comm w (matMap M w), hw, neg_add_cancel]
    rw [hz, latticeHom_zero]
  -- Step 2: factor `(I + M) / 2 = v ⊗ μ` with `μ(v) = 1`.
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩, ⟨r, hr⟩, ⟨s, hs⟩⟩ := heven
  have hps : p * s = q * r := by
    have : (2 * p) * (2 * s) = (2 * q) * (2 * r) := by
      rw [← hp, ← hq, ← hr, ← hs]; nlinarith
    linarith
  have htr1 : p + s = 1 := by linarith
  obtain ⟨v₀, v₁, μ₀, μ₁, hpv, hqv, hrv, hsv, hvm⟩ := rank_one_idempotent hps htr1
  let v : Lattice := (v₀, v₁)
  let φ : LinearForm :=
    { toFun := fun x ↦ μ₀ * x.1 + μ₁ * x.2
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp; ring }
  have hφv : φ v = 1 := by
    change μ₀ * v₀ + μ₁ * v₁ = 1; linarith
  have hrefl : ∀ x : Lattice, matMap M x + x = (2 * φ x) • v := by
    intro x
    ext
    · change (M 0 0 * x.1 + M 0 1 * x.2) + x.1 = (2 * (μ₀ * x.1 + μ₁ * x.2)) * v₀
      have h00 : M 0 0 + 1 = 2 * (v₀ * μ₀) := by linarith
      have h01 : M 0 1 = 2 * (v₀ * μ₁) := by linarith
      linear_combination x.1 * h00 + x.2 * h01
    · change (M 1 0 * x.1 + M 1 1 * x.2) + x.2 = (2 * (μ₀ * x.1 + μ₁ * x.2)) * v₁
      have h10 : M 1 0 = 2 * (v₁ * μ₀) := by linarith
      have h11' : M 1 1 + 1 = 2 * (v₁ * μ₁) := by linarith
      linear_combination x.1 * h10 + x.2 * h11'
  have hφfix : ∀ x : Lattice, φ (matMap M x) = φ x := by
    intro x
    have h := congrArg φ (hrefl x)
    rw [map_add, map_zsmul, hφv, smul_eq_mul, mul_one] at h
    linarith
  have hy_eq : y = φ y • v := by
    have h := hrefl y
    rw [hy_fix] at h
    ext
    · have h1 := congrArg Prod.fst h
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h1 ⊢
      linarith
    · have h2 := congrArg Prod.snd h
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h2 ⊢
      linarith
  -- Step 3: torsion-freeness forces `φ(y)` to be odd, so shifting by `-((φ y - 1)/2) • v`
  -- normalizes `a'² = v`.
  have hφy_odd : ¬ (2 ∣ φ y) := by
    rintro ⟨t, ht⟩
    apply no_order_two_lift htf π e hπ_ne (w := (-t) • v)
    rw [hshift_sq ((-t) • v)]
    have hz : (-t) • v + matMap M ((-t) • v) + y = 0 := by
      rw [add_comm ((-t) • v), hrefl ((-t) • v), map_zsmul, hφv, hy_eq, ht]
      ext <;> simp
    rw [hz, latticeHom_zero]
  have hodd : φ y % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one (φ y) with h0 | h1
    · exact (hφy_odd (Int.dvd_of_emod_eq_zero h0)).elim
    · exact h1
  let t : ℤ := (φ y - 1) / 2
  have ht2 : 2 * t + 1 = φ y := by omega
  let a' : G := latticeHom π.ker e (Multiplicative.ofAdd ((-t) • v)) * a
  have hπ' : π a' = DihedralGroup.sr k := by
    change π (latticeHom π.ker e (Multiplicative.ofAdd ((-t) • v)) * a) = _
    rw [map_mul, show π (latticeHom π.ker e (Multiplicative.ofAdd ((-t) • v))) = 1 from
      latticeHom_mem π.ker e _, one_mul, hπ]
  have hM' : QuantitativeCollision.conjMatrix π.ker e a' = M := by
    change QuantitativeCollision.conjMatrix π.ker e
      (latticeHom π.ker e (Multiplicative.ofAdd ((-t) • v)) * a) = M
    rw [conjMatrix_mul, conjMatrix_of_mem π.ker e (latticeHom_mem π.ker e _), one_mul]
  have hsq' : a' * a' = latticeHom π.ker e (Multiplicative.ofAdd v) := by
    change (latticeHom π.ker e (Multiplicative.ofAdd ((-t) • v)) * a) *
      (latticeHom π.ker e (Multiplicative.ofAdd ((-t) • v)) * a) = _
    rw [hshift_sq]
    congr 2
    rw [add_comm ((-t) • v), hrefl ((-t) • v), map_zsmul, hφv, hy_eq]
    ext
    · simp; linear_combination -v.1 * ht2
    · simp; linear_combination -v.2 * ht2
  let σe : Lattice ≃+ Lattice :=
    { toFun := matMap M
      invFun := matMap M
      left_inv := fun x ↦ by rw [← matMap_mul, hMsq, matMap_one]
      right_inv := fun x ↦ by rw [← matMap_mul, hMsq, matMap_one]
      map_add' := fun x z ↦ map_add (matMap M) x z }
  let ax : ReflectionAxis :=
    { y := v
      φ := φ
      σ := σe
      eval_y := hφv
      φ_σ := hφfix
      σ_add_self := hrefl }
  refine ⟨⟨a', hπ', ax, hsq', ?_, ?_⟩, hM'⟩
  · intro x
    rw [mul_latticeHom π.ker e, hM']
    rfl
  · intro x
    rw [hM']
    rfl

/-! ### Trace identity, transversality, and independent `-1`-eigenvectors -/

/-- Entry formula for the reflection matrix `M` associated with a `ReflectionAxis`. -/
private theorem matMap_entries_of_axis {M : Matrix (Fin 2) (Fin 2) ℤ} (a : ReflectionAxis)
    (h : ∀ v : Lattice, a.σ v = matMap M v) :
    M 0 0 = 2 * a.φ (1, 0) * a.y.1 - 1 ∧
    M 0 1 = 2 * a.φ (0, 1) * a.y.1 ∧
    M 1 0 = 2 * a.φ (1, 0) * a.y.2 ∧
    M 1 1 = 2 * a.φ (0, 1) * a.y.2 - 1 := by
  have hM : ∀ v : Lattice, matMap M v =
      (2 * (a.φ (1, 0) * v.1 + a.φ (0, 1) * v.2) * a.y.1 - v.1,
       2 * (a.φ (1, 0) * v.1 + a.φ (0, 1) * v.2) * a.y.2 - v.2) := by
    intro v
    have hr := a.σ_add_self v
    rw [h v, a.eval_eq v] at hr
    ext
    · have := congrArg Prod.fst hr
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at this ⊢
      linarith
    · have := congrArg Prod.snd hr
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at this ⊢
      linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := congrArg Prod.fst (hM (1, 0)); simpa [matMap] using this
  · have := congrArg Prod.fst (hM (0, 1)); simpa [matMap] using this
  · have := congrArg Prod.snd (hM (1, 0)); simpa [matMap] using this
  · have := congrArg Prod.snd (hM (0, 1)); simpa [matMap] using this

/-- **Trace identity for two integer reflections**:
`tr(M₁ M₂) + 2 = 4 * a₁.φ(a₂.y) * a₂.φ(a₁.y)`. -/
theorem trace_reflection_product {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℤ}
    (a₁ a₂ : ReflectionAxis)
    (h₁ : ∀ v : Lattice, a₁.σ v = matMap M₁ v)
    (h₂ : ∀ v : Lattice, a₂.σ v = matMap M₂ v) :
    (M₁ * M₂).trace + 2 = 4 * a₁.φ a₂.y * a₂.φ a₁.y := by
  obtain ⟨h100, h101, h110, h111⟩ := matMap_entries_of_axis a₁ h₁
  obtain ⟨h200, h201, h210, h211⟩ := matMap_entries_of_axis a₂ h₂
  have h1_one : a₁.φ (1, 0) * a₁.y.1 + a₁.φ (0, 1) * a₁.y.2 = 1 := by
    rw [← a₁.eval_eq a₁.y, a₁.eval_y]
  have h2_one : a₂.φ (1, 0) * a₂.y.1 + a₂.φ (0, 1) * a₂.y.2 = 1 := by
    rw [← a₂.eval_eq a₂.y, a₂.eval_y]
  rw [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
    h100, h101, h110, h111, h200, h201, h210, h211, a₁.eval_eq a₂.y, a₂.eval_eq a₁.y]
  linear_combination -2 * h1_one - 2 * h2_one

/-- Hyperbolicity `|tr(M₁ M₂)| > 2` (specifically `tr ≠ -2`) implies transversality of the two
reflection axes. -/
theorem transverse_of_hyperbolic {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℤ}
    (a₁ a₂ : ReflectionAxis)
    (h₁ : ∀ v : Lattice, a₁.σ v = matMap M₁ v)
    (h₂ : ∀ v : Lattice, a₂.σ v = matMap M₂ v)
    (hhyp : 2 < |(M₁ * M₂).trace|) :
    Transverse a₁ a₂ := by
  have htr := trace_reflection_product a₁ a₂ h₁ h₂
  have hne : (M₁ * M₂).trace + 2 ≠ 0 := by
    intro h0
    have : (M₁ * M₂).trace = -2 := by linarith
    rw [this] at hhyp
    norm_num at hhyp
  have hprod : a₁.φ a₂.y * a₂.φ a₁.y ≠ 0 := by
    intro hz
    rw [mul_assoc, hz, mul_zero] at htr
    exact hne htr
  exact ⟨left_ne_zero_of_mul hprod, right_ne_zero_of_mul hprod⟩

/-- Hyperbolicity `|tr(M₁ M₂)| > 2` (specifically `tr ≠ 2`) implies linear independence of the
two `-1`-eigenvectors `a₁.flipVec` and `a₂.flipVec`. -/
theorem flipVec_det_ne_zero {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℤ}
    (a₁ a₂ : ReflectionAxis)
    (h₁ : ∀ v : Lattice, a₁.σ v = matMap M₁ v)
    (h₂ : ∀ v : Lattice, a₂.σ v = matMap M₂ v)
    (hhyp : 2 < |(M₁ * M₂).trace|) :
    a₁.flipVec.1 * a₂.flipVec.2 - a₁.flipVec.2 * a₂.flipVec.1 ≠ 0 := by
  have htr := trace_reflection_product a₁ a₂ h₁ h₂
  have hne : (M₁ * M₂).trace ≠ 2 := by
    intro h2
    rw [h2] at hhyp
    norm_num at hhyp
  have h1ne : 1 - a₁.φ a₂.y * a₂.φ a₁.y ≠ 0 := by
    intro h0
    apply hne
    have hprod : a₁.φ a₂.y * a₂.φ a₁.y = 1 := by linarith
    rw [mul_assoc, hprod] at htr
    linarith
  have h1_one : a₁.φ (1, 0) * a₁.y.1 + a₁.φ (0, 1) * a₁.y.2 = 1 := by
    rw [← a₁.eval_eq a₁.y, a₁.eval_y]
  have h2_one : a₂.φ (1, 0) * a₂.y.1 + a₂.φ (0, 1) * a₂.y.2 = 1 := by
    rw [← a₂.eval_eq a₂.y, a₂.eval_y]
  have hdet_id : (a₁.φ (1, 0) * a₂.φ (0, 1) - a₁.φ (0, 1) * a₂.φ (1, 0)) *
      (a₁.y.1 * a₂.y.2 - a₁.y.2 * a₂.y.1) = 1 - a₁.φ a₂.y * a₂.φ a₁.y := by
    rw [a₁.eval_eq a₂.y, a₂.eval_eq a₁.y]
    linear_combination (a₂.φ (1, 0) * a₂.y.1 + a₂.φ (0, 1) * a₂.y.2) * h1_one + h2_one
  intro hz
  apply h1ne
  rw [← hdet_id]
  have hz' : a₁.φ (1, 0) * a₂.φ (0, 1) - a₁.φ (0, 1) * a₂.φ (1, 0) = 0 := by
    dsimp [ReflectionAxis.flipVec] at hz
    linarith
  rw [hz', zero_mul]

end Flagship2
