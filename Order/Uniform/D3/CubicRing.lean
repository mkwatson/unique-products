/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Uniform.D3.Statement
import Mathlib.Algebra.Algebra.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Algebraic Infrastructure for `CubicRing`, `CubicPadicInt`, and `SL1CyclicOrder3`

We establish:
- `Algebra R (CubicRing R c₀ c₁)` and the `R`-linear coordinate equivalence `≃ₗ[R] (Fin 3 → R)`.
- Basic `p`-adic divisibility and completeness lemmas on `ℤ_[p]` and `CubicPadicInt p c₀ c₁`.
- The explicit 3-element cyclic-algebra matrix model `cycMat σ π a b c ∈ M₃(R)`, its determinant
  formula, congruence characterization, and determinant-uniqueness lemma for elements congruent to
  the identity modulo `p`.
- The conjugation automorphisms `tau2Aut` (`A ↦ A.map σ`) and `diagConjAut ω`
  (`A ↦ Ω A Ω⁻¹` with `Ω = diag(ω, σ ω, σ² ω)`) on `SL1D3GammaK p c₀ c₁ σ k`, together with
  finiteness of the subgroup they generate when `ω ^ N = 1` and `σ ω = ω ^ r`.
-/

@[expose] public section

namespace Collision.D3.Proof

/-! ### Part 1: `Algebra` and `LinearEquiv` structure on `CubicRing` -/

section CubicAlgebra

variable {R : Type*} [CommRing R] {c₀ c₁ : R}

/-- `CubicRing R c₀ c₁` as an `R`-algebra via `CubicRing.ofBaseHom`. -/
instance instAlgebraCubicRing : Algebra R (CubicRing R c₀ c₁) :=
  CubicRing.ofBaseHom.toAlgebra

@[simp]
lemma smul_a₀ (r : R) (x : CubicRing R c₀ c₁) : (r • x).a₀ = r * x.a₀ := by
  change (CubicRing.ofBase r * x).a₀ = r * x.a₀
  simp [CubicRing.ofBase]

@[simp]
lemma smul_a₁ (r : R) (x : CubicRing R c₀ c₁) : (r • x).a₁ = r * x.a₁ := by
  change (CubicRing.ofBase r * x).a₁ = r * x.a₁
  simp [CubicRing.ofBase]

@[simp]
lemma smul_a₂ (r : R) (x : CubicRing R c₀ c₁) : (r • x).a₂ = r * x.a₂ := by
  change (CubicRing.ofBase r * x).a₂ = r * x.a₂
  simp [CubicRing.ofBase]

/-- Every element of `CubicRing R c₀ c₁` decomposes uniquely as `a₀ + a₁ w + a₂ w²`. -/
theorem cubicRing_decomp (x : CubicRing R c₀ c₁) :
    x = CubicRing.ofBase x.a₀ + CubicRing.ofBase x.a₁ * CubicRing.gen +
      CubicRing.ofBase x.a₂ * CubicRing.gen ^ 2 := by
  ext <;> simp [CubicRing.ofBase, CubicRing.gen, pow_two]

/-- `R`-linear equivalence between `CubicRing R c₀ c₁` and `Fin 3 → R`. -/
def cubicRingLinearEquiv (R : Type*) [CommRing R] (c₀ c₁ : R) :
    CubicRing R c₀ c₁ ≃ₗ[R] (Fin 3 → R) where
  toFun x := ![x.a₀, x.a₁, x.a₂]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' r x := by ext i; fin_cases i <;> simp
  invFun f := ⟨f 0, f 1, f 2⟩
  left_inv x := by ext <;> rfl
  right_inv f := by ext i; fin_cases i <;> rfl

/-- `R`-linear equivalence between `M₃(CubicRing R c₀ c₁)` and `Fin 3 × Fin 3 × Fin 3 → R`. -/
def mat3CubicLinearEquiv (R : Type*) [CommRing R] (c₀ c₁ : R) :
    Matrix (Fin 3) (Fin 3) (CubicRing R c₀ c₁) ≃ₗ[R] (Fin 3 × Fin 3 × Fin 3 → R) where
  toFun M ijk := cubicRingLinearEquiv R c₀ c₁ (M ijk.1 ijk.2.1) ijk.2.2
  map_add' A B := by
    ext ⟨i, j, k⟩
    simp only [Matrix.add_apply, map_add, Pi.add_apply]
  map_smul' r A := by
    ext ⟨i, j, k⟩
    simp only [Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    fin_cases k <;> simp [cubicRingLinearEquiv]
  invFun f i j := (cubicRingLinearEquiv R c₀ c₁).symm fun k ↦ f (i, j, k)
  left_inv M := by
    refine Matrix.ext fun i j ↦ ?_
    exact (cubicRingLinearEquiv R c₀ c₁).symm_apply_apply (M i j)
  right_inv f := by
    ext ⟨i, j, k⟩
    change cubicRingLinearEquiv R c₀ c₁
      ((cubicRingLinearEquiv R c₀ c₁).symm fun k' ↦ f (i, j, k')) k = f (i, j, k)
    rw [(cubicRingLinearEquiv R c₀ c₁).apply_symm_apply]

end CubicAlgebra

/-! ### Part 2: `p`-adic divisibility and completeness helpers -/

section PadicHelpers

variable {p : ℕ} [Fact p.Prime]

/-- `PadicInt.toZModPow n x = 0` iff `(p : ℤ_[p]) ^ n ∣ x`. -/
theorem toZModPow_eq_zero_iff_dvd (n : ℕ) (x : ℤ_[p]) :
    PadicInt.toZModPow n x = 0 ↔ (p : ℤ_[p]) ^ n ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

/-- If `(p : ℤ_[p]) ^ n ∣ x` for every `n`, then `x = 0`. -/
theorem padicInt_eq_zero_of_forall_pow_dvd {x : ℤ_[p]}
    (hx : ∀ n : ℕ, (p : ℤ_[p]) ^ n ∣ x) : x = 0 := by
  rw [← PadicInt.ext_of_toZModPow]
  intro n
  rw [map_zero, toZModPow_eq_zero_iff_dvd]
  exact hx n

/-- Any sequence `x : ℕ → ℤ_[p]` with `(p : ℤ_[p]) ^ n ∣ x (n + 1) - x n` has a `p`-adic limit
`L : ℤ_[p]` satisfying `(p : ℤ_[p]) ^ n ∣ L - x n` for every `n`. -/
theorem padicInt_limit_of_pow_dvd (x : ℕ → ℤ_[p])
    (hx : ∀ n : ℕ, (p : ℤ_[p]) ^ n ∣ (x (n + 1) - x n)) :
    ∃ L : ℤ_[p], ∀ n : ℕ, (p : ℤ_[p]) ^ n ∣ (L - x n) := by
  have hle : ∀ {m n : ℕ}, m ≤ n → (p : ℤ_[p]) ^ m ∣ (x m - x n) := by
    intro m n hmn
    induction hmn with
    | refl => simp
    | @step k hmk ih =>
      have h1 : x m - x (k + 1) = (x m - x k) - (x (k + 1) - x k) := by ring
      rw [h1]
      exact dvd_sub ih (dvd_trans (pow_dvd_pow (p : ℤ_[p]) hmk) (hx k))
  have hprec : ∀ {m n : ℕ}, m ≤ n →
      x m ≡ x n [SMOD ((IsLocalRing.maximalIdeal ℤ_[p]) ^ m • (⊤ : Submodule ℤ_[p] ℤ_[p]))] := by
    intro m n hmn
    simp only [← Ideal.one_eq_top, smul_eq_mul, mul_one, SModEq.sub_mem,
      PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact hle hmn
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := IsLocalRing.maximalIdeal ℤ_[p]) x hprec
  refine ⟨L, fun n ↦ ?_⟩
  have hLn := hL n
  simp only [← Ideal.one_eq_top, smul_eq_mul, mul_one, SModEq.sub_mem,
    PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hLn
  have : L - x n = -(x n - L) := by ring
  rw [this]
  exact dvd_neg.mpr hLn

/-- An element of `ℤ_[p]` is a unit iff its reduction modulo `p` is nonzero. -/
theorem padicInt_isUnit_iff_toZMod_ne_zero (x : ℤ_[p]) :
    IsUnit x ↔ PadicInt.toZMod x ≠ 0 := by
  rw [← not_iff_not, not_not, ← RingHom.mem_ker, PadicInt.ker_toZMod,
    PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton,
    ← PadicInt.norm_lt_one_iff_dvd, ← PadicInt.not_isUnit_iff]

/-- Adding a multiple of `p` to a unit in `ℤ_[p]` yields a unit. -/
theorem padicInt_isUnit_add_p_mul {u : ℤ_[p]} (hu : IsUnit u) (v : ℤ_[p]) :
    IsUnit (u + (p : ℤ_[p]) * v) := by
  rw [padicInt_isUnit_iff_toZMod_ne_zero] at hu ⊢
  rw [map_add, map_mul]
  have hp0 : PadicInt.toZMod (p : ℤ_[p]) = 0 := by
    rw [map_natCast, ZMod.natCast_self]
  simpa [hp0] using hu

/-- Coordinatewise divisibility by `p ^ n` in `CubicPadicInt p c₀ c₁`. -/
def CubicDvd {c₀ c₁ : ℤ_[p]} (n : ℕ) (x : CubicPadicInt p c₀ c₁) : Prop :=
  (p : ℤ_[p]) ^ n ∣ x.a₀ ∧ (p : ℤ_[p]) ^ n ∣ x.a₁ ∧ (p : ℤ_[p]) ^ n ∣ x.a₂

theorem cubicDvd_iff_toZModPow_eq_zero {c₀ c₁ : ℤ_[p]} (n : ℕ) (x : CubicPadicInt p c₀ c₁) :
    CubicDvd n x ↔ cubicToZModPow p c₀ c₁ n x = 0 := by
  simp only [CubicDvd, cubicToZModPow, CubicRing.map, CubicRing.ext_iff, RingHom.coe_mk,
    MonoidHom.coe_mk, OneHom.coe_mk, CubicRing.zero_a₀, CubicRing.zero_a₁, CubicRing.zero_a₂,
    toZModPow_eq_zero_iff_dvd]

theorem cubicDvd_iff_exists_smul {c₀ c₁ : ℤ_[p]} (n : ℕ) (x : CubicPadicInt p c₀ c₁) :
    CubicDvd n x ↔ ∃ y : CubicPadicInt p c₀ c₁, x = (p : ℤ_[p]) ^ n • y := by
  constructor
  · rintro ⟨⟨y₀, h₀⟩, ⟨y₁, h₁⟩, ⟨y₂, h₂⟩⟩
    refine ⟨⟨y₀, y₁, y₂⟩, ?_⟩
    ext <;> simp [h₀, h₁, h₂]
  · rintro ⟨y, rfl⟩
    exact ⟨⟨y.a₀, by simp⟩, ⟨y.a₁, by simp⟩, ⟨y.a₂, by simp⟩⟩

theorem cubicDvd_zero {c₀ c₁ : ℤ_[p]} (n : ℕ) : CubicDvd n (0 : CubicPadicInt p c₀ c₁) :=
  ⟨dvd_zero _, dvd_zero _, dvd_zero _⟩

theorem cubicDvd_add {c₀ c₁ : ℤ_[p]} {n : ℕ} {x y : CubicPadicInt p c₀ c₁}
    (hx : CubicDvd n x) (hy : CubicDvd n y) : CubicDvd n (x + y) :=
  ⟨dvd_add hx.1 hy.1, dvd_add hx.2.1 hy.2.1, dvd_add hx.2.2 hy.2.2⟩

theorem cubicDvd_sub {c₀ c₁ : ℤ_[p]} {n : ℕ} {x y : CubicPadicInt p c₀ c₁}
    (hx : CubicDvd n x) (hy : CubicDvd n y) : CubicDvd n (x - y) :=
  ⟨dvd_sub hx.1 hy.1, dvd_sub hx.2.1 hy.2.1, dvd_sub hx.2.2 hy.2.2⟩

theorem cubicDvd_neg {c₀ c₁ : ℤ_[p]} {n : ℕ} {x : CubicPadicInt p c₀ c₁}
    (hx : CubicDvd n x) : CubicDvd n (-x) :=
  ⟨dvd_neg.mpr hx.1, dvd_neg.mpr hx.2.1, dvd_neg.mpr hx.2.2⟩

theorem cubicDvd_mul_left {c₀ c₁ : ℤ_[p]} {n : ℕ} {x : CubicPadicInt p c₀ c₁}
    (y : CubicPadicInt p c₀ c₁) (hx : CubicDvd n x) : CubicDvd n (y * x) := by
  obtain ⟨u, rfl⟩ := (cubicDvd_iff_exists_smul n x).mp hx
  rw [cubicDvd_iff_exists_smul]
  exact ⟨y * u, by rw [mul_smul_comm]⟩

theorem cubicDvd_mul_right {c₀ c₁ : ℤ_[p]} {n : ℕ} {x : CubicPadicInt p c₀ c₁}
    (hx : CubicDvd n x) (y : CubicPadicInt p c₀ c₁) : CubicDvd n (x * y) := by
  rw [mul_comm]
  exact cubicDvd_mul_left y hx

theorem cubicDvd_mul {c₀ c₁ : ℤ_[p]} {m n : ℕ} {x y : CubicPadicInt p c₀ c₁}
    (hx : CubicDvd m x) (hy : CubicDvd n y) : CubicDvd (m + n) (x * y) := by
  obtain ⟨u, rfl⟩ := (cubicDvd_iff_exists_smul m x).mp hx
  obtain ⟨v, rfl⟩ := (cubicDvd_iff_exists_smul n y).mp hy
  rw [cubicDvd_iff_exists_smul]
  exact ⟨u * v, by rw [smul_mul_smul_comm, pow_add]⟩

theorem cubicDvd_mono {c₀ c₁ : ℤ_[p]} {m n : ℕ} (hmn : m ≤ n) {x : CubicPadicInt p c₀ c₁}
    (hx : CubicDvd n x) : CubicDvd m x :=
  ⟨dvd_trans (pow_dvd_pow _ hmn) hx.1, dvd_trans (pow_dvd_pow _ hmn) hx.2.1,
    dvd_trans (pow_dvd_pow _ hmn) hx.2.2⟩

theorem cubicPadicInt_eq_zero_of_forall_cubicDvd {c₀ c₁ : ℤ_[p]} {x : CubicPadicInt p c₀ c₁}
    (hx : ∀ n : ℕ, CubicDvd n x) : x = 0 := by
  ext
  · simpa using padicInt_eq_zero_of_forall_pow_dvd fun n ↦ (hx n).1
  · simpa using padicInt_eq_zero_of_forall_pow_dvd fun n ↦ (hx n).2.1
  · simpa using padicInt_eq_zero_of_forall_pow_dvd fun n ↦ (hx n).2.2

/-- Coordinatewise `p`-adic limit of a Cauchy sequence in `CubicPadicInt p c₀ c₁`. -/
theorem cubicPadicInt_limit_of_cubicDvd {c₀ c₁ : ℤ_[p]} (x : ℕ → CubicPadicInt p c₀ c₁)
    (hx : ∀ n : ℕ, CubicDvd n (x (n + 1) - x n)) :
    ∃ L : CubicPadicInt p c₀ c₁, ∀ n : ℕ, CubicDvd n (L - x n) := by
  obtain ⟨L₀, h₀⟩ := padicInt_limit_of_pow_dvd (fun n ↦ (x n).a₀) fun n ↦ (hx n).1
  obtain ⟨L₁, h₁⟩ := padicInt_limit_of_pow_dvd (fun n ↦ (x n).a₁) fun n ↦ (hx n).2.1
  obtain ⟨L₂, h₂⟩ := padicInt_limit_of_pow_dvd (fun n ↦ (x n).a₂) fun n ↦ (hx n).2.2
  exact ⟨⟨L₀, L₁, L₂⟩, fun n ↦ ⟨h₀ n, h₁ n, h₂ n⟩⟩

/-- Any `ℤ_[p]`-linear ring homomorphism of `CubicPadicInt p c₀ c₁` preserves `CubicDvd n`. -/
theorem cubicDvd_map_of_fixes_base {c₀ c₁ : ℤ_[p]}
    (σ : CubicPadicInt p c₀ c₁ →+* CubicPadicInt p c₀ c₁)
    (hbase : ∀ r : ℤ_[p], σ (CubicRing.ofBase r) = CubicRing.ofBase r)
    {n : ℕ} {x : CubicPadicInt p c₀ c₁} (hx : CubicDvd n x) :
    CubicDvd n (σ x) := by
  obtain ⟨y, rfl⟩ := (cubicDvd_iff_exists_smul n x).mp hx
  rw [cubicDvd_iff_exists_smul]
  refine ⟨σ y, ?_⟩
  change σ (CubicRing.ofBase ((p : ℤ_[p]) ^ n) * y) = CubicRing.ofBase ((p : ℤ_[p]) ^ n) * σ y
  rw [map_mul, hbase]

end PadicHelpers

/-! ### Part 3: The cyclic-algebra matrix model `cycMat σ π a b c` -/

section CycMat

variable {R : Type*} [CommRing R]

/-- The `3 × 3` matrix representation of `a + b Π + c Π²` in the cyclic algebra order
`R ⊕ R Π ⊕ R Π²` (`Π³ = π`, `Π x = σ(x) Π`). -/
def cycMat (σ : R ≃+* R) (π : R) (a b c : R) : Matrix (Fin 3) (Fin 3) R :=
  !![a, b, c;
     π * σ c, σ a, σ b;
     π * σ (σ b), π * σ (σ c), σ (σ a)]

/-- The identity matrix is `cycMat σ π 1 0 0`. -/
theorem cycMat_one (σ : R ≃+* R) (π : R) : cycMat σ π 1 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cycMat, map_one, map_zero]

/-- Every `cycMat σ π a b c` satisfies the cyclic-algebra Frobenius-twist identity
`Π * A = A.map σ * Π` whenever `σ π = π` and `σ³ = id`. -/
theorem piMatrix_mul_cycMat (σ : R ≃+* R) (π : R)
    (hπ : σ π = π) (hσ3 : ∀ x : R, σ (σ (σ x)) = x) (a b c : R) :
    piMatrix π * cycMat σ π a b c = (cycMat σ π a b c).map σ * piMatrix π := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [piMatrix, cycMat, Matrix.mul_apply, Fin.sum_univ_three, map_mul, hπ, hσ3] <;> ring

/-- Product of two `cycMat` matrices. -/
theorem cycMat_mul (σ : R ≃+* R) (π : R)
    (hπ : σ π = π) (hσ3 : ∀ x : R, σ (σ (σ x)) = x) (a₁ b₁ c₁ a₂ b₂ c₂ : R) :
    cycMat σ π a₁ b₁ c₁ * cycMat σ π a₂ b₂ c₂ =
      cycMat σ π
        (a₁ * a₂ + π * b₁ * σ c₂ + π * c₁ * σ (σ b₂))
        (a₁ * b₂ + b₁ * σ a₂ + π * c₁ * σ (σ c₂))
        (a₁ * c₂ + b₁ * σ b₂ + c₁ * σ (σ a₂)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cycMat, Matrix.mul_apply, Fin.sum_univ_three, map_add, map_mul, hπ, hσ3] <;> ring

/-- Entrywise application of `σ` to `cycMat σ π a b c`. -/
theorem cycMat_map_sigma (σ : R ≃+* R) (π : R) (hπ : σ π = π) (a b c : R) :
    (cycMat σ π a b c).map σ = cycMat σ π (σ a) (σ b) (σ c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cycMat, map_mul, hπ]

/-- Explicit determinant formula for `cycMat σ π a b c`. -/
def cycDet (σ : R ≃+* R) (π : R) (a b c : R) : R :=
  a * σ a * σ (σ a) + π * (b * σ b * σ (σ b)) + π ^ 2 * (c * σ c * σ (σ c)) -
    π * (a * σ b * σ (σ c) + b * σ c * σ (σ a) + c * σ a * σ (σ b))

theorem det_cycMat (σ : R ≃+* R) (π : R) (a b c : R) :
    (cycMat σ π a b c).det = cycDet σ π a b c := by
  rw [Matrix.det_fin_three]
  simp [cycMat, cycDet]
  ring

/-- `cycDet` is fixed by `σ` whenever `σ π = π` and `σ³ = id`. -/
theorem map_cycDet (σ : R ≃+* R) (π : R)
    (hπ : σ π = π) (hσ3 : ∀ x : R, σ (σ (σ x)) = x) (a b c : R) :
    σ (cycDet σ π a b c) = cycDet σ π a b c := by
  simp only [cycDet, map_sub, map_add, map_mul, map_pow, hπ, hσ3]
  ring

/-- Determinant uniqueness: if `a₁, a₂, b, c ∈ CubicPadicInt p c₀ c₁` satisfy `a₂ ≡ 1 (mod p)`,
`a₁ - a₂ = t • u₀` with `p ∣ t` and `u₀ + σ u₀ + σ² u₀ = ofBase tr₀` where `tr₀` is a unit in
`ℤ_[p]`, and `cycDet σ (ofBase p) a₁ b c = cycDet σ (ofBase p) a₂ b c`, then `t = 0`
(so `a₁ = a₂`). -/
theorem eq_of_cycDet_eq_of_sub_eq_smul {p : ℕ} [Fact p.Prime] {c₀ c₁ : ℤ_[p]}
    (σ : CubicPadicInt p c₀ c₁ ≃+* CubicPadicInt p c₀ c₁)
    (hbase : ∀ r : ℤ_[p], σ (CubicRing.ofBase r) = CubicRing.ofBase r)
    {a₁ a₂ b c u₀ : CubicPadicInt p c₀ c₁} {t tr₀ : ℤ_[p]}
    (ha₂ : CubicDvd 1 (a₂ - 1))
    (hsub : a₁ - a₂ = t • u₀)
    (ht : (p : ℤ_[p]) ∣ t)
    (htr : u₀ + σ u₀ + σ (σ u₀) = CubicRing.ofBase tr₀)
    (htr_unit : IsUnit tr₀)
    (hdet : cycDet σ (CubicRing.ofBase (p : ℤ_[p])) a₁ b c =
      cycDet σ (CubicRing.ofBase (p : ℤ_[p])) a₂ b c) :
    t = 0 := by
  have ha₁ : a₁ = a₂ + t • u₀ := by linear_combination hsub
  have hsmul : ∀ (r : ℤ_[p]) (x : CubicPadicInt p c₀ c₁), r • x = CubicRing.ofBase r * x :=
    fun _ _ ↦ rfl
  have hσ_smul : ∀ (r : ℤ_[p]) (x : CubicPadicInt p c₀ c₁), σ (r • x) = r • σ x := by
    intro r x
    rw [hsmul, hsmul, map_mul, hbase]
  -- Factor `cycDet a₁ b c - cycDet a₂ b c = t • F`.
  let F : CubicPadicInt p c₀ c₁ :=
    (u₀ * σ a₂ * σ (σ a₂) + a₂ * σ u₀ * σ (σ a₂) + a₂ * σ a₂ * σ (σ u₀)) +
    t • (u₀ * σ u₀ * σ (σ a₂) + u₀ * σ a₂ * σ (σ u₀) + a₂ * σ u₀ * σ (σ u₀)) +
    (t ^ 2) • (u₀ * σ u₀ * σ (σ u₀)) -
    CubicRing.ofBase (p : ℤ_[p]) *
      (u₀ * σ b * σ (σ c) + b * σ c * σ (σ u₀) + c * σ u₀ * σ (σ b))
  have hfactor : cycDet σ (CubicRing.ofBase (p : ℤ_[p])) a₁ b c -
      cycDet σ (CubicRing.ofBase (p : ℤ_[p])) a₂ b c = t • F := by
    have hpow2 : CubicRing.ofBase (c₀ := c₀) (c₁ := c₁) (t ^ 2) =
        CubicRing.ofBase t ^ 2 := by
      rw [sq, sq]; ext <;> simp [CubicRing.ofBase]
    rw [ha₁]
    simp only [cycDet, F, map_add, hsmul, map_mul, hbase, hpow2]
    ring
  have htF : t • F = 0 := by rw [← hfactor, hdet, sub_self]
  -- Show `F ≡ ofBase tr₀ (mod p)`, so `F.a₀` is a unit in `ℤ_[p]`.
  have hF_mod : CubicDvd 1 (F - CubicRing.ofBase tr₀) := by
    have hσa₂ : CubicDvd 1 (σ a₂ - 1) := by
      have := cubicDvd_map_of_fixes_base σ.toRingHom hbase ha₂
      simpa [map_sub, map_one] using this
    have hσ2a₂ : CubicDvd 1 (σ (σ a₂) - 1) := by
      have := cubicDvd_map_of_fixes_base σ.toRingHom hbase hσa₂
      simpa [map_sub, map_one] using this
    have h1 : CubicDvd 1 (u₀ * σ a₂ * σ (σ a₂) - u₀) := by
      have : u₀ * σ a₂ * σ (σ a₂) - u₀ =
          u₀ * (σ a₂ - 1) * σ (σ a₂) + u₀ * (σ (σ a₂) - 1) := by ring
      rw [this]
      exact cubicDvd_add
        (cubicDvd_mul_right (cubicDvd_mul_left u₀ hσa₂) _)
        (cubicDvd_mul_left u₀ hσ2a₂)
    have h2 : CubicDvd 1 (a₂ * σ u₀ * σ (σ a₂) - σ u₀) := by
      have : a₂ * σ u₀ * σ (σ a₂) - σ u₀ =
          (a₂ - 1) * (σ u₀ * σ (σ a₂)) + σ u₀ * (σ (σ a₂) - 1) := by ring
      rw [this]
      exact cubicDvd_add (cubicDvd_mul_right ha₂ _) (cubicDvd_mul_left _ hσ2a₂)
    have h3 : CubicDvd 1 (a₂ * σ a₂ * σ (σ u₀) - σ (σ u₀)) := by
      have : a₂ * σ a₂ * σ (σ u₀) - σ (σ u₀) =
          (a₂ - 1) * (σ a₂ * σ (σ u₀)) + (σ a₂ - 1) * σ (σ u₀) := by ring
      rw [this]
      exact cubicDvd_add (cubicDvd_mul_right ha₂ _) (cubicDvd_mul_right hσa₂ _)
    have hlin : CubicDvd 1
        ((u₀ * σ a₂ * σ (σ a₂) + a₂ * σ u₀ * σ (σ a₂) + a₂ * σ a₂ * σ (σ u₀)) -
          CubicRing.ofBase tr₀) := by
      rw [← htr]
      have : (u₀ * σ a₂ * σ (σ a₂) + a₂ * σ u₀ * σ (σ a₂) + a₂ * σ a₂ * σ (σ u₀)) -
          (u₀ + σ u₀ + σ (σ u₀)) =
          (u₀ * σ a₂ * σ (σ a₂) - u₀) + (a₂ * σ u₀ * σ (σ a₂) - σ u₀) +
          (a₂ * σ a₂ * σ (σ u₀) - σ (σ u₀)) := by ring
      rw [this]
      exact cubicDvd_add (cubicDvd_add h1 h2) h3
    obtain ⟨t', rfl⟩ := ht
    have hsmul1 : ∀ x : CubicPadicInt p c₀ c₁, CubicDvd 1 (((p : ℤ_[p]) * t') • x) := by
      intro x
      rw [cubicDvd_iff_exists_smul]
      exact ⟨t' • x, by rw [pow_one, mul_smul]⟩
    have hsmul2 : ∀ x : CubicPadicInt p c₀ c₁, CubicDvd 1 ((((p : ℤ_[p]) * t') ^ 2) • x) := by
      intro x
      rw [cubicDvd_iff_exists_smul]
      refine ⟨((p : ℤ_[p]) * t' ^ 2) • x, ?_⟩
      rw [pow_one, smul_smul]
      congr 1; ring
    have hp_term : ∀ x : CubicPadicInt p c₀ c₁,
        CubicDvd 1 (CubicRing.ofBase (p : ℤ_[p]) * x) := by
      intro x
      rw [cubicDvd_iff_exists_smul]
      exact ⟨x, by rw [pow_one]; rfl⟩
    have hdecomp : F - CubicRing.ofBase tr₀ =
        ((u₀ * σ a₂ * σ (σ a₂) + a₂ * σ u₀ * σ (σ a₂) + a₂ * σ a₂ * σ (σ u₀)) -
          CubicRing.ofBase tr₀) +
        ((p : ℤ_[p]) * t') • (u₀ * σ u₀ * σ (σ a₂) + u₀ * σ a₂ * σ (σ u₀) + a₂ * σ u₀ * σ (σ u₀)) +
        (((p : ℤ_[p]) * t') ^ 2) • (u₀ * σ u₀ * σ (σ u₀)) -
        CubicRing.ofBase (p : ℤ_[p]) *
          (u₀ * σ b * σ (σ c) + b * σ c * σ (σ u₀) + c * σ u₀ * σ (σ b)) := by
      simp only [F]; ring
    rw [hdecomp]
    exact cubicDvd_sub (cubicDvd_add (cubicDvd_add hlin (hsmul1 _)) (hsmul2 _)) (hp_term _)
  -- Since `p ∣ F.a₀ - tr₀`, `F.a₀` is a unit in `ℤ_[p]`, while `t * F.a₀ = 0`.
  obtain ⟨v, hv⟩ := hF_mod.1
  have hFa0 : F.a₀ = tr₀ + (p : ℤ_[p]) * v := by
    have hv' : F.a₀ - tr₀ = (p : ℤ_[p]) * v := by simpa [CubicRing.ofBase] using hv
    linear_combination hv'
  have hunit : IsUnit F.a₀ := by
    rw [hFa0]
    exact padicInt_isUnit_add_p_mul htr_unit v
  have ht0 : t * F.a₀ = 0 := by
    have := congrArg CubicRing.a₀ htF
    simpa using this
  exact hunit.mul_left_eq_zero.mp ht0

end CycMat

/-! ### Part 4: Automorphisms of `SL1D3GammaK` -/

section Automorphisms

variable {p : ℕ} [Fact p.Prime] {c₀ c₁ : ℤ_[p]}

/-- Entrywise application of a Frobenius lift `σ` defines an automorphism `τ₂` of
`SL1D3GammaK p c₀ c₁ σ k` of order dividing `3`. -/
noncomputable def tau2Aut (σ : CubicPadicInt p c₀ c₁ ≃+* CubicPadicInt p c₀ c₁)
    (hbase : ∀ r : ℤ_[p], σ (CubicRing.ofBase r) = CubicRing.ofBase r)
    (hσ3 : ∀ x, σ (σ (σ x)) = x) (k : ℕ) :
    MulAut (SL1D3GammaK p c₀ c₁ σ k) := by
  let σSL : Matrix.SpecialLinearGroup (Fin 3) (CubicPadicInt p c₀ c₁) →*
      Matrix.SpecialLinearGroup (Fin 3) (CubicPadicInt p c₀ c₁) :=
    Matrix.SpecialLinearGroup.map σ.toRingHom
  have hmem : ∀ A : SL1D3GammaK p c₀ c₁ σ k,
      σSL A.1 ∈ SL1D3GammaK p c₀ c₁ σ k := by
    intro A
    refine ⟨?_, ?_⟩
    · -- `Π * A.map σ = (A.map σ).map σ * Π`
      have hA : piMatrix (CubicRing.ofBase (p : ℤ_[p])) * A.1.1 =
          A.1.1.map σ * piMatrix (CubicRing.ofBase (p : ℤ_[p])) := A.2.1
      have hmap := congrArg (fun M ↦ M.map σ) hA
      have hpi : (piMatrix (CubicRing.ofBase (p : ℤ_[p]))).map σ =
          piMatrix (CubicRing.ofBase (p : ℤ_[p])) := by
        refine Matrix.ext fun i j ↦ ?_
        fin_cases i <;> fin_cases j <;> simp [piMatrix, map_zero, map_one, hbase]
      change piMatrix (CubicRing.ofBase (p : ℤ_[p])) * A.1.1.map σ =
        (A.1.1.map σ).map σ * piMatrix (CubicRing.ofBase (p : ℤ_[p]))
      simpa [Matrix.map_mul, hpi] using hmap
    · -- Congruence modulo `p^k`
      change Matrix.SpecialLinearGroup.map (cubicToZModPow p c₀ c₁ k) (σSL A.1) = 1
      apply Subtype.ext
      refine Matrix.ext fun i j ↦ ?_
      have hA : (Matrix.SpecialLinearGroup.map (cubicToZModPow p c₀ c₁ k) A.1).1 i j =
          (1 : Matrix (Fin 3) (Fin 3) _) i j := by
        have h := A.2.2
        change Matrix.SpecialLinearGroup.map (cubicToZModPow p c₀ c₁ k) A.1 = 1 at h
        rw [h]; rfl
      simp only [Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply,
        Matrix.map_apply, Matrix.SpecialLinearGroup.coe_one, σSL, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe] at hA ⊢
      have hsub : CubicDvd k (A.1.1 i j - (1 : Matrix (Fin 3) (Fin 3) _) i j) := by
        rw [cubicDvd_iff_toZModPow_eq_zero, map_sub, hA]
        by_cases hij : i = j
        · subst hij; simp
        · simp [Matrix.one_apply_ne hij]
      have hsub' := cubicDvd_map_of_fixes_base σ.toRingHom hbase hsub
      rw [cubicDvd_iff_toZModPow_eq_zero] at hsub'
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.one_apply_eq, map_sub, map_one, RingEquiv.toRingHom_eq_coe,
          RingHom.coe_coe] at hsub' ⊢
        exact sub_eq_zero.mp hsub'
      · simp only [Matrix.one_apply_ne hij, sub_zero, RingEquiv.toRingHom_eq_coe,
          RingHom.coe_coe] at hsub' ⊢
        exact hsub'
  let f : SL1D3GammaK p c₀ c₁ σ k →* SL1D3GammaK p c₀ c₁ σ k :=
    { toFun := fun A ↦ ⟨σSL A.1, hmem A⟩
      map_one' := Subtype.ext (map_one σSL)
      map_mul' := fun A B ↦ Subtype.ext (map_mul σSL A.1 B.1) }
  have hf3 : ∀ A, f (f (f A)) = A := by
    intro A
    apply Subtype.ext; apply Subtype.ext
    refine Matrix.ext fun i j ↦ ?_
    exact hσ3 (A.1.1 i j)
  exact
    { toFun := f
      invFun := fun A ↦ f (f A)
      left_inv := hf3
      right_inv := hf3
      map_mul' := f.map_mul }

theorem tau2Aut_apply_val (σ : CubicPadicInt p c₀ c₁ ≃+* CubicPadicInt p c₀ c₁)
    (hbase : ∀ r : ℤ_[p], σ (CubicRing.ofBase r) = CubicRing.ofBase r)
    (hσ3 : ∀ x, σ (σ (σ x)) = x) (k : ℕ) (A : SL1D3GammaK p c₀ c₁ σ k) :
    (tau2Aut σ hbase hσ3 k A).1.1 = A.1.1.map σ := rfl

theorem tau2Aut_pow_three (σ : CubicPadicInt p c₀ c₁ ≃+* CubicPadicInt p c₀ c₁)
    (hbase : ∀ r : ℤ_[p], σ (CubicRing.ofBase r) = CubicRing.ofBase r)
    (hσ3 : ∀ x, σ (σ (σ x)) = x) (k : ℕ) :
    (tau2Aut σ hbase hσ3 k) ^ 3 = 1 := by
  apply MulEquiv.ext; intro A
  apply Subtype.ext; apply Subtype.ext
  refine Matrix.ext fun i j ↦ ?_
  change σ (σ (σ (A.1.1 i j))) = A.1.1 i j
  exact hσ3 _

/-- The diagonal matrix `Ω(ω) = diag(ω, σ ω, σ² ω)` for `ω : R`. -/
def diagOmega {R : Type*} [CommRing R] (σ : R ≃+* R) (ω : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.diagonal ![ω, σ ω, σ (σ ω)]

theorem diagOmega_mul_inv {R : Type*} [CommRing R] (σ : R ≃+* R) (ω : Rˣ) :
    diagOmega σ (ω : R) * diagOmega σ (↑ω⁻¹ : R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagOmega, Matrix.mul_apply, Fin.sum_univ_three, ← map_mul]

theorem diagOmega_inv_mul {R : Type*} [CommRing R] (σ : R ≃+* R) (ω : Rˣ) :
    diagOmega σ (↑ω⁻¹ : R) * diagOmega σ (ω : R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagOmega, Matrix.mul_apply, Fin.sum_univ_three, ← map_mul]

theorem piMatrix_mul_diagOmega {R : Type*} [CommRing R] (σ : R ≃+* R) (π : R)
    (hσ3 : ∀ x, σ (σ (σ x)) = x) (ω : R) :
    piMatrix π * diagOmega σ ω = (diagOmega σ ω).map σ * piMatrix π := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [piMatrix, diagOmega, Matrix.mul_apply, Fin.sum_univ_three, map_zero, hσ3]
  ring

/-- Conjugation by `diag(ω, σ ω, σ² ω)` defines an automorphism `diagConjAut` of
`SL1D3GammaK p c₀ c₁ σ k` for any unit `ω : (CubicPadicInt p c₀ c₁)ˣ`. -/
noncomputable def diagConjAut (σ : CubicPadicInt p c₀ c₁ ≃+* CubicPadicInt p c₀ c₁)
    (hσ3 : ∀ x, σ (σ (σ x)) = x) (k : ℕ) (ω : (CubicPadicInt p c₀ c₁)ˣ) :
    MulAut (SL1D3GammaK p c₀ c₁ σ k) := by
  let Ω := diagOmega σ (ω : CubicPadicInt p c₀ c₁)
  let Ωi := diagOmega σ (↑ω⁻¹ : CubicPadicInt p c₀ c₁)
  have hΩΩi : Ω * Ωi = 1 := diagOmega_mul_inv σ ω
  have hΩiΩ : Ωi * Ω = 1 := diagOmega_inv_mul σ ω
  let conjSL (u v : (CubicPadicInt p c₀ c₁)ˣ) (huv : u * v = 1)
      (A : SL1D3GammaK p c₀ c₁ σ k) : SL1D3GammaK p c₀ c₁ σ k := by
    let U := diagOmega σ (u : CubicPadicInt p c₀ c₁)
    let V := diagOmega σ (v : CubicPadicInt p c₀ c₁)
    have hUV : U * V = 1 := by
      have hv : v = u⁻¹ := eq_inv_of_mul_eq_one_right huv
      subst hv; exact diagOmega_mul_inv σ u
    have hVU : V * U = 1 := by
      have hv : v = u⁻¹ := eq_inv_of_mul_eq_one_right huv
      subst hv; exact diagOmega_inv_mul σ u
    have hdet : (U * A.1.1 * V).det = 1 := by
      rw [Matrix.det_mul, Matrix.det_mul, A.1.2, mul_one, mul_comm, ← Matrix.det_mul, hVU,
        Matrix.det_one]
    refine ⟨⟨U * A.1.1 * V, hdet⟩, ?_, ?_⟩
    · change piMatrix (CubicRing.ofBase (p : ℤ_[p])) * (U * A.1.1 * V) =
        (U * A.1.1 * V).map σ * piMatrix (CubicRing.ofBase (p : ℤ_[p]))
      have hA : piMatrix (CubicRing.ofBase (p : ℤ_[p])) * A.1.1 =
          A.1.1.map σ * piMatrix (CubicRing.ofBase (p : ℤ_[p])) := A.2.1
      let PiM := piMatrix (CubicRing.ofBase (c₀ := c₀) (c₁ := c₁) (p : ℤ_[p]))
      calc PiM * (U * A.1.1 * V)
          = (PiM * U) * A.1.1 * V := by simp only [Matrix.mul_assoc]
        _ = (U.map σ * PiM) * A.1.1 * V := by rw [piMatrix_mul_diagOmega σ _ hσ3]
        _ = U.map σ * (PiM * A.1.1) * V := by simp only [Matrix.mul_assoc]
        _ = U.map σ * (A.1.1.map σ * PiM) * V := by rw [hA]
        _ = U.map σ * A.1.1.map σ * (PiM * V) := by simp only [Matrix.mul_assoc]
        _ = U.map σ * A.1.1.map σ * (V.map σ * PiM) := by rw [piMatrix_mul_diagOmega σ _ hσ3]
        _ = (U * A.1.1 * V).map σ * PiM := by
              simp only [Matrix.map_mul, Matrix.mul_assoc]
    · change Matrix.SpecialLinearGroup.map (cubicToZModPow p c₀ c₁ k) ⟨U * A.1.1 * V, hdet⟩ = 1
      have hA : (A.1.1).map (cubicToZModPow p c₀ c₁ k) = 1 := by
        have h := A.2.2
        change Matrix.SpecialLinearGroup.map (cubicToZModPow p c₀ c₁ k) A.1 = 1 at h
        exact congrArg Subtype.val h
      apply Subtype.ext
      change (U * A.1.1 * V).map (cubicToZModPow p c₀ c₁ k) = 1
      rw [Matrix.map_mul, Matrix.map_mul, hA, Matrix.mul_one, ← Matrix.map_mul, hUV,
        Matrix.map_one _ (map_zero _) (map_one _)]
  exact
    { toFun := conjSL ω ω⁻¹ (mul_inv_cancel ω)
      invFun := conjSL ω⁻¹ ω (inv_mul_cancel ω)
      left_inv := fun A ↦ by
        apply Subtype.ext; apply Subtype.ext
        change Ωi * (Ω * A.1.1 * Ωi) * Ω = A.1.1
        calc Ωi * (Ω * A.1.1 * Ωi) * Ω
            = (Ωi * Ω) * A.1.1 * (Ωi * Ω) := by simp only [Matrix.mul_assoc]
          _ = A.1.1 := by rw [hΩiΩ, Matrix.one_mul, Matrix.mul_one]
      right_inv := fun A ↦ by
        apply Subtype.ext; apply Subtype.ext
        change Ω * (Ωi * A.1.1 * Ω) * Ωi = A.1.1
        calc Ω * (Ωi * A.1.1 * Ω) * Ωi
            = (Ω * Ωi) * A.1.1 * (Ω * Ωi) := by simp only [Matrix.mul_assoc]
          _ = A.1.1 := by rw [hΩΩi, Matrix.one_mul, Matrix.mul_one]
      map_mul' := fun A B ↦ by
        apply Subtype.ext; apply Subtype.ext
        change Ω * (A.1.1 * B.1.1) * Ωi = (Ω * A.1.1 * Ωi) * (Ω * B.1.1 * Ωi)
        calc Ω * (A.1.1 * B.1.1) * Ωi
            = Ω * A.1.1 * (1 * B.1.1) * Ωi := by simp only [Matrix.one_mul, Matrix.mul_assoc]
          _ = Ω * A.1.1 * ((Ωi * Ω) * B.1.1) * Ωi := by rw [hΩiΩ]
          _ = (Ω * A.1.1 * Ωi) * (Ω * B.1.1 * Ωi) := by simp only [Matrix.mul_assoc] }

theorem diagConjAut_apply_val (σ : CubicPadicInt p c₀ c₁ ≃+* CubicPadicInt p c₀ c₁)
    (hσ3 : ∀ x, σ (σ (σ x)) = x) (k : ℕ) (ω : (CubicPadicInt p c₀ c₁)ˣ)
    (A : SL1D3GammaK p c₀ c₁ σ k) :
    (diagConjAut σ hσ3 k ω A).1.1 =
      diagOmega σ (ω : CubicPadicInt p c₀ c₁) * A.1.1 *
        diagOmega σ (↑ω⁻¹ : CubicPadicInt p c₀ c₁) := rfl

theorem diagConjAut_mul (σ : CubicPadicInt p c₀ c₁ ≃+* CubicPadicInt p c₀ c₁)
    (hσ3 : ∀ x, σ (σ (σ x)) = x) (k : ℕ) (ω₁ ω₂ : (CubicPadicInt p c₀ c₁)ˣ) :
    diagConjAut σ hσ3 k (ω₁ * ω₂) =
      diagConjAut σ hσ3 k ω₁ * diagConjAut σ hσ3 k ω₂ := by
  apply MulEquiv.ext; intro A
  apply Subtype.ext; apply Subtype.ext
  change diagOmega σ ((ω₁ * ω₂ : (CubicPadicInt p c₀ c₁)ˣ) : CubicPadicInt p c₀ c₁) * A.1.1 *
      diagOmega σ (↑(ω₁ * ω₂)⁻¹ : CubicPadicInt p c₀ c₁) =
    diagOmega σ (ω₁ : _) * (diagOmega σ (ω₂ : _) * A.1.1 * diagOmega σ (↑ω₂⁻¹ : _)) *
      diagOmega σ (↑ω₁⁻¹ : _)
  have hmul : ∀ u v : CubicPadicInt p c₀ c₁,
      diagOmega σ (u * v) = diagOmega σ u * diagOmega σ v := by
    intro u v; refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [diagOmega, Matrix.mul_apply, Fin.sum_univ_three, map_mul]
  rw [Units.val_mul, hmul, mul_inv_rev, Units.val_mul, hmul]
  simp only [Matrix.mul_assoc]

theorem diagConjAut_pow (σ : CubicPadicInt p c₀ c₁ ≃+* CubicPadicInt p c₀ c₁)
    (hσ3 : ∀ x, σ (σ (σ x)) = x) (k : ℕ) (ω : (CubicPadicInt p c₀ c₁)ˣ) (n : ℕ) :
    (diagConjAut σ hσ3 k ω) ^ n = diagConjAut σ hσ3 k (ω ^ n) := by
  induction n with
  | zero =>
    apply MulEquiv.ext; intro A
    apply Subtype.ext; apply Subtype.ext
    change A.1.1 = diagOmega σ 1 * A.1.1 * diagOmega σ 1
    have h1 : diagOmega σ (1 : CubicPadicInt p c₀ c₁) = 1 := by
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [diagOmega, map_one]
    rw [h1, Matrix.one_mul, Matrix.mul_one]
  | succ n ih =>
    rw [pow_succ, pow_succ, ih, diagConjAut_mul]

/-- Scalar units `ofBase u` act trivially by `diagConjAut`. -/
theorem diagConjAut_ofBase (σ : CubicPadicInt p c₀ c₁ ≃+* CubicPadicInt p c₀ c₁)
    (hbase : ∀ r : ℤ_[p], σ (CubicRing.ofBase r) = CubicRing.ofBase r)
    (hσ3 : ∀ x, σ (σ (σ x)) = x) (k : ℕ) (ω : (CubicPadicInt p c₀ c₁)ˣ)
    (r : ℤ_[p]) (hr : (ω : CubicPadicInt p c₀ c₁) = CubicRing.ofBase r) :
    diagConjAut σ hσ3 k ω = 1 := by
  apply MulEquiv.ext; intro A
  apply Subtype.ext; apply Subtype.ext
  change diagOmega σ (ω : _) * A.1.1 * diagOmega σ (↑ω⁻¹ : _) = A.1.1
  have hΩ : diagOmega σ (ω : CubicPadicInt p c₀ c₁) =
      (ω : CubicPadicInt p c₀ c₁) • (1 : Matrix (Fin 3) (Fin 3) _) := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [diagOmega, hr, hbase]
  have hΩi : diagOmega σ (↑ω⁻¹ : CubicPadicInt p c₀ c₁) =
      (↑ω⁻¹ : CubicPadicInt p c₀ c₁) • (1 : Matrix (Fin 3) (Fin 3) _) := by
    have hσinv : σ (↑ω⁻¹ : CubicPadicInt p c₀ c₁) = (↑ω⁻¹ : CubicPadicInt p c₀ c₁) := by
      have h1 : σ (ω : CubicPadicInt p c₀ c₁) = (ω : CubicPadicInt p c₀ c₁) := by rw [hr, hbase]
      have h2 := congrArg σ ω.mul_inv
      rw [map_mul, map_one, h1] at h2
      calc σ (↑ω⁻¹ : CubicPadicInt p c₀ c₁)
          = (↑ω⁻¹ : CubicPadicInt p c₀ c₁) * ((ω : CubicPadicInt p c₀ c₁) * σ (↑ω⁻¹)) := by
              rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = (↑ω⁻¹ : CubicPadicInt p c₀ c₁) := by rw [h2, mul_one]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [diagOmega, hσinv]
  rw [hΩ, hΩi, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
    Units.inv_mul, one_smul]

/-- Conjugation relation `τ₂ ∘ diagConjAut(ω) = diagConjAut(σ ω) ∘ τ₂`. -/
theorem tau2Aut_mul_diagConjAut (σ : CubicPadicInt p c₀ c₁ ≃+* CubicPadicInt p c₀ c₁)
    (hbase : ∀ r : ℤ_[p], σ (CubicRing.ofBase r) = CubicRing.ofBase r)
    (hσ3 : ∀ x, σ (σ (σ x)) = x) (k : ℕ) (ω : (CubicPadicInt p c₀ c₁)ˣ) :
    tau2Aut σ hbase hσ3 k * diagConjAut σ hσ3 k ω =
      diagConjAut σ hσ3 k (Units.map σ.toMonoidHom ω) * tau2Aut σ hbase hσ3 k := by
  apply MulEquiv.ext; intro A
  apply Subtype.ext; apply Subtype.ext
  change (diagOmega σ (ω : _) * A.1.1 * diagOmega σ (↑ω⁻¹ : _)).map σ =
    diagOmega σ (σ ω) * A.1.1.map σ * diagOmega σ (σ ↑ω⁻¹)
  have hmapΩ : ∀ x : CubicPadicInt p c₀ c₁, (diagOmega σ x).map σ = diagOmega σ (σ x) := by
    intro x; refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [diagOmega, map_zero]
  simp only [Matrix.map_mul, hmapΩ]

/-- Action of `diagConjAut ω` on `cycMat σ π a b c`. -/
theorem diagConjAut_cycMat {R : Type*} [CommRing R] (σ : R ≃+* R) (π : R)
    (hσ3 : ∀ x, σ (σ (σ x)) = x) (ω : Rˣ) (a b c : R) :
    diagOmega σ (ω : R) * cycMat σ π a b c * diagOmega σ (↑ω⁻¹ : R) =
      cycMat σ π a ((ω : R) * σ (↑ω⁻¹ : R) * b) ((ω : R) * σ (σ (↑ω⁻¹ : R)) * c) := by
  have h1 : (ω : R) * (↑ω⁻¹ : R) = 1 := ω.mul_inv
  have h2 : σ (ω : R) * σ (↑ω⁻¹ : R) = 1 := by rw [← map_mul, h1, map_one]
  have h3 : σ (σ (ω : R)) * σ (σ (↑ω⁻¹ : R)) = 1 := by rw [← map_mul, h2, map_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagOmega, cycMat, Matrix.mul_apply, Fin.sum_univ_three, map_mul, hσ3]
  · linear_combination a * h1
  · ring
  · ring
  · ring
  · linear_combination σ a * h2
  · ring
  · ring
  · ring
  · linear_combination σ (σ a) * h3

/-- If `τ₁ ^ N = 1`, `τ₂ ^ 3 = 1`, and `τ₂ * τ₁ = τ₁ ^ r * τ₂` in any group, then the subgroup
generated by `{τ₁, τ₂}` is finite (every element is `τ₁ ^ a * τ₂ ^ b` with `a < N`, `b < 3`). -/
theorem finite_closure_pair_of_semidirect {G : Type*} [Group G]
    (τ₁ τ₂ : G) {N r : ℕ} (hN : 0 < N)
    (h1 : τ₁ ^ N = 1) (h2 : τ₂ ^ 3 = 1) (hcomm : τ₂ * τ₁ = τ₁ ^ r * τ₂) :
    Finite (Subgroup.closure ({τ₁, τ₂} : Set G)) := by
  have hswap : ∀ (a : ℕ), τ₂ * τ₁ ^ a = τ₁ ^ (r * a) * τ₂ := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, hcomm, ← mul_assoc, ← pow_add, mul_add, mul_one]
  let S : Set G := Set.range fun p : Fin N × Fin 3 ↦ τ₁ ^ p.1.1 * τ₂ ^ p.2.1
  have hSfin : S.Finite := Set.finite_range _
  have hmod1 : ∀ k : ℕ, τ₁ ^ k = τ₁ ^ (k % N) := by
    intro k
    conv_lhs => rw [← Nat.div_add_mod k N]
    rw [pow_add, pow_mul, h1, one_pow, one_mul]
  have hmod2 : ∀ k : ℕ, τ₂ ^ k = τ₂ ^ (k % 3) := by
    intro k
    conv_lhs => rw [← Nat.div_add_mod k 3]
    rw [pow_add, pow_mul, h2, one_pow, one_mul]
  have hS_one : (1 : G) ∈ S := ⟨(⟨0, hN⟩, ⟨0, by omega⟩), by simp⟩
  have hS_mul : ∀ {x y : G}, x ∈ S → y ∈ S → x * y ∈ S := by
    rintro _ _ ⟨⟨a₁, b₁⟩, rfl⟩ ⟨⟨a₂, b₂⟩, rfl⟩
    -- Move `τ₂ ^ b₁` past `τ₁ ^ a₂` by induction on `b₁`.
    have hmove : ∀ (b a : ℕ), ∃ a' : ℕ, τ₂ ^ b * τ₁ ^ a = τ₁ ^ a' * τ₂ ^ b := by
      intro b
      induction b with
      | zero => intro a; exact ⟨a, by simp⟩
      | succ b ih =>
        intro a
        obtain ⟨a', ha'⟩ := ih (r * a)
        refine ⟨a', ?_⟩
        rw [pow_succ, mul_assoc, hswap, ← mul_assoc, ha', mul_assoc, ← pow_succ]
    obtain ⟨a', ha'⟩ := hmove b₁.1 a₂.1
    refine ⟨(⟨(a₁.1 + a') % N, Nat.mod_lt _ hN⟩, ⟨(b₁.1 + b₂.1) % 3, Nat.mod_lt _ (by omega)⟩), ?_⟩
    dsimp only
    rw [← hmod1, ← hmod2, pow_add, pow_add]
    calc τ₁ ^ a₁.1 * τ₁ ^ a' * (τ₂ ^ b₁.1 * τ₂ ^ b₂.1)
        = τ₁ ^ a₁.1 * (τ₁ ^ a' * τ₂ ^ b₁.1) * τ₂ ^ b₂.1 := by simp only [mul_assoc]
      _ = τ₁ ^ a₁.1 * (τ₂ ^ b₁.1 * τ₁ ^ a₂.1) * τ₂ ^ b₂.1 := by rw [ha']
      _ = τ₁ ^ a₁.1 * τ₂ ^ b₁.1 * (τ₁ ^ a₂.1 * τ₂ ^ b₂.1) := by simp only [mul_assoc]
  have hS_inv : ∀ {x : G}, x ∈ S → x⁻¹ ∈ S := by
    rintro _ ⟨⟨a, b⟩, rfl⟩
    have ha_inv : (τ₁ ^ a.1)⁻¹ = τ₁ ^ ((N - a.1 % N) % N) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_add, hmod1]
      have : (a.1 + (N - a.1 % N) % N) % N = 0 := by
        have hlt : a.1 < N := a.2
        rw [Nat.mod_eq_of_lt hlt, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          Nat.add_sub_of_le hlt.le, Nat.mod_self]
      rw [this, pow_zero]
    have hb_inv : (τ₂ ^ b.1)⁻¹ = τ₂ ^ ((3 - b.1 % 3) % 3) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_add, hmod2]
      have : (b.1 + (3 - b.1 % 3) % 3) % 3 = 0 := by
        have hlt : b.1 < 3 := b.2
        rw [Nat.mod_eq_of_lt hlt, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          Nat.add_sub_of_le hlt.le, Nat.mod_self]
      rw [this, pow_zero]
    rw [mul_inv_rev, ha_inv, hb_inv]
    have h2in : τ₂ ^ ((3 - b.1 % 3) % 3) ∈ S :=
      ⟨(⟨0, hN⟩, ⟨(3 - b.1 % 3) % 3, Nat.mod_lt _ (by omega)⟩), by simp⟩
    have h1in : τ₁ ^ ((N - a.1 % N) % N) ∈ S :=
      ⟨(⟨(N - a.1 % N) % N, Nat.mod_lt _ hN⟩, ⟨0, by omega⟩), by simp⟩
    exact hS_mul h2in h1in
  let K : Subgroup G :=
    { carrier := S
      one_mem' := hS_one
      mul_mem' := hS_mul
      inv_mem' := hS_inv }
  have hle : Subgroup.closure ({τ₁, τ₂} : Set G) ≤ K := by
    rw [Subgroup.closure_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact ⟨(⟨1 % N, Nat.mod_lt _ hN⟩, ⟨0, by omega⟩), by simp [← hmod1]⟩
    · exact ⟨(⟨0, hN⟩, ⟨1, by omega⟩), by simp⟩
  have hfinK : (K : Set G).Finite := hSfin
  exact Set.Finite.to_subtype (hfinK.subset hle)

end Automorphisms

end Collision.D3.Proof
end
