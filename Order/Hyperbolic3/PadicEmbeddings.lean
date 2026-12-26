module

public import Order.Hyperbolic3.Statement
public import Order.Hyperbolic3.CayleyHamilton
public import Order.Hyperbolic3.Weeks
public import Order.Hyperbolic3.M003
public import Order.Hyperbolic3.PadicTorsionFree
public import Mathlib.NumberTheory.Padics.Hensel

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# 5-adic embeddings of `WeeksGroup` and `M003Group`, torsion-freeness, and Craig–Linnell corollaries

This module constructs injective group homomorphisms
* `M003Group ↪ SL2PadicIwahori 5` (split at `5`, via the root `θ ≡ 2 (mod 5)` of
  `X⁴ - X³ - X² + X - 1` in `ℤ₅`), and
* `WeeksGroup ↪ SL1QuatPadicGamma1Five` (ramified at `5`, via the root `θ ≡ 2 (mod 5)` of
  `X³ - X - 1` in `ℤ₅`),

and immediately deduces:
* `m003Group_isMulTorsionFree` (Theorem 2c) and `sl2PadicIwahori_five_not_uniqueProds`
  (Corollary 3a);
* `weeksGroup_isMulTorsionFree` (Theorem 1c) and `sl1QuatPadicGamma1_five_not_uniqueProds`
  (Corollary 4a).
-/

@[expose] public section

namespace Collision.CraiLin.Proof

open Matrix Polynomial Subgroup

/-! ### Closed `ZMod 5` arithmetic facts -/

private lemma zmod5_m003_F2 : (2 : ZMod 5) ^ 4 - 2 ^ 3 - 2 ^ 2 + 2 - 1 = 0 := by decide
private lemma zmod5_m003_Fd2 : (4 : ZMod 5) * 2 ^ 3 - 3 * 2 ^ 2 - 2 * 2 + 1 ≠ 0 := by decide
private lemma zmod5_m003_u : ∀ r : ZMod 5, 1 + 17 * r = 0 → r = 2 := by decide
private lemma zmod5_m003_G4 :
    (2 : ZMod 5) * 4 ^ 2 + (-7 * 2 - 55 * 2 ^ 2 - 150 * 2 ^ 3 - 125 * 2 ^ 4) * 4 +
      (-1 - 10 * 2 - 30 * 2 ^ 2 - 25 * 2 ^ 3) = 0 := by decide
private lemma zmod5_m003_Gd4 :
    (2 : ZMod 5) * 2 * 4 + (-7 * 2 - 55 * 2 ^ 2 - 150 * 2 ^ 3 - 125 * 2 ^ 4) ≠ 0 := by decide
private lemma zmod5_four_ne : (4 : ZMod 5) ≠ 0 := by decide
private lemma zmod5_two_ne : (2 : ZMod 5) ≠ 0 := by decide
private lemma zmod5_two_sub_one : (2 : ZMod 5) - 1 = 1 := by decide
private lemma zmod5_m003_y : (1 : ZMod 5) + 2 * 2 - 2 ^ 3 = 2 := by decide
private lemma zmod5_weeks_F2 : (2 : ZMod 5) ^ 3 - 2 - 1 = 0 := by decide
private lemma zmod5_weeks_Fd2 : (3 : ZMod 5) * 2 ^ 2 - 1 ≠ 0 := by decide
private lemma zmod5_weeks_u :
    ∀ r : ZMod 5, 1 + 11 * r + 30 * r ^ 2 + 25 * r ^ 3 = 0 → r = 4 := by decide
private lemma zmod5_inv2 : ∀ r : ZMod 5, 2 * r = 1 → r = 3 := by decide
private lemma zmod5_two_mul_three : (2 : ZMod 5) * 3 = 1 := by decide
private lemma zmod5_a2_eq : (2 : ZMod 5) ^ 2 - 4 = 0 := by decide
private lemma zmod5_a2_d : (2 : ZMod 5) * 2 ≠ 0 := by decide
private lemma zmod5_b2 : (2 : ZMod 5) * 4 * (3 * 3) * 3 = 1 := by decide
private lemma zmod5_rhsB : ((1 : ZMod 5) ^ 2 - 2 ^ 2) * 3 = 1 := by decide

/-! ### Universal quaternion-algebra lift and reduced-trace injectivity -/

section QuatLift

/-- Lift a quaternion algebra `QuaternionAlgebra K c 0 d` along a ring homomorphism `ι : K →+* F`
into an `F`-algebra `A` via anti-commuting square roots `I, J ∈ A` of `ι c` and `ι d`. -/
noncomputable def quatLift {K F A : Type*} [CommRing K] [CommRing F] [Ring A] [Algebra F A]
    {c d : K} (ι : K →+* F) (I J : A)
    (hI : I * I = ι c • (1 : A)) (hJ : J * J = ι d • (1 : A)) (hIJ : I * J + J * I = 0) :
    QuaternionAlgebra K c 0 d →+* A where
  toFun q :=
    ι q.re • (1 : A) + ι q.imI • I + ι q.imJ • J + ι q.imK • (I * J)
  map_one' := by simp
  map_zero' := by simp
  map_add' p q := by
    simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add,
      QuaternionAlgebra.imK_add, map_add]
    module
  map_mul' p q := by
    have hJI : J * I = -(I * J) := eq_neg_of_add_eq_zero_right hIJ
    have hIIJ : I * (I * J) = ι c • J := by
      rw [← mul_assoc, hI, smul_mul_assoc, one_mul]
    have hIJI : (I * J) * I = -(ι c) • J := by
      rw [mul_assoc, hJI, mul_neg, ← mul_assoc, hI, smul_mul_assoc, one_mul, neg_smul]
    have hJIJ : J * (I * J) = -(ι d) • I := by
      rw [← mul_assoc, hJI, neg_mul, mul_assoc, hJ, mul_smul_comm, mul_one, neg_smul]
    have hIJJ : (I * J) * J = ι d • I := by
      rw [mul_assoc, hJ, mul_smul_comm, mul_one]
    have hIJIJ : (I * J) * (I * J) = -(ι c * ι d) • (1 : A) := by
      rw [mul_assoc, ← mul_assoc J I J, hJI, neg_mul, mul_assoc, hJ, mul_smul_comm, mul_one,
        mul_neg, mul_smul_comm, hI, smul_smul, neg_smul, mul_comm (ι d) (ι c)]
    rw [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
      QuaternionAlgebra.imK_mul]
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      hI, hJ, hJI, hIIJ, hIJI, hJIJ, hIJJ, hIJIJ, map_add, map_sub, map_mul,
      zero_mul, add_zero]
    module

/-- Injectivity of `quatLift` via any `F`-linear functional `tr : A →ₗ[F] F` vanishing on
`I`, `J`, `I * J` with `tr 1 ≠ 0` (the reduced trace). -/
lemma quatLift_injective {K F A : Type*} [Field K] [Field F] [Ring A] [Algebra F A]
    {c d : K} (hc : c ≠ 0) (hd : d ≠ 0) (ι : K →+* F)
    (I J : A) (hI : I * I = ι c • (1 : A)) (hJ : J * J = ι d • (1 : A))
    (hIJ : I * J + J * I = 0)
    (tr : A →ₗ[F] F) (htr1 : tr 1 ≠ 0)
    (htrI : tr I = 0) (htrJ : tr J = 0) (htrIJ : tr (I * J) = 0) :
    Function.Injective (quatLift ι I J hI hJ hIJ) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  have hJI : J * I = -(I * J) := eq_neg_of_add_eq_zero_right hIJ
  have hIJI : (I * J) * I = -(ι c) • J := by
    rw [mul_assoc, hJI, mul_neg, ← mul_assoc, hI, smul_mul_assoc, one_mul, neg_smul]
  have hIJJ : (I * J) * J = ι d • I := by
    rw [mul_assoc, hJ, mul_smul_comm, mul_one]
  have hIIJ : I * (I * J) = ι c • J := by
    rw [← mul_assoc, hI, smul_mul_assoc, one_mul]
  have hJIJ : J * (I * J) = -(ι d) • I := by
    rw [← mul_assoc, hJI, neg_mul, mul_assoc, hJ, mul_smul_comm, mul_one, neg_smul]
  have hIJIJ : (I * J) * (I * J) = -(ι c * ι d) • (1 : A) := by
    rw [mul_assoc, ← mul_assoc J I J, hJI, neg_mul, mul_assoc, hJ, mul_smul_comm, mul_one,
      mul_neg, mul_smul_comm, hI, smul_smul, neg_smul, mul_comm (ι d) (ι c)]
  have hιc : ι c ≠ 0 := by intro h; exact hc (ι.injective (h.trans (map_zero ι).symm))
  have hιd : ι d ≠ 0 := by intro h; exact hd (ι.injective (h.trans (map_zero ι).symm))
  have hq0 : q.re = 0 := by
    have h0 := congrArg tr hq
    simp only [quatLift, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, map_add, map_smul,
      map_zero, htrI, htrJ, htrIJ, smul_eq_mul, mul_zero, add_zero] at h0
    exact ι.injective (((mul_eq_zero.mp h0).resolve_right htr1).trans (map_zero ι).symm)
  have hq1 : q.imI = 0 := by
    have h1 := congrArg (fun x => tr (x * I)) hq
    simp only [quatLift, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, zero_mul, add_mul,
      smul_mul_assoc, one_mul, hI, hJI, hIJI, map_add, map_smul, map_neg, map_zero,
      htrI, htrJ, htrIJ, neg_zero, smul_eq_mul, mul_zero, zero_add, add_zero] at h1
    have hr : ι q.imI * ι c = 0 :=
      (mul_eq_zero.mp (by simpa [mul_assoc] using h1)).resolve_right htr1
    exact ι.injective (((mul_eq_zero.mp hr).resolve_right hιc).trans (map_zero ι).symm)
  have hq2 : q.imJ = 0 := by
    have h2 := congrArg (fun x => tr (x * J)) hq
    simp only [quatLift, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, zero_mul, add_mul,
      smul_mul_assoc, one_mul, hJ, hIJJ, map_add, map_smul, map_zero,
      htrI, htrJ, htrIJ, smul_eq_mul, mul_zero, add_zero, zero_add] at h2
    have hr : ι q.imJ * ι d = 0 :=
      (mul_eq_zero.mp (by simpa [mul_assoc] using h2)).resolve_right htr1
    exact ι.injective (((mul_eq_zero.mp hr).resolve_right hιd).trans (map_zero ι).symm)
  have hq3 : q.imK = 0 := by
    have h3 := congrArg (fun x => tr (x * (I * J))) hq
    simp only [quatLift, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, zero_mul, add_mul,
      smul_mul_assoc, one_mul, hIIJ, hJIJ, hIJIJ, map_add, map_smul, map_zero,
      htrI, htrJ, htrIJ, smul_eq_mul, mul_zero, zero_add] at h3
    have hr : ι q.imK * -(ι c * ι d) = 0 :=
      (mul_eq_zero.mp (by simpa [mul_assoc] using h3)).resolve_right htr1
    have hcd : -(ι c * ι d) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hιc hιd)
    exact ι.injective (((mul_eq_zero.mp hr).resolve_right hcd).trans (map_zero ι).symm)
  exact QuaternionAlgebra.ext hq0 hq1 hq2 hq3

/-- Pull back torsion-freeness along an injective group homomorphism. -/
lemma isMulTorsionFree_of_injective {G H : Type*} [Group G] [Group H]
    (φ : G →* H) (hφ : Function.Injective φ) (hH : IsMulTorsionFree H) :
    IsMulTorsionFree G := by
  refine ⟨fun n hn a b hcomm hab => ?_⟩
  apply hφ
  exact hH.eq_of_pow_eq_pow_of_commute hn (hcomm.map φ) (by rw [← map_pow, ← map_pow, hab])

private lemma mat2_traceless_anticomm {R : Type*} [CommRing R]
    (U V : Matrix (Fin 2) (Fin 2) R) (hU : U.trace = 0) (hV : V.trace = 0) :
    U * V + V * U = (U * V).trace • (1 : Matrix (Fin 2) (Fin 2) R) := by
  have hU' : U 1 1 = -U 0 0 := by
    have : U 0 0 + U 1 1 = 0 := by simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using hU
    linear_combination this
  have hV' : V 1 1 = -V 0 0 := by
    have : V 0 0 + V 1 1 = 0 := by simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using hV
    linear_combination this
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace, Matrix.diag, Fin.sum_univ_two, hU', hV'] <;> ring

private lemma mat2_ch_sq {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R)
    (hdet : M.det = 1) : M * M = M.trace • M - 1 := by
  rw [Matrix.det_fin_two] at hdet
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  · linear_combination -hdet
  · ring
  · ring
  · linear_combination -hdet

private lemma quat_pure_anticomm {R : Type*} [CommRing R] {c d : R}
    (U V : QuaternionAlgebra R c 0 d) (hU : U.re = 0) (hV : V.re = 0) :
    U * V + V * U = (2 * (U * V).re) • (1 : QuaternionAlgebra R c 0 d) := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [hU, hV] <;> ring

end QuatLift

/-! ### 5-adic Hensel helpers -/

section Padic5Emb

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

private lemma padic5_isUnit_of_toZMod_ne_zero {x : ℤ_[5]} (h : PadicInt.toZMod x ≠ 0) :
    IsUnit x := by
  rw [PadicInt.isUnit_iff]
  exact (toZMod_ne_zero_iff_norm_eq_one x).mp h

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

private lemma zmod5_five : PadicInt.toZMod (5 : ℤ_[5]) = 0 := by
  have h : (5 : ℤ_[5]) = ((5 : ℕ) : ℤ_[5]) := by norm_num
  rw [h, map_natCast]
  exact ZMod.natCast_self 5

/-! ### Part 1: Injective embedding `M003Group ↪ SL2PadicIwahori 5` -/

private lemma exists_m003_padic_mats :
    ∃ (θ : ℤ_[5]) (A B : SL2PadicIwahori 5),
      θ ^ 4 - θ ^ 3 - θ ^ 2 + θ - 1 = 0 ∧
      A.1.1.trace = θ ∧
      B.1.1.trace = 1 + 2 * θ - θ ^ 3 ∧
      (A.1.1 * B.1.1).trace = -1 + θ + θ ^ 2 - θ ^ 3 := by
  let F : Polynomial ℤ_[5] := X ^ 4 - X ^ 3 - X ^ 2 + X - 1
  have hFderiv : F.derivative = 4 * X ^ 3 - 3 * X ^ 2 - 2 * X + 1 := by
    simp [F, derivative_sub, derivative_add, derivative_pow, derivative_X, derivative_one,
      Polynomial.C_ofNat]
  have hF2 : PadicInt.toZMod (F.aeval (2 : ℤ_[5])) = 0 := by
    simp only [F, map_sub, map_add, map_pow, aeval_X, map_one, map_ofNat]
    exact zmod5_m003_F2
  have hFd2 : PadicInt.toZMod (F.derivative.aeval (2 : ℤ_[5])) ≠ 0 := by
    rw [hFderiv]
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_one, map_ofNat]
    exact zmod5_m003_Fd2
  obtain ⟨θ, hθ_eval, hθ_dist⟩ := padic_hensel_simple F 2 hF2 hFd2
  have hθ_eq : θ ^ 4 - θ ^ 3 - θ ^ 2 + θ - 1 = 0 := by simpa [F] using hθ_eval
  obtain ⟨u, hu⟩ := (PadicInt.norm_lt_one_iff_dvd (θ - 2)).mp hθ_dist
  have hθ_u : θ = 2 + 5 * u := by
    have : θ - 2 = 5 * u := by simpa using hu
    linear_combination this
  have hθ5 : PadicInt.toZMod θ = 2 := by
    rw [hθ_u, map_add, map_mul, zmod5_five, zero_mul, add_zero, map_ofNat]
  have hu5 : PadicInt.toZMod u = 2 := by
    have h5z : (5 : ℤ_[5]) * (1 + 17 * u + 5 * (17 * u ^ 2 + 35 * u ^ 3 + 25 * u ^ 4)) = 0 := by
      have hexp :
          (2 + 5 * u) ^ 4 - (2 + 5 * u) ^ 3 - (2 + 5 * u) ^ 2 + (2 + 5 * u) - 1 =
            5 * (1 + 17 * u + 5 * (17 * u ^ 2 + 35 * u ^ 3 + 25 * u ^ 4)) := by ring
      rw [← hexp, ← hθ_u]
      exact hθ_eq
    have h5ne : (5 : ℤ_[5]) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
    have h0 : 1 + 17 * u + 5 * (17 * u ^ 2 + 35 * u ^ 3 + 25 * u ^ 4) = 0 :=
      mul_left_cancel₀ h5ne (h5z.trans (mul_zero _).symm)
    have hm := congrArg PadicInt.toZMod h0
    have h50 : (5 : ZMod 5) = 0 := rfl
    simp only [map_add, map_mul, map_one, map_ofNat, map_zero, h50, zero_mul, add_zero] at hm
    exact zmod5_m003_u (PadicInt.toZMod u) hm
  let A5 : ℤ_[5] := u
  let B5 : ℤ_[5] := -7 * u - 55 * u ^ 2 - 150 * u ^ 3 - 125 * u ^ 4
  let C5 : ℤ_[5] := -1 - 10 * u - 30 * u ^ 2 - 25 * u ^ 3
  let G : Polynomial ℤ_[5] := C A5 * X ^ 2 + C B5 * X + C C5
  have hGderiv : G.derivative = C (2 * A5) * X + C B5 := by
    simp [G, derivative_add, derivative_mul, derivative_C, derivative_pow, derivative_X,
      Polynomial.C_ofNat]
    ring
  have hG4 : PadicInt.toZMod (G.aeval (4 : ℤ_[5])) = 0 := by
    have hGeval : G.aeval (4 : ℤ_[5]) = A5 * 4 ^ 2 + B5 * 4 + C5 := by simp [G]
    rw [hGeval]
    dsimp [A5, B5, C5]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, hu5]
    exact zmod5_m003_G4
  have hGd4 : PadicInt.toZMod (G.derivative.aeval (4 : ℤ_[5])) ≠ 0 := by
    have hGdeval : G.derivative.aeval (4 : ℤ_[5]) = 2 * A5 * 4 + B5 := by
      rw [hGderiv]; simp
    rw [hGdeval]
    dsimp [A5, B5]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hu5]
    exact zmod5_m003_Gd4
  obtain ⟨q, hq_eval, hq_dist⟩ := padic_hensel_simple G 4 hG4 hGd4
  have hq_eq : A5 * q ^ 2 + B5 * q + C5 = 0 := by simpa [G] using hq_eval
  have hq_trace :
      (θ - 2) * q ^ 2 +
        (1 + (θ - 1) * (1 + 2 * θ - θ ^ 3 - 1) - (-1 + θ + θ ^ 2 - θ ^ 3)) * q +
        (1 + 2 * θ - θ ^ 3 - 2) = 0 := by
    rw [hθ_u]
    linear_combination 5 * hq_eq
  obtain ⟨s, hs⟩ := (PadicInt.norm_lt_one_iff_dvd (q - 4)).mp hq_dist
  have hq5 : PadicInt.toZMod q = 4 := by
    have hq_s : q = 4 + 5 * s := by
      have : q - 4 = 5 * s := by simpa using hs
      linear_combination this
    rw [hq_s, map_add, map_mul, zmod5_five, zero_mul, add_zero, map_ofNat]
  obtain ⟨qu, rfl⟩ := padic5_isUnit_of_toZMod_ne_zero (by rw [hq5]; exact zmod5_four_ne)
  let qi : ℤ_[5] := (qu⁻¹ : ℤ_[5]ˣ)
  have hqqi : (qu : ℤ_[5]) * qi = 1 := qu.mul_inv
  let y : ℤ_[5] := 1 + 2 * θ - θ ^ 3
  let matA : Matrix.SpecialLinearGroup (Fin 2) ℤ_[5] :=
    ⟨!![1, 1; θ - 2, θ - 1], by rw [Matrix.det_fin_two]; simp; ring⟩
  let matB : Matrix.SpecialLinearGroup (Fin 2) ℤ_[5] :=
    ⟨!![1, (qu : ℤ_[5]); (y - 2) * qi, y - 1], by
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      linear_combination -(y - 2) * hqqi⟩
  have hA_mem : matA ∈ SL2PadicIwahori 5 := by
    refine ⟨?_, ?_, ?_⟩
    · change PadicInt.toZMod (matA.1 0 0) = 1
      simp [matA]
    · change PadicInt.toZMod (matA.1 1 0) = 0
      simp [matA, hθ5, map_ofNat]
    · change PadicInt.toZMod (matA.1 1 1) = 1
      simp only [matA, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
        Matrix.cons_val_fin_one, map_sub, hθ5, map_one]
      exact zmod5_two_sub_one
  have hB_mem : matB ∈ SL2PadicIwahori 5 := by
    have hy5 : PadicInt.toZMod y = 2 := by
      dsimp [y]
      simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, hθ5]
      exact zmod5_m003_y
    refine ⟨?_, ?_, ?_⟩
    · change PadicInt.toZMod (matB.1 0 0) = 1
      simp [matB]
    · change PadicInt.toZMod (matB.1 1 0) = 0
      simp [matB, hy5, map_ofNat]
    · change PadicInt.toZMod (matB.1 1 1) = 1
      simp only [matB, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
        Matrix.cons_val_fin_one, map_sub, hy5, map_one]
      exact zmod5_two_sub_one
  refine ⟨θ, ⟨matA, hA_mem⟩, ⟨matB, hB_mem⟩, hθ_eq, ?_, ?_, ?_⟩
  · simp [matA, Matrix.trace, Matrix.diag]
  · simp [matB, Matrix.trace, Matrix.diag, y]
  · simp only [matA, matB, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linear_combination qi * hq_trace -
      (1 + (θ - 1) * (y - 1) - (-1 + θ + θ ^ 2 - θ ^ 3) + (θ - 2) * (qu : ℤ_[5])) * hqqi

/-- Injective group homomorphism `M003Group →* SL2PadicIwahori 5`. -/
theorem m003Group_embed_iwahori :
    ∃ φ : M003Group →* SL2PadicIwahori 5, Function.Injective φ := by
  obtain ⟨θ, A₅, B₅, hθ, htrA₅, htrB₅, htrAB₅⟩ := exists_m003_padic_mats
  let emb : ℤ_[5] →+* ℚ_[5] := algebraMap ℤ_[5] ℚ_[5]
  have hemb_inj : Function.Injective emb := Subtype.val_injective
  have hθQ : (emb θ) ^ 4 - (emb θ) ^ 3 - (emb θ) ^ 2 + emb θ - 1 = 0 := by
    have := congrArg emb hθ
    simpa [map_sub, map_add, map_pow, map_one, map_zero] using this
  let ι : M003Field →+* ℚ_[5] :=
    AdjoinRoot.lift (algebraMap ℚ ℚ_[5]) (emb θ) (by
      simp only [m003Poly, eval₂_sub, eval₂_add, eval₂_pow, eval₂_X, eval₂_one]
      exact hθQ)
  have hιθ : ι m003Theta = emb θ := AdjoinRoot.lift_root _
  let A : Matrix (Fin 2) (Fin 2) ℚ_[5] := A₅.1.1.map emb
  let B : Matrix (Fin 2) (Fin 2) ℚ_[5] := B₅.1.1.map emb
  have hdetA : A.det = 1 := by
    have h := congrArg emb A₅.1.2
    rw [Matrix.det_fin_two] at h ⊢
    simpa [A, map_sub, map_mul, map_one] using h
  have hdetB : B.det = 1 := by
    have h := congrArg emb B₅.1.2
    rw [Matrix.det_fin_two] at h ⊢
    simpa [B, map_sub, map_mul, map_one] using h
  have htrA : A.trace = ι m003Theta := by
    have h := congrArg emb htrA₅
    simpa [A, hιθ, Matrix.trace, Matrix.diag, Fin.sum_univ_two] using h
  have htrB : B.trace = ι (1 + 2 * m003Theta - m003Theta ^ 3) := by
    have h := congrArg emb htrB₅
    simpa [B, hιθ, Matrix.trace, Matrix.diag, Fin.sum_univ_two, map_ofNat] using h
  have htrAB : (A * B).trace = ι (-1 + m003Theta + m003Theta ^ 2 - m003Theta ^ 3) := by
    have hmap : A * B = (A₅.1.1 * B₅.1.1).map emb := by
      ext i j; simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
    have h := congrArg emb htrAB₅
    simpa [hmap, hιθ, Matrix.trace, Matrix.diag, Fin.sum_univ_two, map_ofNat] using h
  have hb2_ne : m003BVal.imJ ≠ 0 := by
    intro h
    have hnum : (-24 + 2 * m003Theta - 8 * m003Theta ^ 2 - 3 * m003Theta ^ 3 : M003Field) = 0 := by
      have h85 : (85 : M003Field) ≠ 0 := by norm_num
      exact (div_eq_zero_iff.mp h).resolve_right h85
    have hev : MPoly.eval m003Theta ⟨-24, 2, -8, -3⟩ = MPoly.eval m003Theta MPoly.zero := by
      simp only [MPoly.eval, MPoly.zero, Int.cast_neg, Int.cast_ofNat, Int.cast_zero,
        zero_mul, add_zero]
      linear_combination hnum
    exact (by decide : (⟨-24, 2, -8, -3⟩ : MPoly) ≠ MPoly.zero) (MPoly.eval_m003Theta_injective hev)
  have hιb2_ne : ι m003BVal.imJ ≠ 0 :=
    fun h => hb2_ne (ι.injective (h.trans (map_zero ι).symm))
  have hc_ne : m003C ≠ 0 := by
    intro h
    unfold m003C at h
    have hev : MPoly.eval m003Theta ⟨-4, 0, 1, 0⟩ = MPoly.eval m003Theta MPoly.zero := by
      simp only [MPoly.eval, MPoly.zero, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one,
        zero_mul, one_mul, add_zero]
      linear_combination h
    exact (by decide : (⟨-4, 0, 1, 0⟩ : MPoly) ≠ MPoly.zero) (MPoly.eval_m003Theta_injective hev)
  have hdelta_ne : m003Delta ≠ 0 := by
    intro h
    unfold m003Delta at h
    have hev : MPoly.eval m003Theta ⟨-4, 7, 3, -4⟩ = MPoly.eval m003Theta MPoly.zero := by
      simp only [MPoly.eval, MPoly.zero, Int.cast_neg, Int.cast_ofNat, Int.cast_zero,
        zero_mul, add_zero]
      linear_combination h
    exact (by decide : (⟨-4, 7, 3, -4⟩ : MPoly) ≠ MPoly.zero) (MPoly.eval_m003Theta_injective hev)
  have hd_ne : m003D ≠ 0 := by
    unfold m003D
    exact neg_ne_zero.mpr (mul_ne_zero hc_ne hdelta_ne)
  let Im : Matrix (Fin 2) (Fin 2) ℚ_[5] := (2 : ℚ_[5]) • A - (ι m003Theta) • 1
  let Jm : Matrix (Fin 2) (Fin 2) ℚ_[5] :=
    (ι m003BVal.imJ)⁻¹ • (B - (ι m003BVal.re) • 1 - (ι m003BVal.imI) • Im)
  have htr1 : (1 : Matrix (Fin 2) (Fin 2) ℚ_[5]).trace = 2 := by
    simp [Matrix.trace, Matrix.diag]
  have htrIm : Im.trace = 0 := by
    dsimp [Im]
    simp only [Matrix.trace_sub, Matrix.trace_smul, htrA, htr1, smul_eq_mul]
    ring
  have hb0_eq : 2 * m003BVal.re = 1 + 2 * m003Theta - m003Theta ^ 3 := by
    simp [m003BVal]; ring
  have hιb0 : 2 * ι m003BVal.re = ι (1 + 2 * m003Theta - m003Theta ^ 3) := by
    have := congrArg ι hb0_eq
    simpa [map_mul, map_ofNat] using this
  have htrJm : Jm.trace = 0 := by
    dsimp [Jm]
    simp only [Matrix.trace_smul, Matrix.trace_sub, htrB, htr1, htrIm, smul_eq_mul, mul_zero,
      sub_zero]
    linear_combination -(ι m003BVal.imJ)⁻¹ * hιb0
  have hImSq : Im * Im = (ι m003C) • (1 : Matrix (Fin 2) (Fin 2) ℚ_[5]) := by
    dsimp [Im]
    have hAsq : A * A = (ι m003Theta) • A - 1 := htrA ▸ mat2_ch_sq A hdetA
    have hιc : ι m003C = (ι m003Theta) ^ 2 - 4 := by
      simp [m003C, map_sub, map_pow, map_ofNat]
    rw [hιc]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hAsq]
    module
  have htrImJm : (Im * Jm).trace = 0 := by
    dsimp [Jm]
    have hmul : Im * ((ι m003BVal.imJ)⁻¹ • (B - (ι m003BVal.re) • 1 - (ι m003BVal.imI) • Im)) =
        (ι m003BVal.imJ)⁻¹ • (Im * B - (ι m003BVal.re) • Im - (ι m003BVal.imI) • (Im * Im)) := by
      simp only [mul_smul_comm, mul_sub, mul_one]
    rw [hmul, hImSq]
    have htrImB : (Im * B).trace = 2 * (A * B).trace - ι m003Theta * B.trace := by
      dsimp [Im]
      simp only [sub_mul, smul_mul_assoc, one_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    simp only [Matrix.trace_smul, Matrix.trace_sub, htrImB, htrIm, htr1, htrAB, htrB,
      smul_eq_mul, mul_zero, sub_zero]
    have htr_id : 2 * (-1 + m003Theta + m003Theta ^ 2 - m003Theta ^ 3) -
        m003Theta * (1 + 2 * m003Theta - m003Theta ^ 3) -
        m003BVal.imI * (m003C * 2) = 0 := by
      have h0 : m003Theta ^ 4 - m003Theta ^ 3 - m003Theta ^ 2 + m003Theta - 1 = 0 := by
        linear_combination m003Theta_pow4
      simp only [m003BVal, m003C]
      linear_combination (-7 / 17 * m003Theta + 14 / 17) * h0
    have hιid := congrArg ι htr_id
    simp only [map_sub, map_add, map_mul, map_pow, map_neg, map_one, map_ofNat, map_zero] at hιid
    simp only [map_sub, map_add, map_mul, map_pow, map_neg, map_one, map_ofNat]
    linear_combination (ι m003BVal.imJ)⁻¹ * hιid
  have hImJm : Im * Jm + Jm * Im = 0 := by
    rw [mat2_traceless_anticomm Im Jm htrIm htrJm, htrImJm, zero_smul]
  have hJmSq : Jm * Jm = (ι m003D) • (1 : Matrix (Fin 2) (Fin 2) ℚ_[5]) := by
    have h2 : Jm * Jm + Jm * Jm = (Jm * Jm).trace • (1 : Matrix (Fin 2) (Fin 2) ℚ_[5]) :=
      mat2_traceless_anticomm Jm Jm htrJm htrJm
    have hB_eq : B = (ι m003BVal.re) • 1 + (ι m003BVal.imI) • Im + (ι m003BVal.imJ) • Jm := by
      dsimp [Jm]
      rw [smul_smul, mul_inv_cancel₀ hιb2_ne, one_smul]
      abel
    have hBsq_tr : (B * B).trace = 4 * (ι m003BVal.re) ^ 2 - 2 := by
      have hBsq : B * B = B.trace • B - 1 := mat2_ch_sq B hdetB
      have hBtr : B.trace = 2 * ι m003BVal.re := htrB.trans hιb0.symm
      rw [hBsq, Matrix.trace_sub, Matrix.trace_smul, hBtr, htr1, smul_eq_mul]
      ring
    have hBsq_exp : (B * B).trace =
        2 * (ι m003BVal.re) ^ 2 + 2 * (ι m003BVal.imI) ^ 2 * ι m003C +
          (ι m003BVal.imJ) ^ 2 * (Jm * Jm).trace := by
      have hmul : B * B =
          ((ι m003BVal.re) ^ 2 + (ι m003BVal.imI) ^ 2 * ι m003C) • 1 +
          (2 * ι m003BVal.re * ι m003BVal.imI) • Im +
          (2 * ι m003BVal.re * ι m003BVal.imJ) • Jm +
          (ι m003BVal.imI * ι m003BVal.imJ) • (Im * Jm + Jm * Im) +
          (ι m003BVal.imJ) ^ 2 • (Jm * Jm) := by
        conv_lhs => rw [hB_eq]
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hImSq]
        module
      rw [hmul, hImJm, smul_zero, add_zero]
      simp only [Matrix.trace_add, Matrix.trace_smul, htr1, htrIm, htrJm, smul_eq_mul,
        mul_zero, add_zero]
      ring
    have hnorm : (ι m003BVal.re) ^ 2 - ι m003C * (ι m003BVal.imI) ^ 2 -
        ι m003D * (ι m003BVal.imJ) ^ 2 = 1 := by
      have h := congrArg ι m003BVal_norm_eq_one
      simpa only [m003BVal, map_sub, map_pow, map_mul, map_one] using h
    have htrJmSq : (Jm * Jm).trace = 2 * ι m003D := by
      have hmul_eq : (ι m003BVal.imJ) ^ 2 * ((Jm * Jm).trace - 2 * ι m003D) = 0 := by
        linear_combination hBsq_tr - hBsq_exp + 2 * hnorm
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul_eq).resolve_left (pow_ne_zero 2 hιb2_ne))
    rw [htrJmSq] at h2
    have h2' : (2 : ℚ_[5]) • (Jm * Jm) =
        (2 : ℚ_[5]) • ((ι m003D) • (1 : Matrix (Fin 2) (Fin 2) ℚ_[5])) := by
      rw [two_smul, h2, smul_smul]
    exact smul_right_injective (Matrix (Fin 2) (Fin 2) ℚ_[5]) (by norm_num : (2 : ℚ_[5]) ≠ 0) h2'
  let Ψ : M003Quat →+* Matrix (Fin 2) (Fin 2) ℚ_[5] :=
    quatLift ι Im Jm hImSq hJmSq hImJm
  have hΨ_inj : Function.Injective Ψ :=
    quatLift_injective hc_ne hd_ne ι Im Jm hImSq hJmSq hImJm
      (Matrix.traceLinearMap (Fin 2) ℚ_[5] ℚ_[5])
      (by simp [Matrix.traceLinearMap_apply])
      htrIm htrJm htrImJm
  have hΨA : Ψ m003AVal = A := by
    simp only [Ψ, quatLift, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, m003AVal, map_zero,
      zero_smul, add_zero, Im, map_div₀, map_one, map_ofNat]
    have h2 : (2 : ℚ_[5]) ≠ 0 := by norm_num
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hΨB : Ψ m003BVal = B := by
    simp only [Ψ, quatLift, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, m003BVal, map_zero,
      zero_smul, add_zero, Jm]
    change ι m003BVal.re • (1 : Matrix (Fin 2) (Fin 2) ℚ_[5]) +
      ι m003BVal.imI • Im +
      ι m003BVal.imJ • ((ι m003BVal.imJ)⁻¹ • (B - ι m003BVal.re • 1 - ι m003BVal.imI • Im)) = B
    rw [smul_smul, mul_inv_cancel₀ hιb2_ne, one_smul]
    abel
  let Φ : M003Quatˣ →* (Matrix (Fin 2) (Fin 2) ℚ_[5])ˣ := Units.map Ψ.toMonoidHom
  have hΦ_inj : Function.Injective Φ := fun u v h =>
    Units.ext (hΨ_inj (congrArg Units.val h))
  let toUnit : Matrix.SpecialLinearGroup (Fin 2) ℚ_[5] →* (Matrix (Fin 2) (Fin 2) ℚ_[5])ˣ :=
    { toFun := fun M => ⟨M.1, (M⁻¹).1, congrArg Subtype.val (mul_inv_cancel M),
        congrArg Subtype.val (inv_mul_cancel M)⟩
      map_one' := Units.ext rfl
      map_mul' := fun _ _ => Units.ext rfl }
  let inc : SL2PadicIwahori 5 →* (Matrix (Fin 2) (Fin 2) ℚ_[5])ˣ :=
    (toUnit.comp (Matrix.SpecialLinearGroup.map emb)).comp (SL2PadicIwahori 5).subtype
  have hinc_inj : Function.Injective inc := by
    intro x y hxy
    have hm : x.1.1.map emb = y.1.1.map emb := congrArg Units.val hxy
    refine Subtype.ext (Subtype.ext (Matrix.ext fun i j => hemb_inj ?_))
    exact congrFun (congrFun hm i) j
  have hΦA : Φ m003GenA = inc A₅ := Units.ext hΨA
  have hΦB : Φ m003GenB = inc B₅ := Units.ext hΨB
  have hle : M003Group ≤ inc.range.comap Φ := by
    rw [M003Group, Subgroup.closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨A₅, hΦA.symm⟩
    · exact ⟨B₅, hΦB.symm⟩
  let e : SL2PadicIwahori 5 ≃* inc.range :=
    MulEquiv.ofBijective inc.rangeRestrict
      ⟨fun x y h => hinc_inj (congrArg Subtype.val h), inc.rangeRestrict_surjective⟩
  let φ : M003Group →* SL2PadicIwahori 5 :=
    e.symm.toMonoidHom.comp
      { toFun := fun g => ⟨Φ g.1, hle g.2⟩
        map_one' := Subtype.ext (map_one Φ)
        map_mul' := fun g₁ g₂ => Subtype.ext (map_mul Φ g₁.1 g₂.1) }
  refine ⟨φ, fun g₁ g₂ hg => ?_⟩
  have h1 : (⟨Φ g₁.1, hle g₁.2⟩ : inc.range) = ⟨Φ g₂.1, hle g₂.2⟩ := e.symm.injective hg
  exact Subtype.ext (hΦ_inj (congrArg Subtype.val h1))

/-- **Corollary 3a (Failure of the saturable analogue of Craig–Linnell, split form).** -/
theorem sl2PadicIwahori_five_not_uniqueProds :
    ¬ UniqueProds (SL2PadicIwahori 5) := by
  obtain ⟨φ, hφ⟩ := m003Group_embed_iwahori
  exact not_uniqueProds_of_injective φ hφ m003Group_not_uniqueProds

/-! ### Part 2: Injective embedding `WeeksGroup ↪ SL1QuatPadicGamma1Five` -/

private lemma exists_weeks_padic_quats :
    ∃ (θ : ℤ_[5]) (A B : SL1QuatPadicGamma1Five),
      θ ^ 3 - θ - 1 = 0 ∧
      2 * A.1.val.re = θ ∧
      2 * B.1.val.re = θ ∧
      2 * (A.1.val * B.1.val).re = θ ^ 2 - θ := by
  let F : Polynomial ℤ_[5] := X ^ 3 - X - 1
  have hFderiv : F.derivative = 3 * X ^ 2 - 1 := by
    simp [F, derivative_sub, derivative_pow, derivative_X, derivative_one, Polynomial.C_ofNat]
  have hF2 : PadicInt.toZMod (F.aeval (2 : ℤ_[5])) = 0 := by
    simp only [F, map_sub, map_pow, aeval_X, map_one, map_ofNat]
    exact zmod5_weeks_F2
  have hFd2 : PadicInt.toZMod (F.derivative.aeval (2 : ℤ_[5])) ≠ 0 := by
    rw [hFderiv]
    simp only [map_sub, map_mul, map_pow, aeval_X, map_one, map_ofNat]
    exact zmod5_weeks_Fd2
  obtain ⟨θ, hθ_eval, hθ_dist⟩ := padic_hensel_simple F 2 hF2 hFd2
  have hθ_eq : θ ^ 3 - θ - 1 = 0 := by simpa [F] using hθ_eval
  obtain ⟨u, hu⟩ := (PadicInt.norm_lt_one_iff_dvd (θ - 2)).mp hθ_dist
  have hθ_u : θ = 2 + 5 * u := by
    have : θ - 2 = 5 * u := by simpa using hu
    linear_combination this
  have hθ5 : PadicInt.toZMod θ = 2 := by
    rw [hθ_u, map_add, map_mul, zmod5_five, zero_mul, add_zero, map_ofNat]
  have hu5 : PadicInt.toZMod u = 4 := by
    have h5z : (5 : ℤ_[5]) * (1 + 11 * u + 30 * u ^ 2 + 25 * u ^ 3) = 0 := by
      have hexp : (2 + 5 * u) ^ 3 - (2 + 5 * u) - 1 =
          5 * (1 + 11 * u + 30 * u ^ 2 + 25 * u ^ 3) := by ring
      rw [← hexp, ← hθ_u]
      exact hθ_eq
    have h5ne : (5 : ℤ_[5]) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
    have h0 : 1 + 11 * u + 30 * u ^ 2 + 25 * u ^ 3 = 0 :=
      mul_left_cancel₀ h5ne (h5z.trans (mul_zero _).symm)
    have hm := congrArg PadicInt.toZMod h0
    simp only [map_add, map_mul, map_pow, map_one, map_ofNat, map_zero] at hm
    exact zmod5_weeks_u (PadicInt.toZMod u) hm
  obtain ⟨u2, hu2⟩ := padic5_isUnit_of_toZMod_ne_zero (x := (2 : ℤ_[5])) (by
    rw [map_ofNat]; exact zmod5_two_ne)
  let inv2 : ℤ_[5] := (u2⁻¹ : ℤ_[5]ˣ)
  have h2inv2 : (2 : ℤ_[5]) * inv2 = 1 := by
    have := u2.mul_inv; rwa [hu2] at this
  have hinv2_5 : PadicInt.toZMod inv2 = 3 := by
    have h := congrArg PadicInt.toZMod h2inv2
    rw [map_mul, map_ofNat, map_one] at h
    exact zmod5_inv2 (PadicInt.toZMod inv2) h
  let inv4 : ℤ_[5] := inv2 * inv2
  have h4inv4 : (4 : ℤ_[5]) * inv4 = 1 := by
    dsimp [inv4]; linear_combination (2 * inv2 + 1) * h2inv2
  let a0 : ℤ_[5] := θ * inv2
  have ha0_2 : 2 * a0 = θ := by
    dsimp [a0]; linear_combination θ * h2inv2
  have ha0_5 : PadicInt.toZMod a0 = 1 := by
    dsimp [a0]; rw [map_mul, hθ5, hinv2_5]; exact zmod5_two_mul_three
  let rhsA : ℤ_[5] := u + 5 * inv4 * u ^ 2
  have hrhsA_5 : PadicInt.toZMod rhsA = 4 := by
    dsimp [rhsA]
    simp only [map_add, map_mul, map_pow, zmod5_five, zero_mul, add_zero, hu5]
  let G1 : Polynomial ℤ_[5] := X ^ 2 - C rhsA
  have hG1d : G1.derivative = 2 * X := by
    simp [G1, derivative_sub, derivative_pow, derivative_X, derivative_C, Polynomial.C_ofNat]
  obtain ⟨a2, ha2_eval, ha2_dist⟩ := padic_hensel_simple G1 2
    (by
      simp only [G1, map_sub, map_pow, aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
        hrhsA_5, map_ofNat]
      exact zmod5_a2_eq)
    (by rw [hG1d]; simp only [map_mul, aeval_X, map_ofNat]; exact zmod5_a2_d)
  have ha2_sq : a2 ^ 2 = rhsA := sub_eq_zero.mp (by simpa [G1] using ha2_eval)
  obtain ⟨s2, hs2⟩ := (PadicInt.norm_lt_one_iff_dvd (a2 - 2)).mp ha2_dist
  have ha2_5 : PadicInt.toZMod a2 = 2 := by
    have : a2 = 2 + 5 * s2 := by
      have h : a2 - 2 = 5 * s2 := by simpa using hs2
      linear_combination h
    rw [this, map_add, map_mul, zmod5_five, zero_mul, add_zero, map_ofNat]
  have ha0_norm : a0 ^ 2 - 2 * 0 ^ 2 - 5 * a2 ^ 2 = 1 := by
    have ha0_sq : a0 ^ 2 = θ ^ 2 * inv4 := by dsimp [a0, inv4]; ring
    rw [ha0_sq, ha2_sq, hθ_u]
    dsimp [rhsA]
    linear_combination (1 + 5 * u) * h4inv4
  obtain ⟨ua2, hua2⟩ := padic5_isUnit_of_toZMod_ne_zero (x := a2) (by
    rw [ha2_5]; exact zmod5_two_ne)
  let invA2 : ℤ_[5] := (ua2⁻¹ : ℤ_[5]ˣ)
  have ha2_inv : a2 * invA2 = 1 := by
    have := ua2.mul_inv; rwa [hua2] at this
  have hinvA2_5 : PadicInt.toZMod invA2 = 3 := by
    have h := congrArg PadicInt.toZMod ha2_inv
    rw [map_mul, ha2_5, map_one] at h
    exact zmod5_inv2 (PadicInt.toZMod invA2) h
  let b2 : ℤ_[5] := θ * u * inv4 * invA2
  have hb2_5 : PadicInt.toZMod b2 = 1 := by
    dsimp [b2, inv4]
    simp only [map_mul, hθ5, hu5, hinv2_5, hinvA2_5]
    exact zmod5_b2
  let rhsB : ℤ_[5] := (b2 ^ 2 - a2 ^ 2) * inv2
  have hrhsB_5 : PadicInt.toZMod rhsB = 1 := by
    dsimp [rhsB]
    simp only [map_mul, map_sub, map_pow, hb2_5, ha2_5, hinv2_5]
    exact zmod5_rhsB
  let G2 : Polynomial ℤ_[5] := X ^ 2 - C rhsB
  have hG2d : G2.derivative = 2 * X := by
    simp [G2, derivative_sub, derivative_pow, derivative_X, derivative_C, Polynomial.C_ofNat]
  obtain ⟨b3, hb3_eval, -⟩ := padic_hensel_simple G2 1
    (by simp [G2, hrhsB_5])
    (by rw [hG2d]; simp only [map_mul, aeval_X, mul_one, map_ofNat]; exact zmod5_two_ne)
  have hb3_sq : b3 ^ 2 = rhsB := sub_eq_zero.mp (by simpa [G2] using hb3_eval)
  let qA : QuatOrder5 := ⟨a0, 0, a2, 0⟩
  let qB : QuatOrder5 := ⟨a0, 0, b2, b3⟩
  have hqA_norm : qA * star qA = 1 := quat_mul_star_eq_one ha0_norm
  have hqA_star : star qA * qA = 1 := quat_star_mul_eq_one ha0_norm
  have hqB_re_norm : a0 ^ 2 - 5 * b2 ^ 2 + 10 * b3 ^ 2 = 1 := by
    rw [hb3_sq]
    dsimp [rhsB]
    linear_combination ha0_norm + 5 * (b2 ^ 2 - a2 ^ 2) * h2inv2
  have hqB_norm : qB * star qB = 1 := by
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
    · simp [qB]; linear_combination hqB_re_norm
    · simp [qB]; ring
    · simp [qB]; ring
    · simp [qB]; ring
  have hqB_star : star qB * qB = 1 := by
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
    · simp [qB]; linear_combination hqB_re_norm
    · simp [qB]; ring
    · simp [qB]; ring
    · simp [qB]; ring
  let uA : QuatOrder5ˣ := ⟨qA, star qA, hqA_norm, hqA_star⟩
  let uB : QuatOrder5ˣ := ⟨qB, star qB, hqB_norm, hqB_star⟩
  have huA_mem : uA ∈ SL1QuatPadicGamma1Five := ⟨hqA_norm, ha0_5, by simp [uA, qA]⟩
  have huB_mem : uB ∈ SL1QuatPadicGamma1Five := ⟨hqB_norm, ha0_5, by simp [uB, qB]⟩
  refine ⟨θ, ⟨uA, huA_mem⟩, ⟨uB, huB_mem⟩, hθ_eq, ha0_2, ha0_2, ?_⟩
  change 2 * (a0 * a0 + 2 * 0 * 0 + 5 * a2 * b2 + 0 * 5 * a2 * b3 - 2 * 5 * 0 * b3) =
    θ ^ 2 - θ
  dsimp [a0, b2]
  have h5ab : 5 * a2 * (θ * u * inv4 * invA2) = 5 * θ * u * inv4 := by
    linear_combination 5 * θ * u * inv4 * ha2_inv
  rw [show 2 * (θ * inv2 * (θ * inv2) + 2 * 0 * 0 + 5 * a2 * (θ * u * inv4 * invA2) +
      0 * 5 * a2 * b3 - 2 * 5 * 0 * b3) =
      2 * (θ ^ 2 * inv4 + 5 * a2 * (θ * u * inv4 * invA2)) by dsimp [inv4]; ring, h5ab]
  linear_combination (θ ^ 2 - θ) * h4inv4 - 2 * θ * inv4 * hθ_u

/-- Injective group homomorphism `WeeksGroup →* SL1QuatPadicGamma1Five`. -/
theorem weeksGroup_embed_quat5 :
    ∃ φ : WeeksGroup →* SL1QuatPadicGamma1Five, Function.Injective φ := by
  obtain ⟨θ, A₅, B₅, hθ, htrA₅, htrB₅, htrAB₅⟩ := exists_weeks_padic_quats
  let emb : ℤ_[5] →+* ℚ_[5] := algebraMap ℤ_[5] ℚ_[5]
  have hemb_inj : Function.Injective emb := Subtype.val_injective
  have hθQ : (emb θ) ^ 3 - emb θ - 1 = 0 := by
    have := congrArg emb hθ
    simpa [map_sub, map_pow, map_one, map_zero] using this
  let ι : WeeksField →+* ℚ_[5] :=
    AdjoinRoot.lift (algebraMap ℚ ℚ_[5]) (emb θ) (by
      simp only [weeksPoly, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one]
      exact hθQ)
  have hιθ : ι weeksTheta = emb θ := AdjoinRoot.lift_root _
  let qEmb : QuatOrder5 →+* QuaternionAlgebra ℚ_[5] 2 0 5 :=
    { toFun := fun q => ⟨emb q.re, emb q.imI, emb q.imJ, emb q.imK⟩
      map_one' := by refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp
      map_zero' := by refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp
      map_add' := fun p q => by refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp
      map_mul' := fun p q => by refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [map_ofNat] }
  have hqEmb_inj : Function.Injective qEmb := by
    intro p q hpq
    exact QuaternionAlgebra.ext
      (hemb_inj (congrArg QuaternionAlgebra.re hpq))
      (hemb_inj (congrArg QuaternionAlgebra.imI hpq))
      (hemb_inj (congrArg QuaternionAlgebra.imJ hpq))
      (hemb_inj (congrArg QuaternionAlgebra.imK hpq))
  let A : QuaternionAlgebra ℚ_[5] 2 0 5 := qEmb A₅.1.val
  let B : QuaternionAlgebra ℚ_[5] 2 0 5 := qEmb B₅.1.val
  have hA_norm : A * star A = 1 := by
    have hstar : star A = qEmb (star A₅.1.val) := by
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [A, qEmb]
    rw [hstar, ← map_mul, A₅.2.1, map_one]
  have hB_norm : B * star B = 1 := by
    have hstar : star B = qEmb (star B₅.1.val) := by
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [B, qEmb]
    rw [hstar, ← map_mul, B₅.2.1, map_one]
  have htrA : 2 * A.re = ι weeksTheta := by
    have h := congrArg emb htrA₅
    simpa [A, qEmb, hιθ, map_ofNat] using h
  have htrB : 2 * B.re = ι weeksTheta := by
    have h := congrArg emb htrB₅
    simpa [B, qEmb, hιθ, map_ofNat] using h
  have htrAB : 2 * (A * B).re = ι (weeksTheta ^ 2 - weeksTheta) := by
    have h := congrArg emb htrAB₅
    have hmul : A * B = qEmb (A₅.1.val * B₅.1.val) := (map_mul qEmb _ _).symm
    simpa [hmul, qEmb, hιθ, map_ofNat] using h
  have hb2_ne : weeksBVal.imJ ≠ 0 := by
    intro h
    have hnum : (-9 - weeksTheta - 3 * weeksTheta ^ 2 : WeeksField) = 0 := by
      have h35 : (35 : WeeksField) ≠ 0 := by norm_num
      exact (div_eq_zero_iff.mp h).resolve_right h35
    have hev : WPoly.eval weeksTheta ⟨-9, -1, -3⟩ = WPoly.eval weeksTheta WPoly.zero := by
      simp only [WPoly.eval, WPoly.zero, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero,
        zero_mul, add_zero]
      linear_combination hnum
    exact (by decide : (⟨-9, -1, -3⟩ : WPoly) ≠ WPoly.zero) (WPoly.eval_weeksTheta_injective hev)
  have hιb2_ne : ι weeksBVal.imJ ≠ 0 :=
    fun h => hb2_ne (ι.injective (h.trans (map_zero ι).symm))
  have hc_ne : weeksC ≠ 0 := by
    intro h
    unfold weeksC at h
    have hev : WPoly.eval weeksTheta ⟨-4, 0, 1⟩ = WPoly.eval weeksTheta WPoly.zero := by
      simp only [WPoly.eval, WPoly.zero, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one,
        zero_mul, one_mul, add_zero]
      linear_combination h
    exact (by decide : (⟨-4, 0, 1⟩ : WPoly) ≠ WPoly.zero) (WPoly.eval_weeksTheta_injective hev)
  have hdelta_ne : weeksDelta ≠ 0 := by
    intro h
    unfold weeksDelta at h
    have hev : WPoly.eval weeksTheta ⟨-5, -1, 3⟩ = WPoly.eval weeksTheta WPoly.zero := by
      simp only [WPoly.eval, WPoly.zero, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero,
        zero_mul, add_zero]
      linear_combination h
    exact (by decide : (⟨-5, -1, 3⟩ : WPoly) ≠ WPoly.zero) (WPoly.eval_weeksTheta_injective hev)
  have hd_ne : weeksD ≠ 0 := by
    unfold weeksD
    exact neg_ne_zero.mpr (mul_ne_zero hc_ne hdelta_ne)
  let Iq : QuaternionAlgebra ℚ_[5] 2 0 5 := (2 : ℚ_[5]) • A - (ι weeksTheta) • 1
  let Jq : QuaternionAlgebra ℚ_[5] 2 0 5 :=
    (ι weeksBVal.imJ)⁻¹ • (B - (ι weeksBVal.re) • 1 - (ι weeksBVal.imI) • Iq)
  have hreIq : Iq.re = 0 := by
    change 2 * A.re - ι weeksTheta * 1 = 0
    linear_combination htrA
  have hb0_eq : 2 * weeksBVal.re = weeksTheta := by simp [weeksBVal]; ring
  have hιb0 : 2 * ι weeksBVal.re = ι weeksTheta := by
    have := congrArg ι hb0_eq
    simpa [map_mul, map_ofNat] using this
  have hB_re : B.re = ι weeksBVal.re := by linear_combination (htrB - hιb0) / 2
  have hreJq : Jq.re = 0 := by
    change (ι weeksBVal.imJ)⁻¹ * (B.re - ι weeksBVal.re * 1 - ι weeksBVal.imI * Iq.re) = 0
    rw [hB_re, hreIq]
    ring
  have hIqSq : Iq * Iq = (ι weeksC) • (1 : QuaternionAlgebra ℚ_[5] 2 0 5) := by
    dsimp [Iq]
    have hAsq : A * A = (ι weeksTheta) • A - 1 := htrA ▸ quat_sq_eq hA_norm
    have hιc : ι weeksC = (ι weeksTheta) ^ 2 - 4 := by
      simp [weeksC, map_sub, map_pow, map_ofNat]
    rw [hιc]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hAsq]
    module
  have hreIqJq : (Iq * Jq).re = 0 := by
    have hmul : Iq * Jq =
        (ι weeksBVal.imJ)⁻¹ • (Iq * B - (ι weeksBVal.re) • Iq - (ι weeksBVal.imI) • (Iq * Iq)) := by
      dsimp [Jq]
      simp only [mul_smul_comm, mul_sub, mul_one]
    rw [hmul, hIqSq]
    have hreIqB : (Iq * B).re = 2 * (A * B).re - ι weeksTheta * B.re := by
      have h : Iq * B = (2 : ℚ_[5]) • (A * B) - (ι weeksTheta) • B := by
        dsimp [Iq]
        rw [sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
      rw [h, QuaternionAlgebra.re_sub, QuaternionAlgebra.re_smul, QuaternionAlgebra.re_smul,
        smul_eq_mul, smul_eq_mul]
    simp only [QuaternionAlgebra.re_smul, QuaternionAlgebra.re_sub, QuaternionAlgebra.re_one,
      hreIqB, hreIq, smul_eq_mul, mul_zero, sub_zero, mul_one]
    have htr_id : 2 * (weeksTheta ^ 2 - weeksTheta) - weeksTheta * weeksTheta -
        2 * weeksBVal.imI * weeksC = 0 := by
      have h0 : weeksTheta ^ 3 - weeksTheta - 1 = 0 := by linear_combination weeksTheta_cubed
      simp only [weeksBVal, weeksC]
      linear_combination (2 / 7 * weeksTheta - 4 / 7) * h0
    have hιid := congrArg ι htr_id
    simp only [map_sub, map_mul, map_ofNat, map_zero] at hιid
    have htrAB' : 2 * (A * B).re = ι (weeksTheta ^ 2) - ι weeksTheta := by
      simpa only [map_sub] using htrAB
    have h2eq : 2 * (2 * (A * B).re - ι weeksTheta * B.re - ι weeksBVal.imI * ι weeksC) = 0 := by
      linear_combination 2 * htrAB' - ι weeksTheta * htrB + hιid
    have h0 : 2 * (A * B).re - ι weeksTheta * B.re - ι weeksBVal.imI * ι weeksC = 0 := by
      linear_combination h2eq / 2
    rw [h0, mul_zero]
  have hIqJq : Iq * Jq + Jq * Iq = 0 := by
    rw [quat_pure_anticomm Iq Jq hreIq hreJq, hreIqJq, mul_zero, zero_smul]
  have hJqSq : Jq * Jq = (ι weeksD) • (1 : QuaternionAlgebra ℚ_[5] 2 0 5) := by
    have h2 : Jq * Jq + Jq * Jq = (2 * (Jq * Jq).re) • (1 : QuaternionAlgebra ℚ_[5] 2 0 5) :=
      quat_pure_anticomm Jq Jq hreJq hreJq
    have hB_eq : B = (ι weeksBVal.re) • 1 + (ι weeksBVal.imI) • Iq + (ι weeksBVal.imJ) • Jq := by
      dsimp [Jq]
      rw [smul_smul, mul_inv_cancel₀ hιb2_ne, one_smul]
      abel
    have hBsq_re : (B * B).re = 2 * (ι weeksBVal.re) ^ 2 - 1 := by
      have hBsq : B * B = (2 * B.re) • B - 1 := quat_sq_eq hB_norm
      rw [hBsq, QuaternionAlgebra.re_sub, QuaternionAlgebra.re_smul, QuaternionAlgebra.re_one,
        hB_re, smul_eq_mul]
      ring
    have hBsq_exp : (B * B).re =
        (ι weeksBVal.re) ^ 2 + (ι weeksBVal.imI) ^ 2 * ι weeksC +
          (ι weeksBVal.imJ) ^ 2 * (Jq * Jq).re := by
      have hmul : B * B =
          ((ι weeksBVal.re) ^ 2 + (ι weeksBVal.imI) ^ 2 * ι weeksC) • 1 +
          (2 * ι weeksBVal.re * ι weeksBVal.imI) • Iq +
          (2 * ι weeksBVal.re * ι weeksBVal.imJ) • Jq +
          (ι weeksBVal.imI * ι weeksBVal.imJ) • (Iq * Jq + Jq * Iq) +
          (ι weeksBVal.imJ) ^ 2 • (Jq * Jq) := by
        conv_lhs => rw [hB_eq]
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hIqSq]
        module
      rw [hmul, hIqJq, smul_zero, add_zero]
      simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.re_smul, QuaternionAlgebra.re_one,
        hreIq, hreJq, smul_eq_mul, mul_one, mul_zero, add_zero]
    have hnorm : (ι weeksBVal.re) ^ 2 - ι weeksC * (ι weeksBVal.imI) ^ 2 -
        ι weeksD * (ι weeksBVal.imJ) ^ 2 = 1 := by
      have h := congrArg ι weeksBVal_norm_eq_one
      simpa only [weeksBVal, map_sub, map_pow, map_mul, map_one] using h
    have hreJqSq : (Jq * Jq).re = ι weeksD := by
      have hmul_eq : (ι weeksBVal.imJ) ^ 2 * ((Jq * Jq).re - ι weeksD) = 0 := by
        linear_combination hBsq_re - hBsq_exp + hnorm
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul_eq).resolve_left (pow_ne_zero 2 hιb2_ne))
    rw [hreJqSq] at h2
    have h2' : (2 : ℚ_[5]) • (Jq * Jq) =
        (2 : ℚ_[5]) • ((ι weeksD) • (1 : QuaternionAlgebra ℚ_[5] 2 0 5)) := by
      rw [two_smul, h2, smul_smul]
    exact smul_right_injective (QuaternionAlgebra ℚ_[5] 2 0 5) (by norm_num : (2 : ℚ_[5]) ≠ 0) h2'
  let reLin : QuaternionAlgebra ℚ_[5] 2 0 5 →ₗ[ℚ_[5]] ℚ_[5] :=
    { toFun := QuaternionAlgebra.re
      map_add' := QuaternionAlgebra.re_add
      map_smul' := QuaternionAlgebra.re_smul }
  let Ψ : WeeksQuat →+* QuaternionAlgebra ℚ_[5] 2 0 5 :=
    quatLift ι Iq Jq hIqSq hJqSq hIqJq
  have hΨ_inj : Function.Injective Ψ :=
    quatLift_injective hc_ne hd_ne ι Iq Jq hIqSq hJqSq hIqJq
      reLin (by simp [reLin]) hreIq hreJq hreIqJq
  have hΨA : Ψ weeksAVal = A := by
    simp only [Ψ, quatLift, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, weeksAVal, map_zero,
      zero_smul, add_zero, Iq, map_div₀, map_one, map_ofNat]
    have h2 : (2 : ℚ_[5]) ≠ 0 := by norm_num
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
      simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.re_sub,
        QuaternionAlgebra.re_smul, QuaternionAlgebra.re_one, QuaternionAlgebra.imI_add,
        QuaternionAlgebra.imI_sub, QuaternionAlgebra.imI_smul, QuaternionAlgebra.imI_one,
        QuaternionAlgebra.imJ_add, QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imJ_smul,
        QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_add, QuaternionAlgebra.imK_sub,
        QuaternionAlgebra.imK_smul, QuaternionAlgebra.imK_one, smul_eq_mul] <;>
      field_simp <;> ring
  have hΨB : Ψ weeksBVal = B := by
    simp only [Ψ, quatLift, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, weeksBVal, map_zero,
      zero_smul, add_zero, Jq]
    change ι weeksBVal.re • (1 : QuaternionAlgebra ℚ_[5] 2 0 5) +
      ι weeksBVal.imI • Iq +
      ι weeksBVal.imJ • ((ι weeksBVal.imJ)⁻¹ • (B - ι weeksBVal.re • 1 - ι weeksBVal.imI • Iq)) = B
    rw [smul_smul, mul_inv_cancel₀ hιb2_ne, one_smul]
    abel
  let Φ : WeeksQuatˣ →* (QuaternionAlgebra ℚ_[5] 2 0 5)ˣ := Units.map Ψ.toMonoidHom
  have hΦ_inj : Function.Injective Φ := fun u v h =>
    Units.ext (hΨ_inj (congrArg Units.val h))
  let inc : SL1QuatPadicGamma1Five →* (QuaternionAlgebra ℚ_[5] 2 0 5)ˣ :=
    (Units.map qEmb.toMonoidHom).comp SL1QuatPadicGamma1Five.subtype
  have hinc_inj : Function.Injective inc := fun x y hxy =>
    Subtype.ext (Units.ext (hqEmb_inj (congrArg Units.val hxy)))
  have hΦA : Φ weeksGenA = inc A₅ := Units.ext hΨA
  have hΦB : Φ weeksGenB = inc B₅ := Units.ext hΨB
  have hle : WeeksGroup ≤ inc.range.comap Φ := by
    rw [WeeksGroup, Subgroup.closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨A₅, hΦA.symm⟩
    · exact ⟨B₅, hΦB.symm⟩
  let e : SL1QuatPadicGamma1Five ≃* inc.range :=
    MulEquiv.ofBijective inc.rangeRestrict
      ⟨fun x y h => hinc_inj (congrArg Subtype.val h), inc.rangeRestrict_surjective⟩
  let φ : WeeksGroup →* SL1QuatPadicGamma1Five :=
    e.symm.toMonoidHom.comp
      { toFun := fun g => ⟨Φ g.1, hle g.2⟩
        map_one' := Subtype.ext (map_one Φ)
        map_mul' := fun g₁ g₂ => Subtype.ext (map_mul Φ g₁.1 g₂.1) }
  refine ⟨φ, fun g₁ g₂ hg => ?_⟩
  have h1 : (⟨Φ g₁.1, hle g₁.2⟩ : inc.range) = ⟨Φ g₂.1, hle g₂.2⟩ := e.symm.injective hg
  exact Subtype.ext (hΦ_inj (congrArg Subtype.val h1))

/-- **Corollary 4a (Failure of the saturable analogue of Craig–Linnell, non-split form).** -/
theorem sl1QuatPadicGamma1_five_not_uniqueProds :
    ¬ UniqueProds SL1QuatPadicGamma1Five := by
  obtain ⟨φ, hφ⟩ := weeksGroup_embed_quat5
  exact not_uniqueProds_of_injective φ hφ weeksGroup_not_uniqueProds

end Padic5Emb

/-! ### Theorems 1c and 2c (unconditional torsion-freeness) -/

/-- **Theorem 2c (`m003(-4,3)` group is torsion-free).** -/
theorem m003Group_isMulTorsionFree : IsMulTorsionFree M003Group := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨φ, hφ⟩ := m003Group_embed_iwahori
  exact isMulTorsionFree_of_injective φ hφ sl2PadicIwahori_five_isMulTorsionFree

/-- **Theorem 1c (Weeks manifold group is torsion-free).** -/
theorem weeksGroup_isMulTorsionFree : IsMulTorsionFree WeeksGroup := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨φ, hφ⟩ := weeksGroup_embed_quat5
  exact isMulTorsionFree_of_injective φ hφ sl1QuatPadicGamma1_five_isMulTorsionFree

end Collision.CraiLin.Proof
