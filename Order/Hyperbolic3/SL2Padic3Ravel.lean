module

public import Order.Hyperbolic3.Statement
public import Order.Hyperbolic3.CayleyHamilton

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Dyadic non-diffuseness of the 3-dimensional uniform pro-`3` group `SL₂¹(ℤ₃)`

This module proves Theorems 5a (`sl2PadicGamma1_three_exists_ravel`) and 5b
(`sl2PadicGamma1_three_not_diffuse`) of `Order.Hyperbolic3.Statement`.

## Proof architecture

Every matrix of the 22-element ravel lies in `SL₂(ℤ[1/2]) ∩ SL₂¹(ℤ₃)` with denominators dividing
`4`. Scaling by `4` yields 22 integer `2 × 2` matrices `M_i` satisfying:
1. `det(M_i) = 16`, `M_i ≡ I (mod 3)` (since `4 ≡ 1 (mod 3)`, `(1/4) M_i ∈ SL₂¹(ℤ₃)`);
2. all 22 integer matrices are pairwise distinct;
3. for every `i`, there exist `j ≠ i` and `k` such that `M_i * adj(M_j) * M_i = 16 * M_k`, which
   is equivalent to `X_i * X_j⁻¹ * X_i = X_k` for `X_i = (1/4) M_i`.

All three properties are verified over `ℤ` by `decide +kernel`, with zero Hensel lifts.
-/

@[expose] public section

namespace Collision.CraiLin.Proof

open Matrix Finset

/-! ### Integer `2 × 2` matrices for the 22-element dyadic ravel -/

/-- Integer `2 × 2` matrix record for fast kernel verification. -/
structure IntMat2 where
  /-- Top-left entry. -/
  a : ℤ
  /-- Top-right entry. -/
  b : ℤ
  /-- Bottom-left entry. -/
  c : ℤ
  /-- Bottom-right entry. -/
  d : ℤ
  deriving DecidableEq

namespace IntMat2

/-- Multiplication of integer `2 × 2` matrices. -/
def mul (x y : IntMat2) : IntMat2 :=
  ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d,
   x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩

/-- Classical adjugate of an integer `2 × 2` matrix. -/
def adj (x : IntMat2) : IntMat2 :=
  ⟨x.d, -x.b, -x.c, x.a⟩

/-- Scale every entry by `16`. -/
def scale16 (x : IntMat2) : IntMat2 :=
  ⟨16 * x.a, 16 * x.b, 16 * x.c, 16 * x.d⟩

/-- Determinant `a d - b c`. -/
def det (x : IntMat2) : ℤ :=
  x.a * x.d - x.b * x.c

end IntMat2

/-- The 22 scaled integer matrices `M_i` (`X_i = (1/4) M_i ∈ SL₂(ℤ[1/2]) ∩ SL₂¹(ℤ₃)`). -/
def ravel3Mat (i : Fin 22) : IntMat2 :=
  match i.val with
  | 0 => ⟨4, 0, 0, 4⟩
  | 1 => ⟨4, 0, 12, 4⟩
  | 2 => ⟨4, 0, 6, 4⟩
  | 3 => ⟨4, 0, 3, 4⟩
  | 4 => ⟨4, 24, 0, 4⟩
  | 5 => ⟨4, 18, 0, 4⟩
  | 6 => ⟨4, 15, 0, 4⟩
  | 7 => ⟨4, 9, 0, 4⟩
  | 8 => ⟨-5, -12, 3, 4⟩
  | 9 => ⟨4, 12, 12, 40⟩
  | 10 => ⟨4, 6, 12, 22⟩
  | 11 => ⟨4, 12, -12, -32⟩
  | 12 => ⟨4, 12, 6, 22⟩
  | 13 => ⟨4, 21, 0, 4⟩
  | 14 => ⟨4, 12, 3, 13⟩
  | 15 => ⟨4, 12, -3, -5⟩
  | 16 => ⟨-32, -84, -12, -32⟩
  | 17 => ⟨-5, -12, -12, -32⟩
  | 18 => ⟨-14, -30, -6, -14⟩
  | 19 => ⟨-14, -36, -12, -32⟩
  | 20 => ⟨4, 12, 9, 31⟩
  | _ => ⟨-5, -18, -3, -14⟩

/-- Midpoint witness pairs `(j, k)` with `j ≠ i` and `M_i * adj(M_j) * M_i = 16 * M_k`. -/
def ravel3Witness (i : Fin 22) : Fin 22 × Fin 22 :=
  match i.val with
  | 0 => (8, 15)
  | 1 => (17, 20)
  | 2 => (0, 1)
  | 3 => (0, 2)
  | 4 => (14, 21)
  | 5 => (6, 13)
  | 6 => (7, 13)
  | 7 => (0, 5)
  | 8 => (10, 18)
  | 9 => (6, 21)
  | 10 => (1, 9)
  | 11 => (7, 8)
  | 12 => (14, 20)
  | 13 => (4, 5)
  | 14 => (15, 20)
  | 15 => (11, 12)
  | 16 => (3, 13)
  | 17 => (11, 19)
  | 18 => (4, 16)
  | 19 => (11, 16)
  | 20 => (9, 12)
  | _ => (2, 19)

private def checkRavel3Valid : Bool :=
  checkFin 22 fun i =>
    let m := ravel3Mat i
    decide (m.det = 16 ∧ m.a % 3 = 1 ∧ m.b % 3 = 0 ∧ m.c % 3 = 0 ∧ m.d % 3 = 1)

private def checkRavel3Inj : Bool :=
  checkFin 22 fun i =>
    checkFin 22 fun j =>
      decide (ravel3Mat i = ravel3Mat j → i = j)

private def checkRavel3Mid : Bool :=
  checkFin 22 fun i =>
    let w := ravel3Witness i
    decide (w.1 ≠ i ∧
      IntMat2.mul (IntMat2.mul (ravel3Mat i) (IntMat2.adj (ravel3Mat w.1))) (ravel3Mat i) =
        IntMat2.scale16 (ravel3Mat w.2))

private lemma checkRavel3Valid_ok : checkRavel3Valid = true := by decide +kernel
private lemma checkRavel3Inj_ok : checkRavel3Inj = true := by decide +kernel
private lemma checkRavel3Mid_ok : checkRavel3Mid = true := by decide +kernel

/-! ### Embedding into `SL₂¹(ℤ₃)` -/

private lemma zmod3_four_ne : (4 : ZMod 3) ≠ 0 := by decide
private lemma zmod3_four_eq_one : (4 : ZMod 3) = 1 := by decide

section Padic3

variable [Fact (Nat.Prime 3)]

private lemma four_isUnit_padic3 : IsUnit (4 : ℤ_[3]) := by
  have h4 : PadicInt.toZMod (4 : ℤ_[3]) ≠ 0 := by
    have hcast : PadicInt.toZMod (4 : ℤ_[3]) = (4 : ZMod 3) := by
      have h : (4 : ℤ_[3]) = ((4 : ℕ) : ℤ_[3]) := by norm_num
      rw [h, map_natCast]
      rfl
    rw [hcast]
    exact zmod3_four_ne
  by_contra hnu
  have hmem : (4 : ℤ_[3]) ∈ IsLocalRing.maximalIdeal ℤ_[3] := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact hnu
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker] at hmem
  exact h4 hmem

/-- Multiplicative inverse of `4` in `ℤ_[3]`. -/
private noncomputable def inv4 : ℤ_[3] :=
  (four_isUnit_padic3.unit⁻¹ : ℤ_[3]ˣ).val

private lemma four_mul_inv4 : (4 : ℤ_[3]) * inv4 = 1 :=
  four_isUnit_padic3.unit.mul_inv

private lemma toZMod_inv4 : PadicInt.toZMod inv4 = 1 := by
  have h1 := congrArg PadicInt.toZMod four_mul_inv4
  rw [map_mul, map_one] at h1
  have h4 : PadicInt.toZMod (4 : ℤ_[3]) = 1 := by
    have h : (4 : ℤ_[3]) = ((4 : ℕ) : ℤ_[3]) := by norm_num
    rw [h, map_natCast]
    exact zmod3_four_eq_one
  rw [h4, one_mul] at h1
  exact h1

private lemma toZMod_intCast_eq_mod3 (z : ℤ) (r : ℤ) (hr : z % 3 = r) :
    PadicInt.toZMod (z : ℤ_[3]) = (r : ZMod 3) := by
  have hdiv : z = 3 * (z / 3) + r := by omega
  have h3 : PadicInt.toZMod (3 : ℤ_[3]) = 0 := by
    have h : (3 : ℤ_[3]) = ((3 : ℕ) : ℤ_[3]) := by norm_num
    rw [h, map_natCast]
    exact ZMod.natCast_self 3
  have hz : (z : ℤ_[3]) = 3 * ((z / 3 : ℤ) : ℤ_[3]) + (r : ℤ_[3]) := by
    exact_mod_cast hdiv
  rw [hz, map_add, map_mul, h3, zero_mul, zero_add, map_intCast]

/-- Convert an integer `IntMat2` with `det = 16` into `SL₂(ℤ₃)` via `(1/4) M`. -/
private noncomputable def intMat2ToSL2 (m : IntMat2) (hdet : m.det = 16) :
    Matrix.SpecialLinearGroup (Fin 2) ℤ_[3] :=
  ⟨!![inv4 * (m.a : ℤ_[3]), inv4 * (m.b : ℤ_[3]);
      inv4 * (m.c : ℤ_[3]), inv4 * (m.d : ℤ_[3])], by
    rw [Matrix.det_fin_two_of]
    have hdet' : (m.a : ℤ_[3]) * (m.d : ℤ_[3]) - (m.b : ℤ_[3]) * (m.c : ℤ_[3]) = 16 := by
      exact_mod_cast hdet
    have h16 : (16 : ℤ_[3]) * inv4 ^ 2 = 1 := by
      linear_combination (4 * inv4 + 1) * four_mul_inv4
    linear_combination inv4 ^ 2 * hdet' + h16⟩

private lemma intMat2ToSL2_mem_gamma1 (m : IntMat2) (hdet : m.det = 16)
    (ha : m.a % 3 = 1) (hb : m.b % 3 = 0) (hc : m.c % 3 = 0) (hd : m.d % 3 = 1) :
    intMat2ToSL2 m hdet ∈ SL2PadicGamma1 3 := by
  change Matrix.SpecialLinearGroup.map (PadicInt.toZMod : ℤ_[3] →+* ZMod 3)
      (intMat2ToSL2 m hdet) = 1
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j
  · change PadicInt.toZMod (inv4 * (m.a : ℤ_[3])) = 1
    simp [toZMod_inv4, toZMod_intCast_eq_mod3 _ _ ha]
  · change PadicInt.toZMod (inv4 * (m.b : ℤ_[3])) = 0
    simp [toZMod_inv4, toZMod_intCast_eq_mod3 _ _ hb]
  · change PadicInt.toZMod (inv4 * (m.c : ℤ_[3])) = 0
    simp [toZMod_inv4, toZMod_intCast_eq_mod3 _ _ hc]
  · change PadicInt.toZMod (inv4 * (m.d : ℤ_[3])) = 1
    simp [toZMod_inv4, toZMod_intCast_eq_mod3 _ _ hd]

private lemma sl2_inv_intMat2 (m : IntMat2) (hdet : m.det = 16) :
    ((intMat2ToSL2 m hdet)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ_[3]).1 =
      !![inv4 * (m.d : ℤ_[3]), inv4 * (-m.b : ℤ_[3]);
         inv4 * (-m.c : ℤ_[3]), inv4 * (m.a : ℤ_[3])] := by
  have hmul : (intMat2ToSL2 m hdet).1 *
      !![inv4 * (m.d : ℤ_[3]), inv4 * (-m.b : ℤ_[3]);
         inv4 * (-m.c : ℤ_[3]), inv4 * (m.a : ℤ_[3])] = 1 := by
    have hdet' : (m.a : ℤ_[3]) * (m.d : ℤ_[3]) - (m.b : ℤ_[3]) * (m.c : ℤ_[3]) = 16 := by
      exact_mod_cast hdet
    have h16 : (16 : ℤ_[3]) * inv4 ^ 2 = 1 := by
      linear_combination (4 * inv4 + 1) * four_mul_inv4
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [intMat2ToSL2, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination inv4 ^ 2 * hdet' + h16
    · ring
    · ring
    · linear_combination inv4 ^ 2 * hdet' + h16
  have hinv := congrArg Subtype.val (inv_mul_cancel (intMat2ToSL2 m hdet))
  change ((intMat2ToSL2 m hdet)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ_[3]).1 *
      (intMat2ToSL2 m hdet).1 = 1 at hinv
  calc
    ((intMat2ToSL2 m hdet)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ_[3]).1
        = ((intMat2ToSL2 m hdet)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ_[3]).1 *
            ((intMat2ToSL2 m hdet).1 *
              !![inv4 * (m.d : ℤ_[3]), inv4 * (-m.b : ℤ_[3]);
                 inv4 * (-m.c : ℤ_[3]), inv4 * (m.a : ℤ_[3])]) := by
          rw [hmul, Matrix.mul_one]
    _ = (((intMat2ToSL2 m hdet)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ_[3]).1 *
            (intMat2ToSL2 m hdet).1) *
          !![inv4 * (m.d : ℤ_[3]), inv4 * (-m.b : ℤ_[3]);
             inv4 * (-m.c : ℤ_[3]), inv4 * (m.a : ℤ_[3])] := (Matrix.mul_assoc _ _ _).symm
    _ = !![inv4 * (m.d : ℤ_[3]), inv4 * (-m.b : ℤ_[3]);
           inv4 * (-m.c : ℤ_[3]), inv4 * (m.a : ℤ_[3])] := by rw [hinv, Matrix.one_mul]

private noncomputable def ravel3Elem (i : Fin 22) : SL2PadicGamma1 3 :=
  have h := of_decide_eq_true (checkFin_eq_true checkRavel3Valid_ok i)
  ⟨intMat2ToSL2 (ravel3Mat i) h.1,
    intMat2ToSL2_mem_gamma1 (ravel3Mat i) h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2⟩

private lemma ravel3Elem_injective : Function.Injective ravel3Elem := by
  intro i j hij
  have hm : (ravel3Elem i).1.1 = (ravel3Elem j).1.1 :=
    congrArg (fun x : SL2PadicGamma1 3 => x.1.1) hij
  have hentry : ∀ (x y : ℤ), inv4 * (x : ℤ_[3]) = inv4 * (y : ℤ_[3]) → x = y := by
    intro x y h
    have h4 := congrArg (fun t => (4 : ℤ_[3]) * t) h
    simp only [← mul_assoc, four_mul_inv4, one_mul] at h4
    exact Int.cast_injective (α := ℤ_[3]) h4
  have ha := hentry _ _ (congrFun (congrFun hm 0) 0)
  have hb := hentry _ _ (congrFun (congrFun hm 0) 1)
  have hc := hentry _ _ (congrFun (congrFun hm 1) 0)
  have hd := hentry _ _ (congrFun (congrFun hm 1) 1)
  have hmat : ravel3Mat i = ravel3Mat j := by
    cases hi : ravel3Mat i
    cases hj : ravel3Mat j
    simp only [hi, hj] at ha hb hc hd
    subst ha hb hc hd
    rfl
  exact of_decide_eq_true (checkFin_eq_true (checkFin_eq_true checkRavel3Inj_ok i) j) hmat

private lemma ravel3Elem_midpoint (i : Fin 22) :
    let w := ravel3Witness i
    w.1 ≠ i ∧ ravel3Elem i * (ravel3Elem w.1)⁻¹ * ravel3Elem i = ravel3Elem w.2 := by
  have hw := of_decide_eq_true (checkFin_eq_true checkRavel3Mid_ok i)
  refine ⟨hw.1, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  set mi := ravel3Mat i
  set mj := ravel3Mat (ravel3Witness i).1
  set mk := ravel3Mat (ravel3Witness i).2
  have hi_det := (of_decide_eq_true (checkFin_eq_true checkRavel3Valid_ok i)).1
  have hj_det := (of_decide_eq_true (checkFin_eq_true checkRavel3Valid_ok (ravel3Witness i).1)).1
  have hk_det := (of_decide_eq_true (checkFin_eq_true checkRavel3Valid_ok (ravel3Witness i).2)).1
  change (intMat2ToSL2 mi hi_det).1 *
      ((intMat2ToSL2 mj hj_det)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ_[3]).1 *
      (intMat2ToSL2 mi hi_det).1 = (intMat2ToSL2 mk hk_det).1
  rw [sl2_inv_intMat2 mj hj_det]
  have h16 : (16 : ℤ_[3]) * inv4 ^ 3 = inv4 := by
    linear_combination inv4 * (4 * inv4 + 1) * four_mul_inv4
  have hmid_a : ((IntMat2.mul (IntMat2.mul mi (IntMat2.adj mj)) mi).a : ℤ_[3]) =
      16 * (mk.a : ℤ_[3]) := by exact_mod_cast congrArg IntMat2.a hw.2
  have hmid_b : ((IntMat2.mul (IntMat2.mul mi (IntMat2.adj mj)) mi).b : ℤ_[3]) =
      16 * (mk.b : ℤ_[3]) := by exact_mod_cast congrArg IntMat2.b hw.2
  have hmid_c : ((IntMat2.mul (IntMat2.mul mi (IntMat2.adj mj)) mi).c : ℤ_[3]) =
      16 * (mk.c : ℤ_[3]) := by exact_mod_cast congrArg IntMat2.c hw.2
  have hmid_d : ((IntMat2.mul (IntMat2.mul mi (IntMat2.adj mj)) mi).d : ℤ_[3]) =
      16 * (mk.d : ℤ_[3]) := by exact_mod_cast congrArg IntMat2.d hw.2
  simp only [IntMat2.mul, IntMat2.adj, Int.cast_add, Int.cast_mul,
    Int.cast_neg] at hmid_a hmid_b hmid_c hmid_d
  refine Matrix.ext fun r s => ?_
  fin_cases r <;> fin_cases s <;>
    simp [intMat2ToSL2, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination inv4 ^ 3 * hmid_a + (mk.a : ℤ_[3]) * h16
  · linear_combination inv4 ^ 3 * hmid_b + (mk.b : ℤ_[3]) * h16
  · linear_combination inv4 ^ 3 * hmid_c + (mk.c : ℤ_[3]) * h16
  · linear_combination inv4 ^ 3 * hmid_d + (mk.d : ℤ_[3]) * h16

/-- **Theorem 5a (Dyadic non-diffuseness of `SL₂¹(ℤ₃)`).** -/
theorem sl2PadicGamma1_three_exists_ravel :
    ∃ A : Finset (SL2PadicGamma1 3), Collision.IsRavel A ∧ A.card = 22 := by
  classical
  let A : Finset (SL2PadicGamma1 3) := Finset.univ.image ravel3Elem
  refine ⟨A, ⟨⟨ravel3Elem 0, mem_image_of_mem _ (mem_univ 0)⟩, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    obtain ⟨hne, hmid⟩ := ravel3Elem_midpoint i
    set j := (ravel3Witness i).1
    set k := (ravel3Witness i).2
    let g : SL2PadicGamma1 3 := ravel3Elem j * (ravel3Elem i)⁻¹
    have hg_ne : g ≠ 1 := by
      intro hg1
      exact hne (ravel3Elem_injective (mul_inv_eq_one.mp hg1))
    have h1 : g * ravel3Elem i ∈ A := by
      have : g * ravel3Elem i = ravel3Elem j := inv_mul_cancel_right _ _
      rw [this]
      exact mem_image_of_mem _ (mem_univ j)
    have h2 : g⁻¹ * ravel3Elem i ∈ A := by
      have : g⁻¹ * ravel3Elem i = ravel3Elem k := by
        dsimp [g]
        rw [_root_.mul_inv_rev, inv_inv]
        exact hmid
      rw [this]
      exact mem_image_of_mem _ (mem_univ k)
    exact ⟨g, hg_ne, h1, h2⟩
  · rw [card_image_of_injective _ ravel3Elem_injective, card_fin]

/-- **Theorem 5b (Non-diffuseness of `SL₂¹(ℤ₃)`).** -/
theorem sl2PadicGamma1_three_not_diffuse :
    ¬ Collision.Diffuse (SL2PadicGamma1 3) := by
  rw [Collision.diffuse_iff_forall_not_isRavel]
  push Not
  obtain ⟨A, hA, -⟩ := sl2PadicGamma1_three_exists_ravel
  exact ⟨A, hA⟩

end Padic3

end Collision.CraiLin.Proof
