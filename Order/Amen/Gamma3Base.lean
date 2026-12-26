module

public import Order.Amen.Statement
public import Order.Amen.DelayedClosure
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Abelianization.Finite
public import Mathlib.GroupTheory.Schreier
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# Basic properties of `Γ₃ ≤ GL₃(ℚ)`: abelianization, eigenbasis normal form, and torsion-freeness

This module proves:
* `gamma3_fg`: `Γ₃` is 2-generated (`⟨gR, gS⟩`).
* `gamma3_finite_abelianization`: `Γ₃` has finite abelianization (order dividing 16).
* `gamma3_fg_commutator`: `commutator Gamma3` is finitely generated (by Schreier's lemma).
* `gamma3EquivTilde`: conjugation isomorphism `Γ₃ ≃* Γ̃₃` into monomial affine form.
* `gamma3_torsionFree`: `Γ₃` is torsion-free (via reduction modulo 8 of `ℤ[1/3]`).
-/

@[expose] public section

namespace AmenUP.Gamma3Proof

open scoped commutatorElement
open Matrix AmenUP.DelayedClosure

/-! ### Helper for `IsMulTorsionFree` -/

lemma isMulTorsionFree_of_pow_eq_one {G : Type*} [Group G]
    (h : ∀ (g : G) (n : ℕ), n ≠ 0 → g ^ n = 1 → g = 1) : IsMulTorsionFree G where
  eq_of_pow_eq_pow_of_commute {n} hn {a b} hab hpow :=
    mul_inv_eq_one.mp (h (a * b⁻¹) n hn (by rw [hab.inv_right.mul_pow, hpow, inv_pow, mul_inv_cancel]))

/-! ### Finite abelianization (direct commutator identities in `Γ₃`) -/

lemma gamma3R_mem : gamma3R ∈ Gamma3 :=
  Subgroup.subset_closure (by simp)

lemma gamma3S_mem : gamma3S ∈ Gamma3 :=
  Subgroup.subset_closure (by simp)

/-- Generator `r` as an element of `Gamma3`. -/
def gR : Gamma3 := ⟨gamma3R, gamma3R_mem⟩

/-- Generator `s` as an element of `Gamma3`. -/
def gS : Gamma3 := ⟨gamma3S, gamma3S_mem⟩

lemma gamma3_closure_eq_top : Subgroup.closure ({gR, gS} : Set Gamma3) = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  have hx : x.1 ∈ Subgroup.closure ({gamma3R, gamma3S} : Set (GeneralLinearGroup (Fin 3) ℚ)) := x.2
  refine Subgroup.closure_induction (p := fun y hy => (⟨y, hy⟩ : Gamma3) ∈
      Subgroup.closure ({gR, gS} : Set Gamma3)) ?_ ?_ ?_ ?_ hx
  · rintro y (rfl | rfl)
    · exact Subgroup.subset_closure (by simp [gR])
    · exact Subgroup.subset_closure (by simp [gS])
  · exact Subgroup.one_mem _
  · intro y z hy hz ihy ihz
    exact Subgroup.mul_mem _ ihy ihz
  · intro y hy ihy
    exact Subgroup.inv_mem _ ihy

/-- `Gamma3` is finitely generated (2-generated). -/
instance gamma3_fg : Group.FG Gamma3 :=
  Group.fg_iff.mpr ⟨{gR, gS}, gamma3_closure_eq_top, by simp⟩

private lemma gR_sq_mat : (gR * gR).1.1 = !![1, 0, 1; 0, 1, 0; 0, 0, 1] := by
  change gamma3RMat * gamma3RMat = _
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [gamma3RMat, Matrix.mul_apply, Fin.sum_univ_three]

private lemma gS_sq_mat : (gS * gS).1.1 = !![1, 0, 4; 0, 1, -1; 0, 0, 1] := by
  change gamma3SMat * gamma3SMat = _
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [gamma3SMat, Matrix.mul_apply, Fin.sum_univ_three]

private lemma trans_mul (x₁ y₁ x₂ y₂ : ℚ) :
    (!![1, 0, x₁; 0, 1, y₁; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℚ) *
      !![1, 0, x₂; 0, 1, y₂; 0, 0, 1] = !![1, 0, x₁ + x₂; 0, 1, y₁ + y₂; 0, 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, add_comm]

private lemma trans_inv_eq {g : Gamma3} {x y : ℚ}
    (hg : g.1.1 = !![1, 0, x; 0, 1, y; 0, 0, 1]) :
    g⁻¹.1.1 = !![1, 0, -x; 0, 1, -y; 0, 0, 1] := by
  have hm : g.1.1 * !![1, 0, -x; 0, 1, -y; 0, 0, 1] = 1 := by
    rw [hg, trans_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hinv : g⁻¹.1.1 * g.1.1 = 1 := by
    change (g⁻¹ * g).1.1 = 1; rw [inv_mul_cancel]; rfl
  calc g⁻¹.1.1 = g⁻¹.1.1 * 1 := (Matrix.mul_one _).symm
    _ = g⁻¹.1.1 * (g.1.1 * !![1, 0, -x; 0, 1, -y; 0, 0, 1]) := by rw [hm]
    _ = (g⁻¹.1.1 * g.1.1) * !![1, 0, -x; 0, 1, -y; 0, 0, 1] := (Matrix.mul_assoc _ _ _).symm
    _ = !![1, 0, -x; 0, 1, -y; 0, 0, 1] := by rw [hinv, Matrix.one_mul]

private lemma trans_mul_g {g₁ g₂ : Gamma3} {x₁ y₁ x₂ y₂ : ℚ}
    (h₁ : g₁.1.1 = !![1, 0, x₁; 0, 1, y₁; 0, 0, 1])
    (h₂ : g₂.1.1 = !![1, 0, x₂; 0, 1, y₂; 0, 0, 1]) :
    (g₁ * g₂).1.1 = !![1, 0, x₁ + x₂; 0, 1, y₁ + y₂; 0, 0, 1] := by
  rw [Subgroup.coe_mul, Units.val_mul, h₁, h₂, trans_mul]

private lemma gR_pow4_mem_commutator : gR ^ 4 ∈ commutator Gamma3 := by
  let a := gR * gR
  let b := gS * gS
  have ha : a.1.1 = !![1, 0, 1; 0, 1, 0; 0, 0, 1] := gR_sq_mat
  have hb : b.1.1 = !![1, 0, 4; 0, 1, -1; 0, 0, 1] := gS_sq_mat
  have ha2 : (a * a).1.1 = !![1, 0, 2; 0, 1, 0; 0, 0, 1] := by
    rw [trans_mul_g ha ha]; norm_num
  have ha4 : ((a * a) * (a * a)).1.1 = !![1, 0, 4; 0, 1, 0; 0, 0, 1] := by
    rw [trans_mul_g ha2 ha2]; norm_num
  have hbi : b⁻¹.1.1 = !![1, 0, -4; 0, 1, 1; 0, 0, 1] := by
    rw [trans_inv_eq hb]; norm_num
  let v₁ := ((a * a) * (a * a)) * b⁻¹
  have hv₁ : v₁.1.1 = !![1, 0, 0; 0, 1, 1; 0, 0, 1] := by
    rw [trans_mul_g ha4 hbi]; norm_num
  have hv₁i : v₁⁻¹.1.1 = !![1, 0, 0; 0, 1, -1; 0, 0, 1] := by
    rw [trans_inv_eq hv₁]; norm_num
  have ha3 : ((a * a) * a).1.1 = !![1, 0, 3; 0, 1, 0; 0, 0, 1] := by
    rw [trans_mul_g ha2 ha]; norm_num
  have ha3i : (((a * a) * a)⁻¹).1.1 = !![1, 0, -3; 0, 1, 0; 0, 0, 1] := by
    rw [trans_inv_eq ha3]; norm_num
  let v₂ := b * ((a * a) * a)⁻¹
  have hv₂ : v₂.1.1 = !![1, 0, 1; 0, 1, -1; 0, 0, 1] := by
    rw [trans_mul_g hb ha3i]; norm_num
  have hv₂i : v₂⁻¹.1.1 = !![1, 0, -1; 0, 1, 1; 0, 0, 1] := by
    rw [trans_inv_eq hv₂]; norm_num
  have hc₁ : ⁅gR, v₁⁆.1.1 = !![1, 0, 0; 0, 1, -2; 0, 0, 1] := by
    rw [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul,
      Units.val_mul, Units.val_mul, Units.val_mul, hv₁, hv₁i]
    change ((gamma3RMat * !![1, 0, 0; 0, 1, 1; 0, 0, 1]) * gamma3RInvMat) *
      !![1, 0, 0; 0, 1, -1; 0, 0, 1] = _
    have h1 : gamma3RMat * !![1, 0, 0; 0, 1, 1; 0, 0, 1] =
        !![1, 0, 1 / 2; 0, -1, -1; 0, 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [gamma3RMat, Matrix.mul_apply, Fin.sum_univ_three]
    have h2 : (!![1, 0, 1 / 2; 0, -1, -1; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℚ) * gamma3RInvMat =
        !![1, 0, 0; 0, 1, -1; 0, 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [gamma3RInvMat, Matrix.mul_apply, Fin.sum_univ_three]
    rw [h1, h2, trans_mul]; norm_num
  have hc₂ : ⁅gS, v₂⁆.1.1 = !![1, 0, -2; 0, 1, 2; 0, 0, 1] := by
    rw [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul,
      Units.val_mul, Units.val_mul, Units.val_mul, hv₂, hv₂i]
    change ((gamma3SMat * !![1, 0, 1; 0, 1, -1; 0, 0, 1]) * gamma3SInvMat) *
      !![1, 0, -1; 0, 1, 1; 0, 0, 1] = _
    have h1 : gamma3SMat * !![1, 0, 1; 0, 1, -1; 0, 0, 1] =
        !![5 / 3, 8 / 3, 1; -2 / 3, -5 / 3, 1 / 2; 0, 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [gamma3SMat, Matrix.mul_apply, Fin.sum_univ_three]
    have h2 : (!![5 / 3, 8 / 3, 1; -2 / 3, -5 / 3, 1 / 2; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℚ) *
        gamma3SInvMat = !![1, 0, -1; 0, 1, 1; 0, 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [gamma3SInvMat, Matrix.mul_apply, Fin.sum_univ_three]
    rw [h1, h2, trans_mul]; norm_num
  have heq : a * a = (⁅gR, v₁⁆ * ⁅gS, v₂⁆)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    apply Subtype.ext; apply Units.ext
    rw [trans_mul_g ha2 (trans_mul_g hc₁ hc₂)]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hpow4 : gR ^ 4 = a * a := by
    dsimp only [a]; rw [show (4 : ℕ) = 2 + 2 by decide, pow_add, pow_two]
  rw [hpow4, heq]
  exact Subgroup.inv_mem _ (Subgroup.mul_mem _
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)))

private lemma gS_pow4_mem_commutator : gS ^ 4 ∈ commutator Gamma3 := by
  let a := gR * gR
  let b := gS * gS
  have ha : a.1.1 = !![1, 0, 1; 0, 1, 0; 0, 0, 1] := gR_sq_mat
  have hb : b.1.1 = !![1, 0, 4; 0, 1, -1; 0, 0, 1] := gS_sq_mat
  have ha2 : (a * a).1.1 = !![1, 0, 2; 0, 1, 0; 0, 0, 1] := by rw [trans_mul_g ha ha]; norm_num
  have ha4 : ((a * a) * (a * a)).1.1 = !![1, 0, 4; 0, 1, 0; 0, 0, 1] := by
    rw [trans_mul_g ha2 ha2]; norm_num
  have ha8 : (((a * a) * (a * a)) * ((a * a) * (a * a))).1.1 = !![1, 0, 8; 0, 1, 0; 0, 0, 1] := by
    rw [trans_mul_g ha4 ha4]; norm_num
  have hb2 : (b * b).1.1 = !![1, 0, 8; 0, 1, -2; 0, 0, 1] := by rw [trans_mul_g hb hb]; norm_num
  have hbi : b⁻¹.1.1 = !![1, 0, -4; 0, 1, 1; 0, 0, 1] := by rw [trans_inv_eq hb]; norm_num
  let v₁ := ((a * a) * (a * a)) * b⁻¹
  have hv₁ : v₁.1.1 = !![1, 0, 0; 0, 1, 1; 0, 0, 1] := by rw [trans_mul_g ha4 hbi]; norm_num
  have hv₁i : v₁⁻¹.1.1 = !![1, 0, 0; 0, 1, -1; 0, 0, 1] := by rw [trans_inv_eq hv₁]; norm_num
  have hc₁ : ⁅gR, v₁⁆.1.1 = !![1, 0, 0; 0, 1, -2; 0, 0, 1] := by
    rw [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul,
      Units.val_mul, Units.val_mul, Units.val_mul, hv₁, hv₁i]
    change ((gamma3RMat * !![1, 0, 0; 0, 1, 1; 0, 0, 1]) * gamma3RInvMat) *
      !![1, 0, 0; 0, 1, -1; 0, 0, 1] = _
    have h1 : gamma3RMat * !![1, 0, 0; 0, 1, 1; 0, 0, 1] =
        !![1, 0, 1 / 2; 0, -1, -1; 0, 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [gamma3RMat, Matrix.mul_apply, Fin.sum_univ_three]
    have h2 : (!![1, 0, 1 / 2; 0, -1, -1; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℚ) * gamma3RInvMat =
        !![1, 0, 0; 0, 1, -1; 0, 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [gamma3RInvMat, Matrix.mul_apply, Fin.sum_univ_three]
    rw [h1, h2, trans_mul]; norm_num
  have heq : b * b = (((a * a) * (a * a)) * ((a * a) * (a * a))) * ⁅gR, v₁⁆ := by
    apply Subtype.ext; apply Units.ext
    rw [hb2, trans_mul_g ha8 hc₁]; norm_num
  have hpow4 : gS ^ 4 = b * b := by
    dsimp only [b]; rw [show (4 : ℕ) = 2 + 2 by decide, pow_add, pow_two]
  have hmem_aa : a * a ∈ commutator Gamma3 := by
    have : a * a = gR ^ 4 := by
      dsimp only [a]; rw [show (4 : ℕ) = 2 + 2 by decide, pow_add, pow_two]
    rw [this]; exact gR_pow4_mem_commutator
  rw [hpow4, heq]
  exact Subgroup.mul_mem _
    (Subgroup.mul_mem _ (Subgroup.mul_mem _ hmem_aa hmem_aa) (Subgroup.mul_mem _ hmem_aa hmem_aa))
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))

/-- `Γ₃` has finite abelianization (every element is of the form `r̄ⁱ s̄ʲ` with `i, j < 4`). -/
theorem gamma3_finite_abelianization : Finite (Abelianization Gamma3) := by
  have hr4 : Abelianization.of gR ^ 4 = 1 := by
    rw [← map_pow, ← MonoidHom.mem_ker, Abelianization.ker_of]
    exact gR_pow4_mem_commutator
  have hs4 : Abelianization.of gS ^ 4 = 1 := by
    rw [← map_pow, ← MonoidHom.mem_ker, Abelianization.ker_of]
    exact gS_pow4_mem_commutator
  let f : Fin 4 × Fin 4 → Abelianization Gamma3 :=
    fun p => Abelianization.of gR ^ p.1.val * Abelianization.of gS ^ p.2.val
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective (s := commutator Gamma3) y
    have hx : x ∈ Subgroup.closure ({gR, gS} : Set Gamma3) := by
      rw [gamma3_closure_eq_top]; trivial
    refine Subgroup.closure_induction (p := fun z _ => ∃ p : Fin 4 × Fin 4,
        f p = Abelianization.of z) ?_ ?_ ?_ ?_ hx
    · rintro z (rfl | rfl)
      · exact ⟨(1, 0), by simp [f]⟩
      · exact ⟨(0, 1), by simp [f]⟩
    · exact ⟨(0, 0), by simp [f]⟩
    · rintro z₁ z₂ _ _ ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩
      refine ⟨(⟨(a₁.val + a₂.val) % 4, Nat.mod_lt _ (by decide)⟩,
        ⟨(b₁.val + b₂.val) % 4, Nat.mod_lt _ (by decide)⟩), ?_⟩
      simp only [f, map_mul, ← h₁, ← h₂]
      have hpow : ∀ (u : Abelianization Gamma3) (m : ℕ), u ^ 4 = 1 → u ^ (m % 4) = u ^ m := by
        intro u m hu4
        have hdiv := Nat.div_add_mod m 4
        conv_rhs => rw [← hdiv, pow_add, pow_mul, hu4, one_pow, one_mul]
      rw [hpow _ _ hr4, hpow _ _ hs4, pow_add, pow_add]
      ac_rfl
    · rintro z _ ⟨⟨a, b⟩, h⟩
      refine ⟨(⟨(4 - a.val) % 4, Nat.mod_lt _ (by decide)⟩,
        ⟨(4 - b.val) % 4, Nat.mod_lt _ (by decide)⟩), ?_⟩
      simp only [f, map_inv, ← h, _root_.mul_inv_rev]
      have hinv : ∀ (u : Abelianization Gamma3) (k : Fin 4), u ^ 4 = 1 →
          u ^ ((4 - k.val) % 4) = (u ^ k.val)⁻¹ := by
        intro u k hu4
        have hdiv := Nat.div_add_mod (4 - k.val) 4
        have h1 : u ^ ((4 - k.val) % 4) = u ^ (4 - k.val) := by
          conv_rhs => rw [← hdiv, pow_add, pow_mul, hu4, one_pow, one_mul]
        rw [h1]
        apply eq_inv_of_mul_eq_one_left
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt k.isLt), hu4]
      rw [hinv _ a hr4, hinv _ b hs4, mul_comm]
  exact Finite.of_surjective f hsurj

/-- Since `Γ₃` is 2-generated and has finite abelianization, `commutator Gamma3` has finite index
in `Γ₃` and is therefore finitely generated by Schreier's lemma. -/
theorem gamma3_fg_commutator : Group.FG (commutator Gamma3) := by
  haveI : Finite (Gamma3 ⧸ commutator Gamma3) := gamma3_finite_abelianization
  haveI : (commutator Gamma3).FiniteIndex := ⟨by
    rw [Subgroup.index_eq_card]
    exact Nat.card_pos.ne'⟩
  exact Subgroup.fg_of_index_ne_zero (commutator Gamma3)

/-! ### Eigenbasis conjugation `Γ̃₃ = C Γ₃ C⁻¹` -/

/-- Change-of-basis matrix diagonalizing the linear part of `r * s`. -/
def conjMat : Matrix (Fin 3) (Fin 3) ℚ :=
  !![2, 4, 0;
     2, -4, 0;
     0, 0, 1]

/-- Inverse of `conjMat`. -/
def conjInvMat : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1 / 4, 1 / 4, 0;
     1 / 8, -1 / 8, 0;
     0, 0, 1]

/-- Conjugation element `C ∈ GL₃(ℚ)`. -/
def conjGL : GeneralLinearGroup (Fin 3) ℚ :=
  ⟨conjMat, conjInvMat, by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [conjMat, conjInvMat, Matrix.mul_apply, Fin.sum_univ_three],
   by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [conjMat, conjInvMat, Matrix.mul_apply, Fin.sum_univ_three]⟩

/-- Conjugated generator `r̃ = C r C⁻¹`. -/
def rTildeMat : Matrix (Fin 3) (Fin 3) ℚ :=
  !![0, 1, 1;
     1, 0, 1;
     0, 0, 1]

/-- Inverse of `rTildeMat`. -/
def rTildeInvMat : Matrix (Fin 3) (Fin 3) ℚ :=
  !![0, 1, -1;
     1, 0, -1;
     0, 0, 1]

/-- Conjugated generator `s̃ = C s C⁻¹`. -/
def sTildeMat : Matrix (Fin 3) (Fin 3) ℚ :=
  !![0, 1 / 3, 2;
     3, 0, 6;
     0, 0, 1]

/-- Inverse of `sTildeMat`. -/
def sTildeInvMat : Matrix (Fin 3) (Fin 3) ℚ :=
  !![0, 1 / 3, -2;
     3, 0, -6;
     0, 0, 1]

/-- `r̃ ∈ GL₃(ℚ)`. -/
def rTilde : GeneralLinearGroup (Fin 3) ℚ :=
  ⟨rTildeMat, rTildeInvMat, by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [rTildeMat, rTildeInvMat, Matrix.mul_apply, Fin.sum_univ_three],
   by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [rTildeMat, rTildeInvMat, Matrix.mul_apply, Fin.sum_univ_three]⟩

/-- `s̃ ∈ GL₃(ℚ)`. -/
def sTilde : GeneralLinearGroup (Fin 3) ℚ :=
  ⟨sTildeMat, sTildeInvMat, by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [sTildeMat, sTildeInvMat, Matrix.mul_apply, Fin.sum_univ_three],
   by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [sTildeMat, sTildeInvMat, Matrix.mul_apply, Fin.sum_univ_three]⟩

lemma conj_gamma3R : conjGL * gamma3R * conjGL⁻¹ = rTilde := by
  apply Units.ext
  change (conjMat * gamma3RMat) * conjInvMat = rTildeMat
  have h1 : conjMat * gamma3RMat = !![2, -4, 1; 2, 4, 1; 0, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [conjMat, gamma3RMat, Matrix.mul_apply, Fin.sum_univ_three]
  rw [h1]
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [conjInvMat, rTildeMat, Matrix.mul_apply, Fin.sum_univ_three]

lemma conj_gamma3S : conjGL * gamma3S * conjGL⁻¹ = sTilde := by
  apply Units.ext
  change (conjMat * gamma3SMat) * conjInvMat = sTildeMat
  have h1 : conjMat * gamma3SMat = !![2 / 3, -4 / 3, 2; 6, 12, 6; 0, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [conjMat, gamma3SMat, Matrix.mul_apply, Fin.sum_univ_three]
  rw [h1]
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [conjInvMat, sTildeMat, Matrix.mul_apply, Fin.sum_univ_three]

/-- The conjugated group `Γ̃₃ = ⟨r̃, s̃⟩ ≤ GL₃(ℚ)`. -/
def Gamma3Tilde : Subgroup (GeneralLinearGroup (Fin 3) ℚ) :=
  Subgroup.closure {rTilde, sTilde}

/-- Group isomorphism `Γ₃ ≃* Γ̃₃` induced by conjugation by `conjGL`. -/
def gamma3EquivTilde : Gamma3 ≃* Gamma3Tilde :=
  (MulAut.conj conjGL).subgroupMap Gamma3 |>.trans (MulEquiv.subgroupCongr (by
    unfold Gamma3 Gamma3Tilde
    rw [MonoidHom.map_closure]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, MulAut.conj_apply]
    constructor
    · rintro ⟨y, rfl | rfl, rfl⟩
      · exact Or.inl conj_gamma3R
      · exact Or.inr conj_gamma3S
    · rintro (rfl | rfl)
      · exact ⟨gamma3R, Or.inl rfl, conj_gamma3R⟩
      · exact ⟨gamma3S, Or.inr rfl, conj_gamma3S⟩))

/-! ### Normal form in `Γ̃₃` -/

/-- Even monomial affine matrix `E(k, u, v)`. -/
def evenMat (k : ℤ) (u v : ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  !![(3 : ℚ) ^ k, 0, u;
     0, (3 : ℚ) ^ (-k), v;
     0, 0, 1]

/-- Odd monomial affine matrix `O(k, u, v)`. -/
def oddMat (k : ℤ) (u v : ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  !![0, (3 : ℚ) ^ k, u;
     (3 : ℚ) ^ (-k), 0, v;
     0, 0, 1]

lemma zpow3_ne_zero (k : ℤ) : (3 : ℚ) ^ k ≠ 0 :=
  zpow_ne_zero k (by norm_num)

lemma zpow3_eq_one_iff (k : ℤ) : (3 : ℚ) ^ k = 1 ↔ k = 0 := by
  constructor
  · intro hk
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [zpow_lt_one_of_neg₀ (by norm_num : (1 : ℚ) < 3) hlt]
    · linarith [one_lt_zpow₀ (by norm_num : (1 : ℚ) < 3) hgt]
  · rintro rfl; simp

lemma evenMat_mul_evenMat (k₁ k₂ : ℤ) (u₁ v₁ u₂ v₂ : ℚ) :
    evenMat k₁ u₁ v₁ * evenMat k₂ u₂ v₂ =
      evenMat (k₁ + k₂) (u₁ + (3 : ℚ) ^ k₁ * u₂) (v₁ + (3 : ℚ) ^ (-k₁) * v₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evenMat, Matrix.mul_apply, Fin.sum_univ_three,
      zpow_add₀ (by norm_num : (3 : ℚ) ≠ 0), neg_add] <;> ring

lemma evenMat_mul_oddMat (k₁ k₂ : ℤ) (u₁ v₁ u₂ v₂ : ℚ) :
    evenMat k₁ u₁ v₁ * oddMat k₂ u₂ v₂ =
      oddMat (k₁ + k₂) (u₁ + (3 : ℚ) ^ k₁ * u₂) (v₁ + (3 : ℚ) ^ (-k₁) * v₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evenMat, oddMat, Matrix.mul_apply, Fin.sum_univ_three,
      zpow_add₀ (by norm_num : (3 : ℚ) ≠ 0), neg_add] <;> ring

lemma oddMat_mul_evenMat (k₁ k₂ : ℤ) (u₁ v₁ u₂ v₂ : ℚ) :
    oddMat k₁ u₁ v₁ * evenMat k₂ u₂ v₂ =
      oddMat (k₁ - k₂) (u₁ + (3 : ℚ) ^ k₁ * v₂) (v₁ + (3 : ℚ) ^ (-k₁) * u₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evenMat, oddMat, Matrix.mul_apply, Fin.sum_univ_three,
      zpow_sub₀ (by norm_num : (3 : ℚ) ≠ 0), zpow_add₀ (by norm_num : (3 : ℚ) ≠ 0),
      sub_eq_add_neg, add_comm] <;> ring

lemma oddMat_mul_oddMat (k₁ k₂ : ℤ) (u₁ v₁ u₂ v₂ : ℚ) :
    oddMat k₁ u₁ v₁ * oddMat k₂ u₂ v₂ =
      evenMat (k₁ - k₂) (u₁ + (3 : ℚ) ^ k₁ * v₂) (v₁ + (3 : ℚ) ^ (-k₁) * u₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evenMat, oddMat, Matrix.mul_apply, Fin.sum_univ_three,
      zpow_sub₀ (by norm_num : (3 : ℚ) ≠ 0), zpow_add₀ (by norm_num : (3 : ℚ) ≠ 0),
      sub_eq_add_neg, add_comm] <;> ring

lemma evenMat_zero_zero : evenMat 0 0 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [evenMat]

lemma evenMat_mul_inv (k : ℤ) (u v : ℚ) :
    evenMat k u v * evenMat (-k) (-((3 : ℚ) ^ (-k) * u)) (-((3 : ℚ) ^ k * v)) = 1 := by
  rw [evenMat_mul_evenMat, add_neg_cancel, ← evenMat_zero_zero]
  have h1 : (3 : ℚ) ^ k * (3 : ℚ) ^ (-k) = 1 := by
    rw [← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
  have h2 : (3 : ℚ) ^ (-k) * (3 : ℚ) ^ k = 1 := by rw [mul_comm, h1]
  congr 1
  · calc u + (3 : ℚ) ^ k * -((3 : ℚ) ^ (-k) * u) = u - ((3 : ℚ) ^ k * (3 : ℚ) ^ (-k)) * u := by ring
      _ = 0 := by rw [h1]; ring
  · calc v + (3 : ℚ) ^ (-k) * -((3 : ℚ) ^ k * v) = v - ((3 : ℚ) ^ (-k) * (3 : ℚ) ^ k) * v := by ring
      _ = 0 := by rw [h2]; ring

lemma oddMat_mul_inv (k : ℤ) (u v : ℚ) :
    oddMat k u v * oddMat k (-((3 : ℚ) ^ k * v)) (-((3 : ℚ) ^ (-k) * u)) = 1 := by
  rw [oddMat_mul_oddMat, sub_self, ← evenMat_zero_zero]
  have h1 : (3 : ℚ) ^ k * (3 : ℚ) ^ (-k) = 1 := by
    rw [← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
  have h2 : (3 : ℚ) ^ (-k) * (3 : ℚ) ^ k = 1 := by rw [mul_comm, h1]
  congr 1
  · calc u + (3 : ℚ) ^ k * -((3 : ℚ) ^ (-k) * u) = u - ((3 : ℚ) ^ k * (3 : ℚ) ^ (-k)) * u := by ring
      _ = 0 := by rw [h1]; ring
  · calc v + (3 : ℚ) ^ (-k) * -((3 : ℚ) ^ k * v) = v - ((3 : ℚ) ^ (-k) * (3 : ℚ) ^ k) * v := by ring
      _ = 0 := by rw [h2]; ring

lemma evenMat_conj_zero (j : ℤ) (uh vh ua va : ℚ) :
    evenMat j uh vh * evenMat 0 ua va * evenMat (-j) (-((3 : ℚ) ^ (-j) * uh)) (-((3 : ℚ) ^ j * vh)) =
      evenMat 0 ((3 : ℚ) ^ j * ua) ((3 : ℚ) ^ (-j) * va) := by
  rw [evenMat_mul_evenMat, evenMat_mul_evenMat, add_zero, add_neg_cancel]
  have h1 : (3 : ℚ) ^ j * (3 : ℚ) ^ (-j) = 1 := by
    rw [← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
  have h2 : (3 : ℚ) ^ (-j) * (3 : ℚ) ^ j = 1 := by rw [mul_comm, h1]
  congr 1
  · calc uh + (3 : ℚ) ^ j * ua + (3 : ℚ) ^ j * -((3 : ℚ) ^ (-j) * uh)
        = (3 : ℚ) ^ j * ua + (1 - (3 : ℚ) ^ j * (3 : ℚ) ^ (-j)) * uh := by ring
      _ = (3 : ℚ) ^ j * ua := by rw [h1]; ring
  · calc vh + (3 : ℚ) ^ (-j) * va + (3 : ℚ) ^ (-j) * -((3 : ℚ) ^ j * vh)
        = (3 : ℚ) ^ (-j) * va + (1 - (3 : ℚ) ^ (-j) * (3 : ℚ) ^ j) * vh := by ring
      _ = (3 : ℚ) ^ (-j) * va := by rw [h2]; ring

lemma evenMat_zero_pow (u v : ℚ) (n : ℕ) :
    evenMat 0 u v ^ n = evenMat 0 (n * u) (n * v) := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [evenMat]
  | succ n ih =>
    rw [pow_succ, ih, evenMat_mul_evenMat]
    ext i j; fin_cases i <;> fin_cases j <;> simp [evenMat] <;> ring

lemma evenMat_pow_topLeft (k : ℤ) (u v : ℚ) (n : ℕ) :
    (evenMat k u v ^ n) 0 0 = (3 : ℚ) ^ (k * n) := by
  have hform : ∀ m : ℕ, ∃ u' v' : ℚ, evenMat k u v ^ m = evenMat (k * m) u' v' := by
    intro m
    induction m with
    | zero => exact ⟨0, 0, by simpa using evenMat_zero_zero.symm⟩
    | succ m ihm =>
      obtain ⟨u', v', hm⟩ := ihm
      refine ⟨u' + (3 : ℚ) ^ (k * m) * u, v' + (3 : ℚ) ^ (-(k * m)) * v, ?_⟩
      rw [pow_succ, hm, evenMat_mul_evenMat]
      push_cast; ring_nf
  obtain ⟨u', v', h⟩ := hform n
  rw [h]; simp [evenMat]

/-- Every element of `Γ̃₃` has the form `E(k, u, v)` or `O(k, u, v)`. -/
def IsGamma3Form (M : Matrix (Fin 3) (Fin 3) ℚ) : Prop :=
  (∃ k : ℤ, ∃ u v : ℚ, M = evenMat k u v) ∨
  (∃ k : ℤ, ∃ u v : ℚ, M = oddMat k u v)

lemma isGamma3Form_of_mem {g : GeneralLinearGroup (Fin 3) ℚ} (hg : g ∈ Gamma3Tilde) :
    IsGamma3Form g.1 := by
  refine Subgroup.closure_induction (p := fun x _ => IsGamma3Form x.1) ?_ ?_ ?_ ?_ hg
  · rintro x (rfl | rfl)
    · right; refine ⟨0, 1, 1, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [rTilde, rTildeMat, oddMat]
    · right; refine ⟨-1, 2, 6, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [sTilde, sTildeMat, oddMat]
  · left; exact ⟨0, 0, 0, evenMat_zero_zero.symm⟩
  · rintro x y _ _ (⟨k₁, u₁, v₁, hx⟩ | ⟨k₁, u₁, v₁, hx⟩)
      (⟨k₂, u₂, v₂, hy⟩ | ⟨k₂, u₂, v₂, hy⟩)
    · left; refine ⟨k₁ + k₂, u₁ + (3 : ℚ) ^ k₁ * u₂, v₁ + (3 : ℚ) ^ (-k₁) * v₂, ?_⟩
      change x.1 * y.1 = _; rw [hx, hy, evenMat_mul_evenMat]
    · right; refine ⟨k₁ + k₂, u₁ + (3 : ℚ) ^ k₁ * u₂, v₁ + (3 : ℚ) ^ (-k₁) * v₂, ?_⟩
      change x.1 * y.1 = _; rw [hx, hy, evenMat_mul_oddMat]
    · right; refine ⟨k₁ - k₂, u₁ + (3 : ℚ) ^ k₁ * v₂, v₁ + (3 : ℚ) ^ (-k₁) * u₂, ?_⟩
      change x.1 * y.1 = _; rw [hx, hy, oddMat_mul_evenMat]
    · left; refine ⟨k₁ - k₂, u₁ + (3 : ℚ) ^ k₁ * v₂, v₁ + (3 : ℚ) ^ (-k₁) * u₂, ?_⟩
      change x.1 * y.1 = _; rw [hx, hy, oddMat_mul_oddMat]
  · rintro x _ (⟨k, u, v, hx⟩ | ⟨k, u, v, hx⟩)
    · left
      refine ⟨-k, -((3 : ℚ) ^ (-k) * u), -((3 : ℚ) ^ k * v), ?_⟩
      have hmul : x.1 * evenMat (-k) (-((3 : ℚ) ^ (-k) * u)) (-((3 : ℚ) ^ k * v)) = 1 := by
        rw [hx, evenMat_mul_inv]
      have := congrArg (fun m => x⁻¹.1 * m) hmul
      simpa [← Matrix.mul_assoc] using this.symm
    · right
      refine ⟨k, -((3 : ℚ) ^ k * v), -((3 : ℚ) ^ (-k) * u), ?_⟩
      have hmul : x.1 * oddMat k (-((3 : ℚ) ^ k * v)) (-((3 : ℚ) ^ (-k) * u)) = 1 := by
        rw [hx, oddMat_mul_inv]
      have := congrArg (fun m => x⁻¹.1 * m) hmul
      simpa [← Matrix.mul_assoc] using this.symm

/-! ### Torsion-freeness via the mod-8 reduction of `ℤ[1/3]` -/

/-- The subring `ℤ[1/3]` realized as `Localization.Away (3 : ℤ)`. -/
abbrev R3 := Localization.Away (3 : ℤ)

/-- Canonical ring homomorphism `ℤ[1/3] →+* ℚ`. -/
noncomputable def r3ToRat : R3 →+* ℚ :=
  IsLocalization.Away.lift (3 : ℤ) (show IsUnit (Int.castRingHom ℚ 3) by norm_num)

/-- Canonical ring homomorphism `ℤ[1/3] →+* ZMod 8`. -/
noncomputable def r3ToMod8 : R3 →+* ZMod 8 :=
  IsLocalization.Away.lift (3 : ℤ) (show IsUnit (Int.castRingHom (ZMod 8) 3) by
    refine ⟨⟨3, 3, by decide, by decide⟩, by decide⟩)

lemma r3ToRat_injective : Function.Injective r3ToRat := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using Localization.induction_on with
  | H p =>
    obtain ⟨a, s⟩ := p
    have hmul : algebraMap ℤ R3 (s : ℤ) * (Localization.mk a s : R3) = algebraMap ℤ R3 a := by
      rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
        Localization.mk_mul, Localization.mk_eq_mk_iff]
      exact Localization.r_iff_exists.mpr ⟨1, by simp [mul_comm]⟩
    have hrat : r3ToRat (algebraMap ℤ R3 a) = 0 := by
      rw [← hmul, map_mul, hx, mul_zero]
    have ha : a = 0 := by
      have : (a : ℚ) = 0 := by simpa [r3ToRat] using hrat
      exact_mod_cast this
    rw [ha, Localization.mk_zero]

/-- `1/3` in `R3 = Localization.Away (3 : ℤ)`. -/
noncomputable def inv3 : R3 :=
  Localization.mk 1 ⟨3, Submonoid.mem_powers 3⟩

lemma inv3_mul_three : inv3 * (3 : R3) = 1 := by
  have h3 : (3 : R3) = Localization.mk 3 1 := by
    rw [Localization.mk_one_eq_algebraMap]; simp
  have h1 : (1 : R3) = Localization.mk 1 1 := by
    rw [Localization.mk_one_eq_algebraMap]; simp
  rw [inv3, h3, Localization.mk_mul, h1]
  change Localization.mk (1 * 3) (⟨3, Submonoid.mem_powers 3⟩ * 1) = Localization.mk 1 1
  rw [Localization.mk_eq_mk_iff]
  exact Localization.r_iff_exists.mpr ⟨1, by simp⟩

lemma three_mul_inv3 : (3 : R3) * inv3 = 1 := by
  rw [mul_comm]; exact inv3_mul_three

lemma r3ToRat_inv3 : r3ToRat inv3 = 1 / 3 := by
  have h : r3ToRat inv3 * (3 : ℚ) = 1 := by
    have := congrArg r3ToRat inv3_mul_three
    simpa [map_mul, map_ofNat, map_one] using this
  linarith

lemma r3ToMod8_inv3 : r3ToMod8 inv3 = (3 : ZMod 8) := by
  have h : r3ToMod8 inv3 * (3 : ZMod 8) = 1 := by
    have := congrArg r3ToMod8 inv3_mul_three
    simpa [map_mul, map_ofNat, map_one] using this
  have h3 : (3 : ZMod 8) * 3 = 1 := by decide
  calc r3ToMod8 inv3 = r3ToMod8 inv3 * ((3 : ZMod 8) * 3) := by rw [h3, mul_one]
    _ = (r3ToMod8 inv3 * 3) * 3 := by rw [mul_assoc]
    _ = 3 := by rw [h, one_mul]

/-- Lift of `r̃` to `GL₃(ℤ[1/3])`. -/
noncomputable def r3Gen : GeneralLinearGroup (Fin 3) R3 :=
  ⟨!![0, 1, 1; 1, 0, 1; 0, 0, 1], !![0, 1, -1; 1, 0, -1; 0, 0, 1],
   by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three],
   by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]⟩

/-- Lift of `s̃` to `GL₃(ℤ[1/3])`. -/
noncomputable def s3Gen : GeneralLinearGroup (Fin 3) R3 :=
  ⟨!![0, inv3, 2; 3, 0, 6; 0, 0, 1], !![0, inv3, -2; 3, 0, -6; 0, 0, 1],
   by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, inv3_mul_three, three_mul_inv3]
    · have : inv3 * -6 = -2 := by
        calc inv3 * -6 = (inv3 * 3) * -2 := by ring
          _ = -2 := by rw [inv3_mul_three, one_mul]
      rw [this]; ring
    · ring
   ,
   by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, inv3_mul_three, three_mul_inv3]
    · have : inv3 * 6 = 2 := by
        calc inv3 * 6 = (inv3 * 3) * 2 := by ring
          _ = 2 := by rw [inv3_mul_three, one_mul]
      rw [this]; ring
    · ring⟩

/-- Subgroup `⟨r3Gen, s3Gen⟩ ≤ GL₃(ℤ[1/3])`. -/
noncomputable def Gamma3R3 : Subgroup (GeneralLinearGroup (Fin 3) R3) :=
  Subgroup.closure {r3Gen, s3Gen}

lemma map_r3ToRat_r3Gen : GeneralLinearGroup.map r3ToRat r3Gen = rTilde := by
  apply Units.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp [GeneralLinearGroup.map, r3Gen, rTilde, rTildeMat]

lemma map_r3ToRat_s3Gen : GeneralLinearGroup.map r3ToRat s3Gen = sTilde := by
  apply Units.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [GeneralLinearGroup.map, s3Gen, sTilde, sTildeMat, r3ToRat_inv3, map_ofNat]

/-- Group isomorphism `Gamma3R3 ≃* Gamma3Tilde`. -/
noncomputable def gamma3R3EquivTilde : Gamma3R3 ≃* Gamma3Tilde := by
  refine MulEquiv.ofBijective
    (((GeneralLinearGroup.map r3ToRat).comp Gamma3R3.subtype).codRestrict Gamma3Tilde ?_) ⟨?_, ?_⟩
  · intro x
    refine Subgroup.closure_induction (p := fun y _ =>
        GeneralLinearGroup.map r3ToRat y ∈ Gamma3Tilde) ?_ ?_ ?_ ?_ x.2
    · rintro y (rfl | rfl)
      · rw [map_r3ToRat_r3Gen]; exact Subgroup.subset_closure (by simp)
      · rw [map_r3ToRat_s3Gen]; exact Subgroup.subset_closure (by simp)
    · simp
    · intro a b _ _ ha hb; rw [map_mul]; exact Subgroup.mul_mem _ ha hb
    · intro a _ ha; rw [map_inv]; exact Subgroup.inv_mem _ ha
  · intro x y hxy
    apply Subtype.ext; apply Units.ext; ext i j
    exact r3ToRat_injective (congrArg (fun z : Gamma3Tilde => z.1.1 i j) hxy)
  · intro y
    refine Subgroup.closure_induction (p := fun z hz => ∃ x : Gamma3R3,
        (((GeneralLinearGroup.map r3ToRat).comp Gamma3R3.subtype).codRestrict Gamma3Tilde _) x =
          ⟨z, hz⟩) ?_ ?_ ?_ ?_ y.2
    · rintro z (rfl | rfl)
      · exact ⟨⟨r3Gen, Subgroup.subset_closure (by simp)⟩, Subtype.ext map_r3ToRat_r3Gen⟩
      · exact ⟨⟨s3Gen, Subgroup.subset_closure (by simp)⟩, Subtype.ext map_r3ToRat_s3Gen⟩
    · exact ⟨1, by simp⟩
    · rintro a b _ _ ⟨x, hx⟩ ⟨w, hw⟩
      refine ⟨x * w, Subtype.ext ?_⟩
      change GeneralLinearGroup.map r3ToRat (x.1 * w.1) = a * b
      rw [map_mul]
      exact congrArg₂ (· * ·) (congrArg Subtype.val hx) (congrArg Subtype.val hw)
    · rintro a _ ⟨x, hx⟩
      refine ⟨x⁻¹, Subtype.ext ?_⟩
      change GeneralLinearGroup.map r3ToRat x.1⁻¹ = a⁻¹
      rw [map_inv]
      exact congrArg Inv.inv (congrArg Subtype.val hx)

/-- Compact 6-tuple representation of an affine `3 × 3` matrix over `ZMod 8`. -/
structure Aff8 where
  /-- Top-left linear entry `(0, 0)` mod 8. -/
  a : ZMod 8
  /-- Top-right linear entry `(0, 1)` mod 8. -/
  b : ZMod 8
  /-- First translation coordinate `(0, 2)` mod 8. -/
  u : ZMod 8
  /-- Bottom-left linear entry `(1, 0)` mod 8. -/
  c : ZMod 8
  /-- Bottom-right linear entry `(1, 1)` mod 8. -/
  d : ZMod 8
  /-- Second translation coordinate `(1, 2)` mod 8. -/
  v : ZMod 8
  deriving DecidableEq

/-- Multiplication of `Aff8` matching `3 × 3` matrix multiplication. -/
def Aff8.mul (x y : Aff8) : Aff8 :=
  ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d, x.a * y.u + x.b * y.v + x.u,
   x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d, x.c * y.u + x.d * y.v + x.v⟩

/-- Convert an `Aff8` to a `3 × 3` matrix over `ZMod 8`. -/
def Aff8.toMat (x : Aff8) : Matrix (Fin 3) (Fin 3) (ZMod 8) :=
  !![x.a, x.b, x.u; x.c, x.d, x.v; 0, 0, 1]

lemma Aff8.toMat_mul (x y : Aff8) : (x.mul y).toMat = x.toMat * y.toMat := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Aff8.mul, Aff8.toMat, Matrix.mul_apply, Fin.sum_univ_three]

/-- The 4-family mod-8 invariant satisfied by all elements of `Γ̃₃` reduced modulo 8. -/
def IsMod8Inv (x : Aff8) : Prop :=
  (x.a = 1 ∧ x.b = 0 ∧ x.c = 0 ∧ x.d = 1 ∧ x.v = x.u ∧ 4 * x.u = 0) ∨
  (x.a = 3 ∧ x.b = 0 ∧ x.c = 0 ∧ x.d = 3 ∧ x.v = x.u + 4 ∧ 4 * x.u = 4) ∨
  (x.a = 0 ∧ x.b = 1 ∧ x.c = 1 ∧ x.d = 0 ∧ x.v = x.u ∧ 4 * x.u = 4) ∨
  (x.a = 0 ∧ x.b = 3 ∧ x.c = 3 ∧ x.d = 0 ∧ x.v = x.u + 4 ∧ 4 * x.u = 0)

private lemma zmod8_mul4_eq {u : ZMod 8} (h : 4 * u = 0) : 4 * (3 * u) = 0 := by
  calc 4 * (3 * u) = 3 * (4 * u) := by ring
    _ = 0 := by rw [h, mul_zero]

private lemma zmod8_mul4_eq4 {u : ZMod 8} (h : 4 * u = 4) : 4 * (3 * u) = 4 := by
  calc 4 * (3 * u) = 3 * (4 * u) := by ring
    _ = 3 * 4 := by rw [h]
    _ = 4 := by decide

private lemma isMod8Inv_closed_mul {x y : Aff8} (hx : IsMod8Inv x) (hy : IsMod8Inv y) :
    IsMod8Inv (x.mul y) := by
  have h33 : (3 : ZMod 8) * 3 = 1 := by decide
  have h44 : (4 : ZMod 8) + 4 = 0 := by decide
  have h34 : (3 : ZMod 8) * 4 = 4 := by decide
  have h16 : (4 : ZMod 8) * 4 = 0 := by decide
  rcases hx with ⟨ha, hb, hc, hd, hv, hu⟩ | ⟨ha, hb, hc, hd, hv, hu⟩ |
      ⟨ha, hb, hc, hd, hv, hu⟩ | ⟨ha, hb, hc, hd, hv, hu⟩ <;>
  rcases hy with ⟨ha', hb', hc', hd', hv', hu'⟩ | ⟨ha', hb', hc', hd', hv', hu'⟩ |
      ⟨ha', hb', hc', hd', hv', hu'⟩ | ⟨ha', hb', hc', hd', hv', hu'⟩
  · left; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Aff8.mul, ha, hb, hc, hd, hv, ha', hb', hc', hd', hv']
    rw [mul_add, hu', hu, add_zero]
  · right; left; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Aff8.mul, ha, hb, hc, hd, hv, ha', hb', hc', hd', hv']
    · ring
    · rw [mul_add, hu', hu, add_zero]
  · right; right; left; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Aff8.mul, ha, hb, hc, hd, hv, ha', hb', hc', hd', hv']
    rw [mul_add, hu', hu, add_zero]
  · right; right; right; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Aff8.mul, ha, hb, hc, hd, hv, ha', hb', hc', hd', hv']
    · ring
    · rw [mul_add, hu', hu, add_zero]
  · right; left; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Aff8.mul, ha, hb, hc, hd, hv, ha', hb', hc', hd', hv']
    · ring
    · rw [mul_add, zmod8_mul4_eq hu', hu, zero_add]
  · left; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Aff8.mul, ha, hb, hc, hd, hv, ha', hb', hc', hd', hv', h33]
    · calc 3 * (y.u + 4) + (x.u + 4) = 3 * y.u + x.u + (3 * 4 + 4) := by ring
        _ = 3 * y.u + x.u + (4 + 4) := by rw [h34]
        _ = 3 * y.u + x.u := by rw [h44, add_zero]
    · rw [mul_add, zmod8_mul4_eq4 hu', hu, h44]
  · right; right; right; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Aff8.mul, ha, hb, hc, hd, hv, ha', hb', hc', hd', hv']
    · ring
    · rw [mul_add, zmod8_mul4_eq4 hu', hu, h44]
  · right; right; left; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Aff8.mul, ha, hb, hc, hd, hv, ha', hb', hc', hd', hv', h33]
    · calc 3 * (y.u + 4) + (x.u + 4) = 3 * y.u + x.u + (3 * 4 + 4) := by ring
        _ = 3 * y.u + x.u + (4 + 4) := by rw [h34]
        _ = 3 * y.u + x.u := by rw [h44, add_zero]
    · rw [mul_add, zmod8_mul4_eq hu', hu, zero_add]
  · right; right; left; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Aff8.mul, ha, hb, hc, hd, hv, ha', hb', hc', hd', hv']
    rw [mul_add, hu', hu, zero_add]
  · right; right; right; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Aff8.mul, ha, hb, hc, hd, hv, ha', hb', hc', hd', hv']
    · calc y.u + x.u = y.u + x.u + (4 + 4) := by rw [h44, add_zero]
        _ = y.u + 4 + x.u + 4 := by ring
    · rw [mul_add, mul_add, hu', h16, add_zero, hu, h44]
  · left; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Aff8.mul, ha, hb, hc, hd, hv, ha', hb', hc', hd', hv']
    rw [mul_add, hu', hu, h44]
  · right; left; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Aff8.mul, ha, hb, hc, hd, hv, ha', hb', hc', hd', hv']
    · calc y.u + x.u = y.u + x.u + (4 + 4) := by rw [h44, add_zero]
        _ = y.u + 4 + x.u + 4 := by ring
    · rw [mul_add, mul_add, hu', h16, add_zero, hu, zero_add]
  · right; right; right; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Aff8.mul, ha, hb, hc, hd, hv, ha', hb', hc', hd', hv']
    · ring
    · rw [mul_add, zmod8_mul4_eq hu', hu, add_zero]
  · right; right; left; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Aff8.mul, ha, hb, hc, hd, hv, ha', hb', hc', hd', hv', h33]
    · calc 3 * y.u + (x.u + 4) = 3 * y.u + x.u + 4 := by ring
        _ = 3 * y.u + 3 * 4 + x.u := by rw [h34]; ring
        _ = 3 * (y.u + 4) + x.u := by ring
    · calc 4 * (3 * (y.u + 4) + x.u) = 4 * (3 * y.u) + 3 * (4 * 4) + 4 * x.u := by ring
        _ = 4 + 3 * 0 + 0 := by rw [zmod8_mul4_eq4 hu', h16, hu]
        _ = 4 := by ring
  · right; left; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Aff8.mul, ha, hb, hc, hd, hv, ha', hb', hc', hd', hv']
    · ring
    · rw [mul_add, zmod8_mul4_eq4 hu', hu, add_zero]
  · left; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Aff8.mul, ha, hb, hc, hd, hv, ha', hb', hc', hd', hv', h33]
    · calc 3 * y.u + (x.u + 4) = 3 * y.u + x.u + 4 := by ring
        _ = 3 * y.u + 3 * 4 + x.u := by rw [h34]; ring
        _ = 3 * (y.u + 4) + x.u := by ring
    · calc 4 * (3 * (y.u + 4) + x.u) = 4 * (3 * y.u) + 3 * (4 * 4) + 4 * x.u := by ring
        _ = 0 + 3 * 0 + 0 := by rw [zmod8_mul4_eq hu', h16, hu]
        _ = 0 := by ring

private lemma isMod8Inv_closed_inv {x : Aff8} (hx : IsMod8Inv x) :
    ∃ y : Aff8, IsMod8Inv y ∧ x.mul y = ⟨1, 0, 0, 0, 1, 0⟩ := by
  have h33 : (3 : ZMod 8) * 3 = 1 := by decide
  have h44 : (4 : ZMod 8) + 4 = 0 := by decide
  have h34 : (3 : ZMod 8) * 4 = 4 := by decide
  have hneg4 : -(4 : ZMod 8) = 4 := by decide
  have h16 : (4 : ZMod 8) * 4 = 0 := by decide
  rcases hx with ⟨ha, hb, hc, hd, hv, hu⟩ | ⟨ha, hb, hc, hd, hv, hu⟩ |
      ⟨ha, hb, hc, hd, hv, hu⟩ | ⟨ha, hb, hc, hd, hv, hu⟩
  · refine ⟨⟨1, 0, -x.u, 0, 1, -x.u⟩, Or.inl ⟨rfl, rfl, rfl, rfl, rfl, by rw [mul_neg, hu, neg_zero]⟩, ?_⟩
    simp [Aff8.mul, ha, hb, hc, hd, hv]
  · refine ⟨⟨3, 0, -(3 * x.u), 0, 3, -(3 * x.u) + 4⟩,
      Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, by rw [mul_neg, zmod8_mul4_eq4 hu, hneg4]⟩), ?_⟩
    simp only [Aff8.mul, ha, hb, hc, hd, hv, h33, mul_zero, zero_mul, add_zero, zero_add]
    congr 1
    · calc 3 * -(3 * x.u) + x.u = -(3 * 3) * x.u + x.u := by ring
        _ = -1 * x.u + x.u := by rw [h33]
        _ = 0 := by ring
    · calc 3 * (-(3 * x.u) + 4) + (x.u + 4) = -(3 * 3) * x.u + x.u + (3 * 4 + 4) := by ring
        _ = -1 * x.u + x.u + (4 + 4) := by rw [h33, h34]
        _ = 0 := by rw [h44]; ring
  · refine ⟨⟨0, 1, -x.u, 1, 0, -x.u⟩,
      Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, by rw [mul_neg, hu, hneg4]⟩)), ?_⟩
    simp [Aff8.mul, ha, hb, hc, hd, hv]
  · refine ⟨⟨0, 3, -(3 * x.u) + 4, 3, 0, -(3 * x.u)⟩,
      Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl,
        by calc -(3 * x.u) = -(3 * x.u) + (4 + 4) := by rw [h44, add_zero]
            _ = -(3 * x.u) + 4 + 4 := by ring,
        by rw [mul_add, mul_neg, zmod8_mul4_eq hu, neg_zero, h16, add_zero]⟩)), ?_⟩
    simp only [Aff8.mul, ha, hb, hc, hd, hv, h33, mul_zero, zero_mul, add_zero, zero_add]
    congr 1
    · calc 3 * -(3 * x.u) + x.u = -(3 * 3) * x.u + x.u := by ring
        _ = -1 * x.u + x.u := by rw [h33]
        _ = 0 := by ring
    · calc 3 * (-(3 * x.u) + 4) + (x.u + 4) = -(3 * 3) * x.u + x.u + (3 * 4 + 4) := by ring
        _ = -1 * x.u + x.u + (4 + 4) := by rw [h33, h34]
        _ = 0 := by rw [h44]; ring

private lemma isMod8Inv_odd_sq_ne_one {x : Aff8} (hx : IsMod8Inv x) (h0 : x.a = 0) :
    x.mul x ≠ ⟨1, 0, 0, 0, 1, 0⟩ := by
  intro hsq
  have hu0 : (x.mul x).u = 0 := congrArg Aff8.u hsq
  rcases hx with ⟨ha, _, _, _, _, _⟩ | ⟨ha, _, _, _, _, _⟩ |
      ⟨ha, hb, hc, hd, hv, hu⟩ | ⟨ha, hb, hc, hd, hv, hu⟩
  · rw [ha] at h0; exact absurd h0 (by decide)
  · rw [ha] at h0; exact absurd h0 (by decide)
  · simp only [Aff8.mul, ha, hb, hv, zero_mul, one_mul, zero_add] at hu0
    have h4 : (4 : ZMod 8) * x.u = 0 := by
      calc (4 : ZMod 8) * x.u = 2 * (x.u + x.u) := by ring
        _ = 0 := by rw [hu0, mul_zero]
    rw [hu] at h4; exact absurd h4 (by decide)
  · simp only [Aff8.mul, ha, hb, hv, zero_mul, zero_add] at hu0
    have h4 : (4 : ZMod 8) = 0 := by
      have h34 : (3 : ZMod 8) * 4 = 4 := by decide
      calc (4 : ZMod 8) = 4 * x.u + 3 * 4 := by rw [hu, h34, zero_add]
        _ = 3 * (x.u + 4) + x.u := by ring
        _ = 0 := hu0
    exact absurd h4 (by decide)

lemma map_r3ToMod8_mem_isMod8Inv {g : GeneralLinearGroup (Fin 3) R3} (hg : g ∈ Gamma3R3) :
    ∃ x : Aff8, IsMod8Inv x ∧ (GeneralLinearGroup.map r3ToMod8 g).1 = x.toMat := by
  refine Subgroup.closure_induction (p := fun y _ =>
      ∃ x : Aff8, IsMod8Inv x ∧ (GeneralLinearGroup.map r3ToMod8 y).1 = x.toMat) ?_ ?_ ?_ ?_ hg
  · rintro y (rfl | rfl)
    · refine ⟨⟨0, 1, 1, 1, 0, 1⟩, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, by decide⟩)), ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [GeneralLinearGroup.map, r3Gen, Aff8.toMat]
    · refine ⟨⟨0, 3, 2, 3, 0, 6⟩,
        Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, by decide, by decide⟩)), ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [GeneralLinearGroup.map, s3Gen, Aff8.toMat, r3ToMod8_inv3, map_ofNat]
  · refine ⟨⟨1, 0, 0, 0, 1, 0⟩, Or.inl ⟨rfl, rfl, rfl, rfl, rfl, by decide⟩, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [Aff8.toMat]
  · rintro a b _ _ ⟨xa, hxa, ha⟩ ⟨xb, hxb, hb⟩
    refine ⟨xa.mul xb, isMod8Inv_closed_mul hxa hxb, ?_⟩
    rw [map_mul, Aff8.toMat_mul]
    change (GeneralLinearGroup.map r3ToMod8 a).1 * (GeneralLinearGroup.map r3ToMod8 b).1 = _
    rw [ha, hb]
  · rintro a _ ⟨xa, hxa, ha⟩
    obtain ⟨y, hy, hmul⟩ := isMod8Inv_closed_inv hxa
    refine ⟨y, hy, ?_⟩
    have h1 : xa.toMat * y.toMat = 1 := by
      rw [← Aff8.toMat_mul, hmul]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Aff8.toMat]
    have h2 : (GeneralLinearGroup.map r3ToMod8 a⁻¹).1 * (GeneralLinearGroup.map r3ToMod8 a).1 = 1 := by
      change ((GeneralLinearGroup.map r3ToMod8 a⁻¹) * (GeneralLinearGroup.map r3ToMod8 a)).1 = 1
      rw [← map_mul, inv_mul_cancel, map_one]; rfl
    calc (GeneralLinearGroup.map r3ToMod8 a⁻¹).1
        = (GeneralLinearGroup.map r3ToMod8 a⁻¹).1 * (xa.toMat * y.toMat) := by rw [h1, Matrix.mul_one]
      _ = ((GeneralLinearGroup.map r3ToMod8 a⁻¹).1 * (GeneralLinearGroup.map r3ToMod8 a).1) * y.toMat := by
          rw [ha, Matrix.mul_assoc]
      _ = y.toMat := by rw [h2, Matrix.one_mul]

/-- `Γ̃₃` is torsion-free. -/
theorem gamma3Tilde_torsionFree : IsMulTorsionFree Gamma3Tilde := by
  refine isMulTorsionFree_of_pow_eq_one fun g n hn hgn => ?_
  have h1 : (g.1.1 : Matrix (Fin 3) (Fin 3) ℚ) ^ n = 1 := by
    have := congrArg (fun x : Gamma3Tilde => x.1.1) hgn
    simpa using this
  rcases isGamma3Form_of_mem g.2 with ⟨k, u, v, hM⟩ | ⟨k, u, v, hM⟩
  · have h00 : (3 : ℚ) ^ (k * (n : ℤ)) = 1 := by
      have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ => M 0 0) h1
      rw [hM, evenMat_pow_topLeft] at this
      simpa using this
    have hk : k = 0 := (mul_eq_zero.mp ((zpow3_eq_one_iff _).mp h00)).resolve_right (by exact_mod_cast hn)
    subst hk
    rw [hM, evenMat_zero_pow] at h1
    have hu : u = 0 := by
      have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ => M 0 2) h1
      simp only [evenMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 2)] at this
      exact (mul_eq_zero.mp this).resolve_left (by exact_mod_cast hn)
    have hv : v = 0 := by
      have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ => M 1 2) h1
      simp only [evenMat, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 2)] at this
      exact (mul_eq_zero.mp this).resolve_left (by exact_mod_cast hn)
    apply Subtype.ext; apply Units.ext; rw [hM, hu, hv]; exact evenMat_zero_zero
  · have hsq_pow : (g ^ 2) ^ n = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hgn, one_pow]
    have hsq_mat : (g ^ 2).1.1 = evenMat 0 (u + (3 : ℚ) ^ k * v) (v + (3 : ℚ) ^ (-k) * u) := by
      rw [pow_two]; change g.1.1 * g.1.1 = _
      rw [hM, oddMat_mul_oddMat, sub_self]
    have hsq1 : (g ^ 2).1.1 ^ n = 1 := by
      have := congrArg (fun x : Gamma3Tilde => x.1.1) hsq_pow
      simpa using this
    rw [hsq_mat, evenMat_zero_pow] at hsq1
    have hu : u + (3 : ℚ) ^ k * v = 0 := by
      have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ => M 0 2) hsq1
      simp only [evenMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 2)] at this
      exact (mul_eq_zero.mp this).resolve_left (by exact_mod_cast hn)
    have hv : v + (3 : ℚ) ^ (-k) * u = 0 := by
      have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ => M 1 2) hsq1
      simp only [evenMat, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 2)] at this
      exact (mul_eq_zero.mp this).resolve_left (by exact_mod_cast hn)
    have hg2 : g ^ 2 = 1 := by
      apply Subtype.ext; apply Units.ext; rw [hsq_mat, hu, hv]; exact evenMat_zero_zero
    let g3 : Gamma3R3 := gamma3R3EquivTilde.symm g
    have hg3_sq : g3 ^ 2 = 1 := by
      apply gamma3R3EquivTilde.injective; simp [g3, hg2]
    have hg3_00 : g3.1.1 0 0 = 0 := by
      apply r3ToRat_injective
      have hrat : r3ToRat (g3.1.1 0 0) = g.1.1 0 0 :=
        congrArg (fun x : Gamma3Tilde => x.1.1 0 0) (gamma3R3EquivTilde.apply_symm_apply g)
      rw [hrat, hM, map_zero]; simp [oddMat]
    obtain ⟨x8, hx8, hM8⟩ := map_r3ToMod8_mem_isMod8Inv g3.2
    have hx8_a : x8.a = 0 := by
      have := congrArg (fun M : Matrix (Fin 3) (Fin 3) (ZMod 8) => M 0 0) hM8
      change r3ToMod8 (g3.1.1 0 0) = x8.a at this
      rw [hg3_00, map_zero] at this
      exact this.symm
    have hx8_sq : x8.mul x8 = ⟨1, 0, 0, 0, 1, 0⟩ := by
      have hsqM : (x8.mul x8).toMat = (⟨1, 0, 0, 0, 1, 0⟩ : Aff8).toMat := by
        rw [Aff8.toMat_mul, ← hM8]
        have h1 : ((GeneralLinearGroup.map r3ToMod8 g3.1) ^ 2).1 = 1 := by
          rw [← map_pow]
          have : g3.1 ^ 2 = 1 := congrArg Subtype.val hg3_sq
          rw [this, map_one]; rfl
        have h2 : (⟨1, 0, 0, 0, 1, 0⟩ : Aff8).toMat = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [Aff8.toMat]
        rw [h2]; simpa [pow_two] using h1
      have ha := congrArg (fun M => M 0 0) hsqM
      have hb := congrArg (fun M => M 0 1) hsqM
      have hu' := congrArg (fun M => M 0 2) hsqM
      have hc := congrArg (fun M => M 1 0) hsqM
      have hd := congrArg (fun M => M 1 1) hsqM
      have hv' := congrArg (fun M => M 1 2) hsqM
      cases hxx : x8.mul x8
      simp only [hxx, Aff8.toMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at ha hb hu' hc hd hv'
      simp [ha, hb, hu', hc, hd, hv']
    exact False.elim (isMod8Inv_odd_sq_ne_one hx8 hx8_a hx8_sq)

/-- `Γ₃` is torsion-free. -/
theorem gamma3_torsionFree : IsMulTorsionFree Gamma3 :=
  isMulTorsionFree_of_pow_eq_one fun g n hn hgn => by
    haveI : IsMulTorsionFree Gamma3Tilde := gamma3Tilde_torsionFree
    apply gamma3EquivTilde.injective
    rw [map_one]
    exact (pow_eq_one_iff_left hn).mp (by rw [← map_pow, hgn, map_one])

end AmenUP.Gamma3Proof
