module

public import Order.Flagship2.RotationCeiling
public import Order.UnitGen.AffineModel
public import Order.UnitGen.MultiGlide
public import Order.UnitGen.TreeWidth

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Theorem D: irreducible 4D signature-`(2, 2)` unit-collision separation

This file proves `UnitGen.Proofs.Irred4D.separation`: the explicit affine subgroup
`UnitGen.Irred4D.G ≤ Equiv.Perm (Fin 4 → ℤ)` is torsion-free, has exact collision capacity
`κ(G) = 2` (hence fails `UniqueProds` and has `mUnit G ≠ ⊤`), yet `R[G]` has only trivial units
over every commutative integral domain `R` via irrational real eigenforms in `ℤ[(1 + √5)/2]`.
-/

@[expose] public section

namespace UnitGen.Proofs.Irred4D

open Finset Flagship2.TwoGlide Matrix UnitGen UnitGen.Irred4D UnitGen.MultiGlide
open scoped Pointwise

universe v

/-! ### Subgroup membership and mod-2 affine structure -/

private theorem matS_mod2 : matS.map (Int.castRingHom (ZMod 2)) = 1 := by
  ext r c; fin_cases r <;> fin_cases c <;> decide

private theorem matT_mod2 : matT.map (Int.castRingHom (ZMod 2)) = 1 := by
  ext r c; fin_cases r <;> fin_cases c <;> decide

private theorem G_le_congr2Affine : Irred4D.G ≤ congr2AffineSubgroup 4 := by
  rw [Irred4D.G, Subgroup.closure_le]
  rintro g ((rfl | rfl) | ⟨v, rfl⟩)
  · exact affineGlide_mem_congr2Affine matS_sq matS_vecS matS_mod2
  · exact affineGlide_mem_congr2Affine matT_sq matT_vecT matT_mod2
  · exact evenTrans_mem_congr2Affine v

private def toAff (g : Irred4D.G) : congr2AffineSubgroup 4 :=
  ⟨g.1, G_le_congr2Affine g.2⟩

private def toAffHom : Irred4D.G →* congr2AffineSubgroup 4 where
  toFun := toAff
  map_one' := rfl
  map_mul' _ _ := rfl

private def genSG : Irred4D.G :=
  ⟨genS, Subgroup.subset_closure (.inl (.inl rfl))⟩

private def genTG : Irred4D.G :=
  ⟨genT, Subgroup.subset_closure (.inl (.inr rfl))⟩

private def transG (v : Fin 4 → ℤ) : Irred4D.G :=
  ⟨evenTrans v, Subgroup.subset_closure (.inr ⟨v, rfl⟩)⟩

/-! ### Faithfulness of the linear representation `DihedralGroup 0 →* Matrix (Fin 4) (Fin 4) ℤ` -/

private def evalMatCox : UniversalCoxeter (Fin 2) →* Matrix (Fin 4) (Fin 4) ℤ :=
  Monoid.CoprodI.lift fun i ↦
    { toFun := fun g ↦
        if Multiplicative.toAdd g = 0 then 1
        else if i = 0 then matS else matT
      map_one' := by simp
      map_mul' := fun a b ↦ by
        have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        have h10 : (1 : ZMod 2) ≠ 0 := by decide
        rcases hz (Multiplicative.toAdd a) with ha | ha <;>
          rcases hz (Multiplicative.toAdd b) with hb | hb <;>
          fin_cases i
        · simp [ha, hb, toAdd_mul]
        · simp [ha, hb, toAdd_mul]
        · simp [ha, hb, toAdd_mul, h10]
        · simp [ha, hb, toAdd_mul, h10]
        · simp [ha, hb, toAdd_mul, h10]
        · simp [ha, hb, toAdd_mul, h10]
        · simp [ha, hb, toAdd_mul, h11, h10, matS_sq]
        · simp [ha, hb, toAdd_mul, h11, h10, matT_sq] }

/-- Linear representation `DihedralGroup 0 →* Matrix (Fin 4) (Fin 4) ℤ` sending
`sr 0 ↦ matS` and `sr 1 ↦ matT`. -/
private def evalMat : DihedralGroup 0 →* Matrix (Fin 4) (Fin 4) ℤ :=
  evalMatCox.comp dihedralEquivUniversalCoxeter.toMonoidHom

private theorem evalMat_sr0 : evalMat (DihedralGroup.sr 0) = matS := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  change evalMatCox (dihedralEquivUniversalCoxeter (DihedralGroup.sr 0)) = matS
  rw [dihedralEquivUniversalCoxeter_sr0]
  simp [evalMatCox, universalGen, h10]

private theorem evalMat_sr1 : evalMat (DihedralGroup.sr 1) = matT := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  change evalMatCox (dihedralEquivUniversalCoxeter (DihedralGroup.sr 1)) = matT
  rw [dihedralEquivUniversalCoxeter_sr1]
  simp [evalMatCox, universalGen, h10]

private theorem evalMat_r1 : evalMat (DihedralGroup.r 1) = matS * matT := by
  have hr1 : (DihedralGroup.r 1 : DihedralGroup 0) = DihedralGroup.sr 0 * DihedralGroup.sr 1 := rfl
  rw [hr1, map_mul, evalMat_sr0, evalMat_sr1]

/-- Every entry of `matS * matT` is nonnegative and every diagonal entry is at least `3`,
forcing `(matS * matT) ^ m ≠ 1` for all `m ≥ 1`. -/
private theorem matST_pow_ne_one {m : ℕ} (hm : 0 < m) : (matS * matT) ^ m ≠ 1 := by
  set R := matS * matT
  have hnn : ∀ i j : Fin 4, 0 ≤ R i j := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [R, matS, matT]
  have hdiag : ∀ i : Fin 4, 3 ≤ R i i := by
    intro i; fin_cases i <;> simp [R, matS, matT]
  have hgrow : ∀ k : ℕ, ∀ i : Fin 4, (3 : ℤ) ^ k ≤ (R ^ k *ᵥ fun _ ↦ (1 : ℤ)) i := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ k ih =>
      intro i
      rw [pow_succ' R k, ← mulVec_mulVec]
      have hterm : R i i * (R ^ k *ᵥ fun _ ↦ (1 : ℤ)) i ≤ (R *ᵥ (R ^ k *ᵥ fun _ ↦ (1 : ℤ))) i := by
        change R i i * (R ^ k *ᵥ fun _ ↦ (1 : ℤ)) i ≤
          ∑ j : Fin 4, R i j * (R ^ k *ᵥ fun _ ↦ (1 : ℤ)) j
        refine Finset.single_le_sum (f := fun j : Fin 4 ↦ R i j * (R ^ k *ᵥ fun _ ↦ (1 : ℤ)) j)
          (fun j _ ↦ ?_) (Finset.mem_univ i)
        have hpos : (0 : ℤ) ≤ (R ^ k *ᵥ fun _ ↦ (1 : ℤ)) j := le_trans (by positivity) (ih j)
        exact mul_nonneg (hnn i j) hpos
      have hpos_i : (0 : ℤ) ≤ (R ^ k *ᵥ fun _ ↦ (1 : ℤ)) i := le_trans (by positivity) (ih i)
      calc (3 : ℤ) ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ']
        _ ≤ 3 * (R ^ k *ᵥ fun _ ↦ (1 : ℤ)) i := mul_le_mul_of_nonneg_left (ih i) (by norm_num)
        _ ≤ R i i * (R ^ k *ᵥ fun _ ↦ (1 : ℤ)) i := mul_le_mul_of_nonneg_right (hdiag i) hpos_i
        _ ≤ (R *ᵥ (R ^ k *ᵥ fun _ ↦ (1 : ℤ))) i := hterm
  intro h1
  have h0 := hgrow m 0
  rw [h1, one_mulVec] at h0
  have h3m : (3 : ℤ) ≤ 3 ^ m := by
    calc (3 : ℤ) = 3 ^ 1 := (pow_one 3).symm
      _ ≤ 3 ^ m := pow_le_pow_right₀ (by norm_num) hm
  omega

private theorem evalMat_injective : Function.Injective evalMat := by
  -- Every `sr k` is conjugate in `DihedralGroup 0` to `sr 0` or `sr 1`, so its trace is `0 ≠ 4`.
  have htr_conj : ∀ (g x : DihedralGroup 0),
      (evalMat (g * x * g⁻¹)).trace = (evalMat x).trace := fun g x ↦ by
    rw [map_mul, map_mul, Matrix.trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul]
  have hsr_ne1 : ∀ k : ZMod 0, evalMat (DihedralGroup.sr k) ≠ 1 := fun k h1 ↦ by
    have htr1 : (1 : Matrix (Fin 4) (Fin 4) ℤ).trace = 4 := by
      simp [Matrix.trace, Matrix.diag]
    have htrS : matS.trace = 0 := by
      simp [Matrix.trace, Matrix.diag, matS, Fin.sum_univ_four]
    have htrT : matT.trace = 0 := by
      simp [Matrix.trace, Matrix.diag, matT, Fin.sum_univ_four]
    let kz : ℤ := zMod0ToInt k
    have htr_eq : (evalMat (DihedralGroup.sr k)).trace = 0 := by
      by_cases hev : kz % 2 = 0
      · have hconj : DihedralGroup.sr k =
            DihedralGroup.r (intToZMod0 (-(kz / 2))) * DihedralGroup.sr 0 *
              (DihedralGroup.r (intToZMod0 (-(kz / 2))))⁻¹ := by
          change DihedralGroup.sr k =
            DihedralGroup.sr (0 - intToZMod0 (-(kz / 2)) + (-intToZMod0 (-(kz / 2))))
          congr 1; change kz = 0 - -(kz / 2) + -( -(kz / 2)); omega
        rw [hconj, htr_conj, evalMat_sr0, htrS]
      · have hconj : DihedralGroup.sr k =
            DihedralGroup.r (intToZMod0 (-(kz / 2))) * DihedralGroup.sr 1 *
              (DihedralGroup.r (intToZMod0 (-(kz / 2))))⁻¹ := by
          change DihedralGroup.sr k =
            DihedralGroup.sr (1 - intToZMod0 (-(kz / 2)) + (-intToZMod0 (-(kz / 2))))
          congr 1; change kz = 1 - -(kz / 2) + -( -(kz / 2)); omega
        rw [hconj, htr_conj, evalMat_sr1, htrT]
    rw [h1, htr1] at htr_eq
    omega
  intro x y hxy
  have h1 : evalMat (x⁻¹ * y) = 1 := by
    have hinv : evalMat x⁻¹ * evalMat x = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    rw [map_mul, ← hxy, hinv]
  suffices h : x⁻¹ * y = 1 from inv_mul_eq_one.mp h
  cases hz : x⁻¹ * y with
  | sr k => exact (hsr_ne1 k (hz ▸ h1)).elim
  | r k =>
    rw [hz] at h1
    let kz : ℤ := zMod0ToInt k
    have hkz : kz = 0 := by
      by_contra hne
      have hr_pow : ∀ m : ℕ, evalMat (DihedralGroup.r (intToZMod0 m)) = (matS * matT) ^ m := by
        intro m
        induction m with
        | zero => exact map_one evalMat
        | succ m ih =>
          have hadd : (DihedralGroup.r (intToZMod0 (m + 1 : ℕ)) : DihedralGroup 0) =
              DihedralGroup.r (intToZMod0 m) * DihedralGroup.r 1 := by
            change DihedralGroup.r ((m : ℤ) + 1) = DihedralGroup.r ((m : ℤ) + 1); rfl
          rw [hadd, map_mul, ih, evalMat_r1, pow_succ]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1_inv : evalMat (DihedralGroup.r (-k)) = 1 := by
          have : DihedralGroup.r (-k) = (DihedralGroup.r k)⁻¹ := rfl
          have hmul : evalMat (DihedralGroup.r k) * evalMat (DihedralGroup.r (-k)) = 1 := by
            rw [← map_mul, this, mul_inv_cancel, map_one]
          simpa [h1] using hmul
        have hpos : 0 < (-kz).toNat := by omega
        have heq : (-k) = intToZMod0 ((-kz).toNat : ℕ) := by
          change -kz = ((-kz).toNat : ℤ); omega
        rw [heq, hr_pow] at h1_inv
        exact matST_pow_ne_one hpos h1_inv
      · have hpos : 0 < kz.toNat := by omega
        have heq : k = intToZMod0 (kz.toNat : ℕ) := by
          change kz = (kz.toNat : ℤ); omega
        rw [heq, hr_pow] at h1
        exact matST_pow_ne_one hpos h1
    change DihedralGroup.r (intToZMod0 kz) = DihedralGroup.r 0
    rw [hkz]; rfl

/-! ### Projection `π : Irred4D.G →* DihedralGroup 0` and kernel `2ℤ⁴` -/

private theorem lin_mem_range_evalMat (g : Irred4D.G) :
    ∃ w : DihedralGroup 0, evalMat w = linHom 4 (toAff g) := by
  let S : Subgroup (Equiv.Perm (Fin 4 → ℤ)) :=
    { carrier := { x | ∃ h : x ∈ congr2AffineSubgroup 4,
          ∃ w : DihedralGroup 0, evalMat w = linHom 4 ⟨x, h⟩ }
      one_mem' := ⟨(congr2AffineSubgroup 4).one_mem, 1, by
        rw [map_one]; exact ((linHom 4).map_one).symm⟩
      mul_mem' := by
        rintro a b ⟨ha, wa, hwa⟩ ⟨hb, wb, hwb⟩
        refine ⟨(congr2AffineSubgroup 4).mul_mem ha hb, wa * wb, ?_⟩
        rw [map_mul, hwa, hwb]
        exact (linHom 4).map_mul ⟨a, ha⟩ ⟨b, hb⟩ |>.symm
      inv_mem' := by
        rintro a ⟨ha, wa, hwa⟩
        refine ⟨(congr2AffineSubgroup 4).inv_mem ha, wa⁻¹, ?_⟩
        have h1 : evalMat wa⁻¹ * evalMat wa = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
        have h2 : linHom 4 ⟨a, ha⟩ * linHom 4 ⟨a⁻¹, (congr2AffineSubgroup 4).inv_mem ha⟩ = 1 := by
          rw [← map_mul]
          exact (congrArg (linHom 4) (Subtype.ext (mul_inv_cancel a))).trans (linHom 4).map_one
        calc evalMat wa⁻¹ = evalMat wa⁻¹ * 1 := (mul_one _).symm
          _ = evalMat wa⁻¹ * (linHom 4 ⟨a, ha⟩ *
                linHom 4 ⟨a⁻¹, (congr2AffineSubgroup 4).inv_mem ha⟩) := by rw [h2]
          _ = (evalMat wa⁻¹ * evalMat wa) *
                linHom 4 ⟨a⁻¹, (congr2AffineSubgroup 4).inv_mem ha⟩ := by rw [hwa, mul_assoc]
          _ = linHom 4 ⟨a⁻¹, (congr2AffineSubgroup 4).inv_mem ha⟩ := by rw [h1, one_mul] }
  have hle : Irred4D.G ≤ S := by
    rw [Irred4D.G, Subgroup.closure_le]
    rintro x ((rfl | rfl) | ⟨v, rfl⟩)
    · refine ⟨affineGlide_mem_congr2Affine matS_sq matS_vecS matS_mod2, DihedralGroup.sr 0, ?_⟩
      rw [evalMat_sr0]
      exact (permLinPart_eq_of_affine (M := matS) (t := vecS) fun _ ↦ rfl).symm
    · refine ⟨affineGlide_mem_congr2Affine matT_sq matT_vecT matT_mod2, DihedralGroup.sr 1, ?_⟩
      rw [evalMat_sr1]
      exact (permLinPart_eq_of_affine (M := matT) (t := vecT) fun _ ↦ rfl).symm
    · refine ⟨evenTrans_mem_congr2Affine v, 1, ?_⟩
      rw [map_one]
      exact (permLinPart_eq_of_affine (M := 1) (t := (2 : ℤ) • v) fun y ↦ by
        change y + (2 : ℤ) • v = 1 *ᵥ y + (2 : ℤ) • v; simp).symm
  obtain ⟨_, w, hw⟩ := hle g.2
  exact ⟨w, hw⟩

private noncomputable def proj : Irred4D.G →* DihedralGroup 0 where
  toFun g := Classical.choose (lin_mem_range_evalMat g)
  map_one' := evalMat_injective <| by
    rw [Classical.choose_spec (lin_mem_range_evalMat 1), map_one]
    exact (linHom 4).map_one
  map_mul' a b := evalMat_injective <| by
    rw [Classical.choose_spec (lin_mem_range_evalMat (a * b)), map_mul,
      Classical.choose_spec (lin_mem_range_evalMat a),
      Classical.choose_spec (lin_mem_range_evalMat b)]
    exact (linHom 4).map_mul (toAff a) (toAff b)

private theorem evalMat_proj (g : Irred4D.G) : evalMat (proj g) = linHom 4 (toAff g) :=
  Classical.choose_spec (lin_mem_range_evalMat g)

private theorem proj_genSG : proj genSG = DihedralGroup.sr 0 :=
  evalMat_injective <| by
    rw [evalMat_proj, evalMat_sr0]
    exact permLinPart_eq_of_affine (M := matS) (t := vecS) fun _ ↦ rfl

private theorem proj_genTG : proj genTG = DihedralGroup.sr 1 :=
  evalMat_injective <| by
    rw [evalMat_proj, evalMat_sr1]
    exact permLinPart_eq_of_affine (M := matT) (t := vecT) fun _ ↦ rfl

private theorem proj_transG (v : Fin 4 → ℤ) : proj (transG v) = 1 :=
  evalMat_injective <| by
    rw [evalMat_proj, map_one]
    exact permLinPart_eq_of_affine (M := 1) (t := (2 : ℤ) • v) fun y ↦ by
      change y + (2 : ℤ) • v = 1 *ᵥ y + (2 : ℤ) • v; simp

private def mod2Dihedral : DihedralGroup 0 →* Multiplicative (Fin 4 → ZMod 2) :=
  (Monoid.CoprodI.lift (M := fun _ : Fin 2 ↦ Multiplicative (ZMod 2)) fun i : Fin 2 ↦
    { toFun := fun g : Multiplicative (ZMod 2) ↦
        if Multiplicative.toAdd g = 0 then 1
        else Multiplicative.ofAdd fun k ↦
          if i = 0 then (vecS k : ZMod 2) else (vecT k : ZMod 2)
      map_one' := by simp
      map_mul' := fun a b ↦ by
        have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        have h10 : (1 : ZMod 2) ≠ 0 := by decide
        rcases hz (Multiplicative.toAdd a) with ha | ha <;>
          rcases hz (Multiplicative.toAdd b) with hb | hb
        · simp [ha, hb, toAdd_mul]
        · simp [ha, hb, toAdd_mul, h10]
        · simp [ha, hb, toAdd_mul, h10]
        · simp only [ha, hb, toAdd_mul, h11, h10, ↓reduceIte]
          apply Multiplicative.toAdd.injective
          funext k
          simp only [toAdd_one, toAdd_mul, toAdd_ofAdd, Pi.zero_apply, Pi.add_apply]
          have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
          exact (h2 _).symm }).comp dihedralEquivUniversalCoxeter.toMonoidHom

private theorem mod2Trans_eq_mod2Dihedral (g : Irred4D.G) :
    mod2TransHom 4 (toAff g) = mod2Dihedral (proj g) := by
  have heq : (mod2TransHom 4).comp toAffHom = mod2Dihedral.comp proj := by
    let eqSub : Subgroup Irred4D.G :=
      MonoidHom.eqLocus ((mod2TransHom 4).comp toAffHom) (mod2Dihedral.comp proj)
    have htop : eqSub = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hmem : x.1 ∈ (eqSub.map Irred4D.G.subtype) → x ∈ eqSub := by
        rintro ⟨y, hy, hyx⟩; exact Subtype.ext hyx ▸ hy
      apply hmem
      have hle : Irred4D.G ≤ eqSub.map Irred4D.G.subtype := by
        change Subgroup.closure _ ≤ _
        rw [Subgroup.closure_le]
        rintro y ((rfl | rfl) | ⟨v, rfl⟩)
        · refine ⟨genSG, ?_, rfl⟩
          change mod2TransHom 4 (toAff genSG) = mod2Dihedral (proj genSG)
          rw [proj_genSG]
          have h10 : (1 : ZMod 2) ≠ 0 := by decide
          simp only [mod2Dihedral, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
            dihedralEquivUniversalCoxeter_sr0, universalGen, Monoid.CoprodI.lift_of,
            MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, h10, ↓reduceIte]
          apply Multiplicative.toAdd.injective; funext k
          change ((matS *ᵥ 0 + vecS) k : ZMod 2) = (vecS k : ZMod 2)
          simp
        · refine ⟨genTG, ?_, rfl⟩
          change mod2TransHom 4 (toAff genTG) = mod2Dihedral (proj genTG)
          rw [proj_genTG]
          have h10 : (1 : ZMod 2) ≠ 0 := by decide
          simp only [mod2Dihedral, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
            dihedralEquivUniversalCoxeter_sr1, universalGen, Monoid.CoprodI.lift_of,
            MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, h10, ↓reduceIte]
          apply Multiplicative.toAdd.injective; funext k
          change ((matT *ᵥ 0 + vecT) k : ZMod 2) = (vecT k : ZMod 2)
          simp
        · refine ⟨transG v, ?_, rfl⟩
          change mod2TransHom 4 (toAff (transG v)) = mod2Dihedral (proj (transG v))
          rw [proj_transG, map_one]
          apply Multiplicative.toAdd.injective; funext k
          change ((0 + (2 : ℤ) • v) k : ZMod 2) = 0
          have h20 : (2 : ZMod 2) = 0 := by decide
          simp [h20]
      exact hle x.2
    apply MonoidHom.ext
    intro x
    exact show x ∈ eqSub from htop ▸ Subgroup.mem_top x
  exact congrArg (fun f : Irred4D.G →* _ ↦ f g) heq

private noncomputable def kerEquiv : proj.ker ≃* Multiplicative (Fin 4 → ℤ) := by
  have hsurj : ∀ g : proj.ker, ∃ v : Fin 4 → ℤ, g.1 = transG v := fun g ↦ by
    have hlin : linHom 4 (toAff g.1) = 1 := by rw [← evalMat_proj, g.2, map_one]
    have hmod2 : mod2TransHom 4 (toAff g.1) = 1 := by
      rw [mod2Trans_eq_mod2Dihedral, g.2, map_one]
    obtain ⟨v, hv⟩ := eq_evenTrans_of_lin_eq_one (toAff g.1) hlin hmod2
    exact ⟨v, Subtype.ext hv⟩
  let toKer : Multiplicative (Fin 4 → ℤ) →* proj.ker :=
    { toFun := fun v ↦ ⟨transG (Multiplicative.toAdd v), proj_transG _⟩
      map_one' := Subtype.ext (Subtype.ext (by ext x i; change x i + 2 * 0 = x i; ring))
      map_mul' := fun u v ↦ Subtype.ext (Subtype.ext (by
        change evenTrans (Multiplicative.toAdd (u * v)) =
          evenTrans (Multiplicative.toAdd u) * evenTrans (Multiplicative.toAdd v)
        rw [toAdd_mul, evenTrans_add])) }
  have hbij : Function.Bijective toKer := by
    constructor
    · intro u v huv
      apply Multiplicative.toAdd.injective
      exact evenTrans_injective 4 (congrArg (fun x : proj.ker ↦ x.1.1) huv)
    · intro g
      obtain ⟨v, hv⟩ := hsurj g
      exact ⟨Multiplicative.ofAdd v, Subtype.ext hv.symm⟩
  exact (MulEquiv.ofBijective toKer hbij).symm

private theorem conjAddEquiv_genSG (v : Fin 4 → ℤ) :
    conjAddEquiv proj kerEquiv genSG v = matS *ᵥ v := by
  have hsymm : ∀ u : Fin 4 → ℤ, (kerEquiv.symm (Multiplicative.ofAdd u) : Irred4D.G) = transG u :=
    fun _ ↦ rfl
  have hconj : genSG * transG v * genSG⁻¹ = transG (matS *ᵥ v) :=
    Subtype.ext (affineGlide_conj_evenTrans matS_sq matS_vecS v)
  unfold conjAddEquiv
  simp only [AddEquiv.coe_mk, Equiv.coe_fn_mk, hsymm]
  have hmem : (⟨genSG * transG v * genSG⁻¹, by
      have hv : proj (transG v) = 1 := proj_transG v; simp [hv]⟩ : proj.ker) =
    kerEquiv.symm (Multiplicative.ofAdd (matS *ᵥ v)) := Subtype.ext hconj
  rw [hmem, MulEquiv.apply_symm_apply, toAdd_ofAdd]

private theorem conjAddEquiv_genTG (v : Fin 4 → ℤ) :
    conjAddEquiv proj kerEquiv genTG v = matT *ᵥ v := by
  have hsymm : ∀ u : Fin 4 → ℤ, (kerEquiv.symm (Multiplicative.ofAdd u) : Irred4D.G) = transG u :=
    fun _ ↦ rfl
  have hconj : genTG * transG v * genTG⁻¹ = transG (matT *ᵥ v) :=
    Subtype.ext (affineGlide_conj_evenTrans matT_sq matT_vecT v)
  unfold conjAddEquiv
  simp only [AddEquiv.coe_mk, Equiv.coe_fn_mk, hsymm]
  have hmem : (⟨genTG * transG v * genTG⁻¹, by
      have hv : proj (transG v) = 1 := proj_transG v; simp [hv]⟩ : proj.ker) =
    kerEquiv.symm (Multiplicative.ofAdd (matT *ᵥ v)) := Subtype.ext hconj
  rw [hmem, MulEquiv.apply_symm_apply, toAdd_ofAdd]

private theorem squareVec_genSG :
    squareVec proj kerEquiv genSG (by rw [map_pow, proj_genSG, sq]; rfl) = vecS := by
  unfold squareVec
  have hsq : (⟨genSG ^ 2, by change proj (genSG ^ 2) = 1; rw [map_pow, proj_genSG, sq]; rfl⟩ :
      proj.ker) = kerEquiv.symm (Multiplicative.ofAdd vecS) :=
    Subtype.ext (Subtype.ext (affineGlide_sq matS_sq matS_vecS))
  rw [hsq, MulEquiv.apply_symm_apply, toAdd_ofAdd]

private theorem squareVec_genTG :
    squareVec proj kerEquiv genTG (by rw [map_pow, proj_genTG, sq]; rfl) = vecT := by
  unfold squareVec
  have hsq : (⟨genTG ^ 2, by change proj (genTG ^ 2) = 1; rw [map_pow, proj_genTG, sq]; rfl⟩ :
      proj.ker) = kerEquiv.symm (Multiplicative.ofAdd vecT) :=
    Subtype.ext (Subtype.ext (affineGlide_sq matT_sq matT_vecT))
  rw [hsq, MulEquiv.apply_symm_apply, toAdd_ofAdd]

/-! ### Golden-ratio real eigenforms in `ℤ[(1 + √5)/2]` -/

private noncomputable def tau : ℝ := (1 + Real.sqrt 5) / 2

private theorem tau_sq : tau ^ 2 = tau + 1 := by
  unfold tau
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

private theorem tau_pos : 0 < tau := by
  unfold tau
  have : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  linarith

/-- Parity protection in `ℤ[τ]`: `1 ∉ 2 ℤ[τ]`, proved by comparing parity in
`(1 - 2a - b)² = 5 b²`. -/
private theorem one_ne_two_mul_ztau (a b : ℤ) : (1 : ℝ) ≠ 2 * ((a : ℝ) + (b : ℝ) * tau) := by
  intro heq
  have h1 : (1 - 2 * (a : ℝ) - (b : ℝ)) = (b : ℝ) * Real.sqrt 5 := by
    unfold tau at heq
    linarith
  have hsq_r : ((1 - 2 * a - b : ℤ) : ℝ) ^ 2 = ((5 * b ^ 2 : ℤ) : ℝ) := by
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    push_cast
    calc (1 - 2 * (a : ℝ) - (b : ℝ)) ^ 2 = ((b : ℝ) * Real.sqrt 5) ^ 2 := by rw [h1]
      _ = (b : ℝ) ^ 2 * Real.sqrt 5 ^ 2 := by ring
      _ = 5 * (b : ℝ) ^ 2 := by rw [h5]; ring
  have hsq : (1 - 2 * a - b) ^ 2 = 5 * b ^ 2 := by exact_mod_cast hsq_r
  rcases Int.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hlhs : (1 - 2 * a - (k + k)) ^ 2 = 2 * (2 * (a + k) ^ 2 - 2 * (a + k)) + 1 := by ring
    have hrhs : 5 * (k + k) ^ 2 = 2 * (10 * k ^ 2) := by ring
    omega
  · have hlhs : (1 - 2 * a - (2 * k + 1)) ^ 2 = 2 * (2 * (a + k) ^ 2) := by ring
    have hrhs : 5 * (2 * k + 1) ^ 2 = 2 * (10 * k ^ 2 + 10 * k + 2) + 1 := by ring
    omega

private noncomputable def phiS : (Fin 4 → ℤ) →+ ℝ where
  toFun v := (v 0 : ℝ) + tau * (v 1 : ℝ)
  map_zero' := by simp
  map_add' u v := by simp; ring

private noncomputable def phiT : (Fin 4 → ℤ) →+ ℝ where
  toFun v := (2 + tau) * (v 0 : ℝ) + (1 + 3 * tau) * (v 1 : ℝ) + (v 2 : ℝ) + tau * (v 3 : ℝ)
  map_zero' := by simp
  map_add' u v := by simp; ring

private theorem phiS_inv (v : Fin 4 → ℤ) :
    phiS (conjAddEquiv proj kerEquiv genSG v) = phiS v := by
  rw [conjAddEquiv_genSG]
  simp [phiS, matS, dotProduct, Fin.sum_univ_four]

private theorem phiT_inv (v : Fin 4 → ℤ) :
    phiT (conjAddEquiv proj kerEquiv genTG v) = phiT v := by
  rw [conjAddEquiv_genTG]
  simp only [phiT, matT, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast
  ring

private theorem phiS_par (v : Fin 4 → ℤ) :
    phiS (squareVec proj kerEquiv genSG (by rw [map_pow, proj_genSG, sq]; rfl)) ≠ 2 * phiS v := by
  rw [squareVec_genSG]
  have hval : phiS vecS = 1 := by simp [phiS, vecS]
  rw [hval]
  simpa [phiS, mul_comm] using one_ne_two_mul_ztau (v 0) (v 1)

private theorem phiT_par (v : Fin 4 → ℤ) :
    phiT (squareVec proj kerEquiv genTG (by rw [map_pow, proj_genTG, sq]; rfl)) ≠ 2 * phiT v := by
  rw [squareVec_genTG]
  have hval : phiT vecT = 1 := by simp [phiT, vecT]; ring
  rw [hval]
  have hztau : phiT v =
      ((2 * v 0 + v 1 + v 2 : ℤ) : ℝ) + ((v 0 + 3 * v 1 + v 3 : ℤ) : ℝ) * tau := by
    simp only [phiT, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    push_cast; ring
  rw [hztau]
  exact one_ne_two_mul_ztau (2 * v 0 + v 1 + v 2) (v 0 + 3 * v 1 + v 3)

private theorem phi_cross_s (v : Fin 4 → ℤ) :
    phiT v + phiT (conjAddEquiv proj kerEquiv genSG v) = 2 * (2 + tau) * phiS v := by
  rw [conjAddEquiv_genSG]
  simp only [phiS, phiT, matS, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast
  linear_combination (-2 * (v 1 : ℝ)) * tau_sq

private theorem phi_cross_t (v : Fin 4 → ℤ) :
    phiS v + phiS (conjAddEquiv proj kerEquiv genTG v) = 2 * 1 * phiT v := by
  rw [conjAddEquiv_genTG]
  simp only [phiS, phiT, matT, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast
  ring

/-! ### Four-glide failure of `UniqueProds` in `Irred4D.G` -/

private def irredChart : LatticeChart (Fin 4 → ℤ) Irred4D.G where
  f := transG
  map_add u v := Subtype.ext (evenTrans_add u v)

/-- The four separated reflection words `sr 0`, `sr 1`, `sr (-1)`, `sr 3` in `Irred4D.G`. -/
private def gElt : Fin 4 → Irred4D.G
  | 0 => genSG
  | 1 => genTG
  | 2 => genSG * genTG * genSG
  | 3 => genTG * genSG * genTG * genSG * genTG

private def gMat : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ
  | 0 => matS
  | 1 => matT
  | 2 => matS * matT * matS
  | 3 => matT * matS * matT * matS * matT

private def gSqVec : Fin 4 → Fin 4 → ℤ
  | 0 => ![1, 0, 0, 0]
  | 1 => ![1, 0, -1, -1]
  | 2 => ![5, 2, 7, 9]
  | 3 => ![79, 98, -211, -321]

private def gFlip : Fin 4 → Fin 4 → ℤ
  | 0 => ![0, 0, 1, 0]
  | 1 => ![-1, -1, 3, 4]
  | 2 => ![-1, -1, -3, -4]
  | 3 => ![-137, -209, 409, 652]

private theorem gElt_eq_affine (idx : Fin 4) (x : Fin 4 → ℤ) :
    (gElt idx).1 x = gMat idx *ᵥ x + gSqVec idx := by
  fin_cases idx
  · rfl
  · rfl
  · have hconst : matS *ᵥ (matT *ᵥ vecS + vecT) + vecS = gSqVec 2 := by decide
    change matS *ᵥ (matT *ᵥ (matS *ᵥ x + vecS) + vecT) + vecS =
      (matS * matT * matS) *ᵥ x + gSqVec 2
    simp only [mulVec_add, ← mulVec_mulVec, add_assoc]
    rw [← hconst]
    simp only [mulVec_add, add_assoc]
  · have hconst : matT *ᵥ (matS *ᵥ (matT *ᵥ (matS *ᵥ vecT + vecS) + vecT) + vecS) + vecT =
        gSqVec 3 := by decide
    change matT *ᵥ (matS *ᵥ (matT *ᵥ (matS *ᵥ (matT *ᵥ x + vecT) + vecS) + vecT) + vecS) +
        vecT = (matT * matS * matT * matS * matT) *ᵥ x + gSqVec 3
    simp only [mulVec_add, ← mulVec_mulVec, add_assoc]
    rw [← hconst]
    simp only [mulVec_add, add_assoc]

private theorem gMat_sq (idx : Fin 4) : gMat idx * gMat idx = 1 := by
  fin_cases idx
  · exact matS_sq
  · exact matT_sq
  · calc (matS * matT * matS) * (matS * matT * matS)
        = matS * matT * (matS * matS) * matT * matS := by simp only [mul_assoc]
      _ = matS * (matT * matT) * matS := by rw [matS_sq, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [matT_sq, mul_one, matS_sq]
  · calc (matT * matS * matT * matS * matT) * (matT * matS * matT * matS * matT)
        = matT * matS * matT * matS * (matT * matT) * matS * matT * matS * matT := by
            simp only [mul_assoc]
      _ = matT * matS * matT * (matS * matS) * matT * matS * matT := by
            rw [matT_sq, mul_one]; simp only [mul_assoc]
      _ = matT * matS * (matT * matT) * matS * matT := by
            rw [matS_sq, mul_one]; simp only [mul_assoc]
      _ = matT * (matS * matS) * matT := by
            rw [matT_sq, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [matS_sq, mul_one, matT_sq]

private theorem gMat_fix (idx : Fin 4) : gMat idx *ᵥ gSqVec idx = gSqVec idx := by
  fin_cases idx <;> decide

private theorem gMat_flip (idx : Fin 4) : gMat idx *ᵥ gFlip idx = -gFlip idx := by
  fin_cases idx <;> decide

private def mkGlide (idx : Fin 4) (M : ℕ) : Glide irredChart where
  b := gElt idx
  w := gSqVec idx
  u := (M : ℤ) • gFlip idx
  s := { toFun := fun v ↦ gMat idx *ᵥ v
         map_zero' := mulVec_zero _
         map_add' := mulVec_add _ }
  act v := by
    apply Subtype.ext
    ext x k
    change (gElt idx).1 (x + (2 : ℤ) • v) k = ((gElt idx).1 x + (2 : ℤ) • (gMat idx *ᵥ v)) k
    rw [gElt_eq_affine, gElt_eq_affine, mulVec_add, mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  sq := by
    apply Subtype.ext
    ext x k
    change (gElt idx).1 ((gElt idx).1 x) k = (x + (2 : ℤ) • gSqVec idx) k
    rw [gElt_eq_affine, gElt_eq_affine, mulVec_add, mulVec_mulVec, gMat_sq, one_mulVec, gMat_fix]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  fix := gMat_fix idx
  flip := by
    change gMat idx *ᵥ ((M : ℤ) • gFlip idx) = -((M : ℤ) • gFlip idx)
    rw [mulVec_smul, gMat_flip, smul_neg]

private theorem proj_gElt :
    proj (gElt 0) = DihedralGroup.sr 0 ∧
    proj (gElt 1) = DihedralGroup.sr 1 ∧
    proj (gElt 2) = DihedralGroup.sr (-1) ∧
    proj (gElt 3) = DihedralGroup.sr 3 := by
  refine ⟨proj_genSG, proj_genTG, ?_, ?_⟩
  · simp only [gElt, map_mul, proj_genSG, proj_genTG]; rfl
  · simp only [gElt, map_mul, proj_genSG, proj_genTG]; rfl

-- Parameterize over opaque `DecidableEq` instances so `whnf` never reduces finite glide cores.
set_option linter.unusedDecidableInType false in
private theorem not_uniqueProds_irred4D_aux
    [DecidableEq (Fin 4 → ℤ)] [DecidableEq Irred4D.G] :
    ¬ UniqueProds Irred4D.G := by
  -- Exact integer inverse matrix `adjRed`: `∑ j, (adjRed *ᵥ z) j • gFlip j = 72 • z`.
  let adjRed : Matrix (Fin 4) (Fin 4) ℤ :=
    !![80, -80, 72, -54;
       -186, 150, 0, 9;
       -23, -13, 0, -9;
       1, -1, 0, 0]
  have hinv_id : ∀ z : Fin 4 → ℤ,
      (72 : ℤ) • z = ∑ j : Fin 4, (adjRed *ᵥ z) j • gFlip j := fun z ↦ by
    ext k
    fin_cases k <;>
      simp [adjRed, gFlip, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring
  -- Order glides `[g3, g2, g1, g0]` so `g0` is innermost and `g3` is outermost.
  let c : Fin 4 → ℤ := gSqVec 0 + gSqVec 1 + gSqVec 2 + gSqVec 3
  let α : (Fin 4 → ℤ) → Fin 4 → ℤ := fun z ↦ adjRed *ᵥ (z - c)
  let Y0 : Finset (Fin 4 → ℤ) :=
    multiCore [mkGlide 3 0, mkGlide 2 0, mkGlide 1 0, mkGlide 0 0]
  obtain ⟨M, hM_gt⟩ : ∃ M : ℕ, Y0.sup (fun z ↦ ∑ j : Fin 4, (α z j).natAbs) < M :=
    ⟨_, Nat.lt_succ_self _⟩
  have hcore_eq :
      multiCore [mkGlide 3 M, mkGlide 2 M, mkGlide 1 M, mkGlide 0 M] = Y0 :=
    multiCore_congr (.cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ .nil))))
  -- Coset separation in `DihedralGroup 0` via simple integer intervals on `r k` and `sr k`.
  have hproj_step : ∀ (idx : Fin 4) (P Q : DihedralGroup 0 → Prop)
      (S_core : Finset (Fin 4 → ℤ)) (A : Finset Irred4D.G),
      (∀ x ∈ A, P (proj x)) →
      (∀ s, P s → ¬ P (proj (gElt idx) * s)) →
      (∀ s, P s → Q s ∧ Q (proj (gElt idx) * s)) →
      (mkGlide idx M).Sep A ∧
      ∀ x ∈ (mkGlide idx M).leftSet S_core * A, Q (proj x) := by
    intro idx P Q S_core A hA hdisj hQ
    constructor
    · intro i j a ha b hb heq
      have hπ := congrArg proj heq
      simp only [irredChart, mkGlide, map_mul, proj_transG, one_mul] at hπ
      exact hdisj (proj b) (hA b hb) (hπ ▸ hA a ha)
    · intro x hx
      obtain ⟨l, hl, a, ha, rfl⟩ := mem_mul.mp hx
      obtain ⟨t, _, hl'⟩ := mem_biUnion.mp hl
      rw [map_mul]
      rcases mem_union.mp hl' with h | h <;> obtain ⟨d, _, rfl⟩ := mem_image.mp h
      · simp only [Glide.leftEven, irredChart, proj_transG, one_mul]
        exact (hQ (proj a) (hA a ha)).1
      · simp only [Glide.leftOdd, irredChart, mkGlide, map_mul, proj_transG, one_mul]
        exact (hQ (proj a) (hA a ha)).2
  obtain ⟨hp0, hp1, hp2, hp3⟩ := proj_gElt
  let P0 : DihedralGroup 0 → Prop
    | DihedralGroup.r k => zMod0ToInt k = 0
    | DihedralGroup.sr _ => False
  let P1 : DihedralGroup 0 → Prop
    | DihedralGroup.r k => zMod0ToInt k = 0
    | DihedralGroup.sr k => zMod0ToInt k = 0
  let P2 : DihedralGroup 0 → Prop
    | DihedralGroup.r k => -1 ≤ zMod0ToInt k ∧ zMod0ToInt k ≤ 0
    | DihedralGroup.sr k => 0 ≤ zMod0ToInt k ∧ zMod0ToInt k ≤ 1
  let P3 : DihedralGroup 0 → Prop
    | DihedralGroup.r k => -1 ≤ zMod0ToInt k ∧ zMod0ToInt k ≤ 2
    | DihedralGroup.sr k => -2 ≤ zMod0ToInt k ∧ zMod0ToInt k ≤ 1
  have hA0 : ∀ x ∈ multiLeft ([] : List (Glide irredChart)), P0 (proj x) := by
    intro x hx; rw [multiLeft, mem_singleton] at hx; subst hx; rw [map_one]; rfl
  obtain ⟨hsep0, hA1⟩ := hproj_step 0 P0 P1 (multiCore ([] : List (Glide irredChart))) _ hA0
    (fun s hs ↦ by cases s with
      | r k => rw [hp0]; intro h; exact h
      | sr k => exact hs.elim)
    (fun s hs ↦ by cases s with
      | r k =>
        rw [hp0]
        change zMod0ToInt k = 0 at hs
        exact ⟨hs, by change 0 + zMod0ToInt k = 0; omega⟩
      | sr k => exact hs.elim)
  obtain ⟨hsep1, hA2⟩ := hproj_step 1 P1 P2 (multiCore [mkGlide 0 M]) _ hA1
    (fun s hs ↦ by cases s with
      | r k => rw [hp1]; change zMod0ToInt k = 0 at hs; change ¬ (1 + zMod0ToInt k = 0); omega
      | sr k => rw [hp1]; change zMod0ToInt k = 0 at hs; change ¬ (zMod0ToInt k - 1 = 0); omega)
    (fun s hs ↦ by cases s with
      | r k =>
        rw [hp1]; change zMod0ToInt k = 0 at hs
        exact ⟨by change -1 ≤ zMod0ToInt k ∧ zMod0ToInt k ≤ 0; omega,
          by change 0 ≤ 1 + zMod0ToInt k ∧ 1 + zMod0ToInt k ≤ 1; omega⟩
      | sr k =>
        rw [hp1]; change zMod0ToInt k = 0 at hs
        exact ⟨by change 0 ≤ zMod0ToInt k ∧ zMod0ToInt k ≤ 1; omega,
          by change -1 ≤ zMod0ToInt k - 1 ∧ zMod0ToInt k - 1 ≤ 0; omega⟩)
  obtain ⟨hsep2, hA3⟩ := hproj_step 2 P2 P3 (multiCore [mkGlide 1 M, mkGlide 0 M]) _ hA2
    (fun s hs ↦ by cases s with
      | r k =>
        rw [hp2]; change -1 ≤ zMod0ToInt k ∧ zMod0ToInt k ≤ 0 at hs
        change ¬ (0 ≤ -1 + zMod0ToInt k ∧ -1 + zMod0ToInt k ≤ 1); omega
      | sr k =>
        rw [hp2]; change 0 ≤ zMod0ToInt k ∧ zMod0ToInt k ≤ 1 at hs
        change ¬ (-1 ≤ zMod0ToInt k - (-1) ∧ zMod0ToInt k - (-1) ≤ 0); omega)
    (fun s hs ↦ by cases s with
      | r k =>
        rw [hp2]; change -1 ≤ zMod0ToInt k ∧ zMod0ToInt k ≤ 0 at hs
        exact ⟨by change -1 ≤ zMod0ToInt k ∧ zMod0ToInt k ≤ 2; omega,
          by change -2 ≤ -1 + zMod0ToInt k ∧ -1 + zMod0ToInt k ≤ 1; omega⟩
      | sr k =>
        rw [hp2]; change 0 ≤ zMod0ToInt k ∧ zMod0ToInt k ≤ 1 at hs
        exact ⟨by change -2 ≤ zMod0ToInt k ∧ zMod0ToInt k ≤ 1; omega,
          by change -1 ≤ zMod0ToInt k - (-1) ∧ zMod0ToInt k - (-1) ≤ 2; omega⟩)
  obtain ⟨hsep3, _⟩ := hproj_step 3 P3 (fun _ ↦ True)
    (multiCore [mkGlide 2 M, mkGlide 1 M, mkGlide 0 M]) _ hA3
    (fun s hs ↦ by cases s with
      | r k =>
        rw [hp3]; change -1 ≤ zMod0ToInt k ∧ zMod0ToInt k ≤ 2 at hs
        change ¬ (-2 ≤ 3 + zMod0ToInt k ∧ 3 + zMod0ToInt k ≤ 1); omega
      | sr k =>
        rw [hp3]; change -2 ≤ zMod0ToInt k ∧ zMod0ToInt k ≤ 1 at hs
        change ¬ (-1 ≤ zMod0ToInt k - 3 ∧ zMod0ToInt k - 3 ≤ 2); omega)
    (fun _ _ ↦ ⟨trivial, trivial⟩)
  have hallSep : AllSep [mkGlide 3 M, mkGlide 2 M, mkGlide 1 M, mkGlide 0 M] :=
    ⟨hsep3, hsep2, hsep1, hsep0, trivial⟩
  apply not_uniqueProds_of_glides [mkGlide 3 M, mkGlide 2 M, mkGlide 1 M, mkGlide 0 M]
    (List.cons_ne_nil _ _) hallSep
  intro y hy
  have hy0 : y ∈ Y0 := by rwa [← hcore_eq]
  have hle_sup : ∑ j : Fin 4, (α y j).natAbs ≤ Y0.sup (fun z ↦ ∑ j : Fin 4, (α z j).natAbs) :=
    Finset.le_sup (f := fun z ↦ ∑ j : Fin 4, (α z j).natAbs) hy0
  let K : ℤ := 144 * (M : ℤ)
  have hK_pos : 0 < K := by dsimp [K]; omega
  have hα_bd : ∀ j : Fin 4, -K ≤ α y j ∧ α y j ≤ K := fun j ↦ by
    have hsingle : (α y j).natAbs ≤ ∑ i : Fin 4, (α y i).natAbs :=
      Finset.single_le_sum (f := fun i : Fin 4 ↦ (α y i).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    dsimp [K]; omega
  have hspan : K • (y - c) =
      ∑ j : Fin 4, α y j • ((M : ℤ) • gFlip j + (M : ℤ) • gFlip j) := by
    have h1 := congrArg ((2 * (M : ℤ)) • ·) (hinv_id (y - c))
    rw [smul_smul, Finset.smul_sum] at h1
    have hK_eq : 2 * (M : ℤ) * 72 = K := by dsimp [K]; ring
    rw [hK_eq] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ext k
    simp only [α, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  refine hasReturnCycle_of_box hK_pos hα_bd hspan fun σ ↦ ?_
  -- Every `boxCorner c (fun j ↦ (M : ℤ) • gFlip j) σ` belongs to `multiCorners`.
  simp only [multiCorners, mem_biUnion, mem_insert, mem_singleton]
  let s (j : Fin 4) : Fin 4 → ℤ :=
    if σ j then (M : ℤ) • gFlip j + (M : ℤ) • gFlip j
    else -((M : ℤ) • gFlip j) + -((M : ℤ) • gFlip j)
  refine ⟨gSqVec 0 + s 0 + gSqVec 1 + s 1 + gSqVec 2 + s 2,
    ⟨gSqVec 0 + s 0 + gSqVec 1 + s 1,
      ⟨gSqVec 0 + s 0, ⟨0, rfl, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · cases h0 : σ 0
    · right; simp [mkGlide, s, h0]
    · left; simp [mkGlide, s, h0]
  · cases h1 : σ 1
    · right; simp [mkGlide, s, h1]
    · left; simp [mkGlide, s, h1]
  · cases h2 : σ 2
    · right; simp [mkGlide, s, h2]
    · left; simp [mkGlide, s, h2]
  · cases h3 : σ 3
    · right
      unfold boxCorner
      simp only [c, s, h3, mkGlide, Fin.sum_univ_four, Bool.false_eq_true, ↓reduceIte]
      abel
    · left
      unfold boxCorner
      simp only [c, s, h3, mkGlide, Fin.sum_univ_four, ↓reduceIte]
      abel

private theorem not_uniqueProds_irred4D : ¬ UniqueProds Irred4D.G :=
  @not_uniqueProds_irred4D_aux (Classical.decEq _) (Classical.decEq _)

/-! ### Index-2 left-orderable rotation subgroup ceiling and the proof of Theorem D -/

private theorem collisionCapacity_le_two : Collision.collisionCapacity Irred4D.G ≤ 2 := by
  let H := Flagship2.rotSubgroup proj
  have hidx : H.index = 2 := Flagship2.rotSubgroup_index proj genSG proj_genSG
  have : H.FiniteIndex := ⟨by omega⟩
  -- Build left-ordering on `H` via `q : H →* Multiplicative ℤ` and `q.ker ≃* ℤ⁴`.
  let rotVal : H → ZMod 0 := fun h ↦ Classical.choose h.2
  have hrotVal : ∀ h : H, proj h.1 = DihedralGroup.r (rotVal h) :=
    fun h ↦ Classical.choose_spec h.2
  let q : H →* Multiplicative ℤ :=
    { toFun := fun h ↦ Multiplicative.ofAdd (zMod0ToInt (rotVal h))
      map_one' := by
        have h1 : (DihedralGroup.r (rotVal 1) : DihedralGroup 0) = DihedralGroup.r 0 :=
          (hrotVal 1).symm.trans (map_one proj)
        rw [DihedralGroup.r.inj h1]; rfl
      map_mul' := fun x y ↦ by
        have hm : (DihedralGroup.r (rotVal (x * y)) : DihedralGroup 0) =
            DihedralGroup.r (rotVal x + rotVal y) := by
          rw [← hrotVal (x * y), Subgroup.coe_mul, map_mul, hrotVal x, hrotVal y]; rfl
        have hadd : rotVal (x * y) = rotVal x + rotVal y := DihedralGroup.r.inj hm
        change Multiplicative.ofAdd (zMod0ToInt (rotVal (x * y))) =
          Multiplicative.ofAdd (zMod0ToInt (rotVal x)) *
            Multiplicative.ofAdd (zMod0ToInt (rotVal y))
        rw [hadd]
        exact ofAdd_add (zMod0ToInt (rotVal x)) (zMod0ToInt (rotVal y)) }
  let kerToL : q.ker →* Multiplicative (Fin 4 → ℤ) :=
    { toFun := fun x ↦ kerEquiv ⟨x.1.1, by
        change proj x.1.1 = 1
        have hx0 : rotVal x.1 = 0 := Multiplicative.ofAdd.injective x.2
        rw [hrotVal x.1, hx0]; rfl⟩
      map_one' := by rw [← map_one kerEquiv]; congr 1
      map_mul' := fun _ _ ↦ by rw [← map_mul kerEquiv]; congr 1 }
  have hkerInj : Function.Injective kerToL := fun _ _ h ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : proj.ker ↦ z.1) (kerEquiv.injective h)))
  have hlo : Collision.IsLeftOrderable H :=
    Flagship2.isLeftOrderable_of_hom q
      (Collision.IsLeftOrderable.of_injective kerToL hkerInj
        (isLeftOrderable_multiplicative_fin_int 4))
      Flagship2.isLeftOrderable_multiplicative_int
  have hle := Collision.collisionCapacity_le_index_of_isLeftOrderable H hlo
  rwa [hidx] at hle

/-- **Irreducible Higher-Rank Unit-Collision Separation.** -/
theorem separation :
    IsMulTorsionFree Irred4D.G ∧
      Collision.collisionCapacity Irred4D.G = 2 ∧
      ¬ UniqueProds Irred4D.G ∧
      Collision.mUnit Irred4D.G ≠ ⊤ ∧
      ∀ (R : Type v) [CommRing R] [IsDomain R], Collision.HasTrivialUnits R Irred4D.G := by
  -- Deduce torsion-freeness via `isMulTorsionFree_of_parity` along `dihedralEquivUniversalCoxeter`.
  let iso := dihedralEquivUniversalCoxeter
  let π' : Irred4D.G →* UniversalCoxeter (Fin 2) := iso.toMonoidHom.comp proj
  have hker_eq : ∀ g : Irred4D.G, g ∈ π'.ker ↔ g ∈ proj.ker := fun g ↦ by
    change iso (proj g) = 1 ↔ proj g = 1
    exact map_eq_one_iff iso iso.injective
  let e' : π'.ker ≃* Multiplicative (Fin 4 → ℤ) :=
    (MulEquiv.subgroupCongr (Subgroup.ext hker_eq)).trans kerEquiv
  let a : Fin 2 → Irred4D.G
    | 0 => genSG
    | 1 => genTG
  have ha : ∀ i : Fin 2, π' (a i) = universalGen i := fun i ↦ by
    fin_cases i
    · change iso (proj genSG) = universalGen 0
      rw [proj_genSG]; exact dihedralEquivUniversalCoxeter_sr0
    · change iso (proj genTG) = universalGen 1
      rw [proj_genTG]; exact dihedralEquivUniversalCoxeter_sr1
  let φ : Fin 2 → (Fin 4 → ℤ) →+ ℝ
    | 0 => phiS
    | 1 => phiT
  have htf : IsMulTorsionFree Irred4D.G :=
    isMulTorsionFree_of_parity π' e' a ha φ
      (fun i v ↦ by fin_cases i; exacts [phiS_inv v, phiT_inv v])
      (fun i v ↦ by fin_cases i; exacts [phiS_par v, phiT_par v])
  have hnonUP : ¬ UniqueProds Irred4D.G := not_uniqueProds_irred4D
  have hge2 : (2 : ℕ∞) ≤ Collision.collisionCapacity Irred4D.G :=
    Collision.two_le_collisionCapacity_of_not_uniqueProds hnonUP
  have hcap : Collision.collisionCapacity Irred4D.G = 2 :=
    le_antisymm collisionCapacity_le_two hge2
  have hmUnit : Collision.mUnit Irred4D.G ≠ ⊤ := fun htop ↦
    hnonUP (Collision.uniqueProds_iff_mUnit_eq_top.mpr htop)
  have hprod : 1 ≤ |(1 : ℝ) * (2 + tau)| := by
    have hgt : 1 ≤ 2 + tau := by linarith [tau_pos]
    rw [one_mul, abs_of_nonneg (by linarith)]
    exact hgt
  have htriv : ∀ (R : Type v) [CommRing R] [IsDomain R], Collision.HasTrivialUnits R Irred4D.G :=
    hasTrivialUnits_of_dihedralRealWidth proj kerEquiv genSG genTG proj_genSG proj_genTG
      phiS phiT 1 (2 + tau) hprod phiS_inv phiT_inv phiS_par phiT_par phi_cross_s phi_cross_t
  exact ⟨htf, hcap, hnonUP, hmUnit, htriv⟩

end UnitGen.Proofs.Irred4D
