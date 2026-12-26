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

Proves `UnitGen.Proofs.Irred4D.separation`: the affine subgroup
`UnitGen.Irred4D.G ≤ Equiv.Perm (Fin 4 → ℤ)` is torsion-free, has collision capacity `2` (hence
fails `UniqueProds` and has `mUnit G ≠ ⊤`), and has only trivial units over every commutative
integral domain `R`. Entrywise positivity of `matS * matT` identifies the linear quotient with
`DihedralGroup 0`, golden-ratio eigenforms in `ℤ[(1 + √5)/2]` feed the real dihedral criterion
(`hasTrivialUnits_of_dihedralRealWidth`), and four coset-separated glides witness failure of
`UniqueProds`.
-/

@[expose] public section

namespace UnitGen.Proofs.Irred4D

open Finset Flagship2.TwoGlide Matrix UnitGen UnitGen.Irred4D UnitGen.MultiGlide
open scoped Pointwise

universe v

/-! ### Faithfulness of `evalMat : DihedralGroup 0 →* Matrix (Fin 4) (Fin 4) ℤ` -/

private theorem matS_mod2 : matS.map (Int.castRingHom (ZMod 2)) = 1 := by
  ext r c; fin_cases r <;> fin_cases c <;> decide

private theorem matT_mod2 : matT.map (Int.castRingHom (ZMod 2)) = 1 := by
  ext r c; fin_cases r <;> fin_cases c <;> decide

private def evalMatCox : UniversalCoxeter (Fin 2) →* Matrix (Fin 4) (Fin 4) ℤ :=
  universalCoxeterLift (fun i : Fin 2 ↦ if i = 0 then matS else matT)
    (fun i ↦ by fin_cases i; exacts [matS_sq, matT_sq])

private def evalMat : DihedralGroup 0 →* Matrix (Fin 4) (Fin 4) ℤ :=
  evalMatCox.comp dihedralEquivUniversalCoxeter.toMonoidHom

private theorem evalMat_sr0 : evalMat (DihedralGroup.sr 0) = matS := by
  change evalMatCox (dihedralEquivUniversalCoxeter (DihedralGroup.sr 0)) = matS
  rw [dihedralEquivUniversalCoxeter_sr0, evalMatCox, universalCoxeterLift_gen]; rfl

private theorem evalMat_sr1 : evalMat (DihedralGroup.sr 1) = matT := by
  change evalMatCox (dihedralEquivUniversalCoxeter (DihedralGroup.sr 1)) = matT
  rw [dihedralEquivUniversalCoxeter_sr1, evalMatCox, universalCoxeterLift_gen]; rfl

private theorem evalMat_r1 : evalMat (DihedralGroup.r 1) = matS * matT := by
  rw [show (DihedralGroup.r 1 : DihedralGroup 0) = DihedralGroup.sr 0 * DihedralGroup.sr 1 from rfl,
    map_mul, evalMat_sr0, evalMat_sr1]

/-- Every entry of `matS * matT` is nonnegative and every diagonal entry is at least `3`,
forcing `(matS * matT) ^ m ≠ 1` for all `m ≥ 1`. -/
private theorem matST_pow_ne_one {m : ℕ} (hm : 0 < m) : (matS * matT) ^ m ≠ 1 := by
  set R := matS * matT
  have hnn : ∀ i j : Fin 4, 0 ≤ R i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [R, matS, matT]
  have hdiag : ∀ i : Fin 4, 3 ≤ R i i := fun i ↦ by fin_cases i <;> simp [R, matS, matT]
  have hgrow : ∀ k : ℕ, ∀ i : Fin 4, (3 : ℤ) ^ k ≤ (R ^ k *ᵥ fun _ ↦ (1 : ℤ)) i := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ k ih =>
      intro i
      rw [pow_succ' R k, ← mulVec_mulVec]
      have hterm : R i i * (R ^ k *ᵥ fun _ ↦ (1 : ℤ)) i ≤ (R *ᵥ (R ^ k *ᵥ fun _ ↦ (1 : ℤ))) i :=
        Finset.single_le_sum (f := fun j : Fin 4 ↦ R i j * (R ^ k *ᵥ fun _ ↦ (1 : ℤ)) j)
          (fun j _ ↦ mul_nonneg (hnn i j) (le_trans (by positivity) (ih j))) (Finset.mem_univ i)
      calc (3 : ℤ) ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ']
        _ ≤ 3 * (R ^ k *ᵥ fun _ ↦ (1 : ℤ)) i := mul_le_mul_of_nonneg_left (ih i) (by norm_num)
        _ ≤ R i i * (R ^ k *ᵥ fun _ ↦ (1 : ℤ)) i :=
            mul_le_mul_of_nonneg_right (hdiag i) (le_trans (by positivity) (ih i))
        _ ≤ (R *ᵥ (R ^ k *ᵥ fun _ ↦ (1 : ℤ))) i := hterm
  intro h1
  have h0 := hgrow m 0; rw [h1, one_mulVec] at h0
  have h3m : (3 : ℤ) ≤ 3 ^ m := by
    calc (3 : ℤ) = 3 ^ 1 := (pow_one 3).symm
      _ ≤ 3 ^ m := pow_le_pow_right₀ (by norm_num) hm
  omega

private theorem evalMat_injective : Function.Injective evalMat := by
  have htr_conj : ∀ g x : DihedralGroup 0, (evalMat (g * x * g⁻¹)).trace = (evalMat x).trace := fun g x ↦ by
    rw [map_mul, map_mul, Matrix.trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul]
  have hsr_ne1 : ∀ k : ZMod 0, evalMat (DihedralGroup.sr k) ≠ 1 := fun k h1 ↦ by
    have htr1 : (1 : Matrix (Fin 4) (Fin 4) ℤ).trace = 4 := by simp [Matrix.trace, Matrix.diag]
    have htrS : matS.trace = 0 := by simp [Matrix.trace, Matrix.diag, matS, Fin.sum_univ_four]
    have htrT : matT.trace = 0 := by simp [Matrix.trace, Matrix.diag, matT, Fin.sum_univ_four]
    let kz : ℤ := zMod0ToInt k
    have htr_eq : (evalMat (DihedralGroup.sr k)).trace = 0 := by
      by_cases hev : kz % 2 = 0
      · rw [show DihedralGroup.sr k = DihedralGroup.r (intToZMod0 (-(kz / 2))) * DihedralGroup.sr 0 *
            (DihedralGroup.r (intToZMod0 (-(kz / 2))))⁻¹ by
          change DihedralGroup.sr k = DihedralGroup.sr (0 - intToZMod0 (-(kz / 2)) + (-intToZMod0 (-(kz / 2))))
          congr 1; change kz = 0 - -(kz / 2) + -(-(kz / 2)); omega, htr_conj, evalMat_sr0, htrS]
      · rw [show DihedralGroup.sr k = DihedralGroup.r (intToZMod0 (-(kz / 2))) * DihedralGroup.sr 1 *
            (DihedralGroup.r (intToZMod0 (-(kz / 2))))⁻¹ by
          change DihedralGroup.sr k = DihedralGroup.sr (1 - intToZMod0 (-(kz / 2)) + (-intToZMod0 (-(kz / 2))))
          congr 1; change kz = 1 - -(kz / 2) + -(-(kz / 2)); omega, htr_conj, evalMat_sr1, htrT]
    rw [h1, htr1] at htr_eq; omega
  intro x y hxy
  have h1 : evalMat (x⁻¹ * y) = 1 := by rw [map_mul, ← hxy, ← map_mul, inv_mul_cancel, map_one]
  suffices h : x⁻¹ * y = 1 from inv_mul_eq_one.mp h
  cases hz : x⁻¹ * y with
  | sr k => exact (hsr_ne1 k (hz ▸ h1)).elim
  | r k =>
    rw [hz] at h1
    let kz : ℤ := zMod0ToInt k
    have hr_pow : ∀ m : ℕ, evalMat (DihedralGroup.r (intToZMod0 m)) = (matS * matT) ^ m := fun m ↦ by
      induction m with
      | zero => exact map_one evalMat
      | succ m ih =>
        rw [show (DihedralGroup.r (intToZMod0 (m + 1 : ℕ)) : DihedralGroup 0) =
          DihedralGroup.r (intToZMod0 m) * DihedralGroup.r 1 from rfl, map_mul, ih, evalMat_r1, pow_succ]
    have hkz : kz = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1_inv : evalMat (DihedralGroup.r (-k)) = 1 := by
          have : evalMat (DihedralGroup.r k) * evalMat (DihedralGroup.r (-k)) = 1 := by
            rw [← map_mul, show DihedralGroup.r (-k) = (DihedralGroup.r k)⁻¹ from rfl, mul_inv_cancel, map_one]
          simpa [h1] using this
        rw [show -k = intToZMod0 ((-kz).toNat : ℕ) by change -kz = ((-kz).toNat : ℤ); omega, hr_pow] at h1_inv
        exact matST_pow_ne_one (by omega) h1_inv
      · rw [show k = intToZMod0 (kz.toNat : ℕ) by change kz = (kz.toNat : ℤ); omega, hr_pow] at h1
        exact matST_pow_ne_one (by omega) h1
    change DihedralGroup.r (intToZMod0 kz) = DihedralGroup.r 0; rw [hkz]; rfl

/-! ### Projection `proj : Irred4D.G →* DihedralGroup 0` and kernel `2ℤ⁴` -/

private theorem G_le_pullback : Irred4D.G ≤ affinePullbackSubgroup evalMat := by
  rw [Irred4D.G, Subgroup.closure_le]
  rintro x ((rfl | rfl) | ⟨v, rfl⟩)
  · exact ⟨affineGlide_mem_congr2Affine matS_sq matS_vecS matS_mod2, DihedralGroup.sr 0, by
      rw [evalMat_sr0]; exact (permLinPart_eq_of_affine (M := matS) (t := vecS) fun _ ↦ rfl).symm⟩
  · exact ⟨affineGlide_mem_congr2Affine matT_sq matT_vecT matT_mod2, DihedralGroup.sr 1, by
      rw [evalMat_sr1]; exact (permLinPart_eq_of_affine (M := matT) (t := vecT) fun _ ↦ rfl).symm⟩
  · exact ⟨evenTrans_mem_congr2Affine v, 1, by
      rw [map_one]
      exact (permLinPart_eq_of_affine (M := 1) (t := (2 : ℤ) • v) fun y ↦ by
        change y + (2 : ℤ) • v = 1 *ᵥ y + (2 : ℤ) • v; simp).symm⟩

private def genSG : Irred4D.G := ⟨genS, Subgroup.subset_closure (.inl (.inl rfl))⟩
private def genTG : Irred4D.G := ⟨genT, Subgroup.subset_closure (.inl (.inr rfl))⟩
private def transG (v : Fin 4 → ℤ) : Irred4D.G := ⟨evenTrans v, Subgroup.subset_closure (.inr ⟨v, rfl⟩)⟩

private noncomputable def proj : Irred4D.G →* DihedralGroup 0 :=
  factorLinProj evalMat evalMat_injective G_le_pullback

private theorem proj_genSG : proj genSG = DihedralGroup.sr 0 :=
  evalMat_injective <| by
    rw [proj, evalMat_factorLinProj, evalMat_sr0]
    exact permLinPart_eq_of_affine (M := matS) (t := vecS) fun _ ↦ rfl

private theorem proj_genTG : proj genTG = DihedralGroup.sr 1 :=
  evalMat_injective <| by
    rw [proj, evalMat_factorLinProj, evalMat_sr1]
    exact permLinPart_eq_of_affine (M := matT) (t := vecT) fun _ ↦ rfl

private theorem proj_transG (v : Fin 4 → ℤ) : proj (transG v) = 1 :=
  evalMat_injective <| by
    rw [proj, evalMat_factorLinProj, map_one]
    exact permLinPart_eq_of_affine (M := 1) (t := (2 : ℤ) • v) fun y ↦ by
      change y + (2 : ℤ) • v = 1 *ᵥ y + (2 : ℤ) • v; simp

private def mod2Dihedral : DihedralGroup 0 →* Multiplicative (Fin 4 → ZMod 2) :=
  (universalCoxeterLift (fun i : Fin 2 ↦ Multiplicative.ofAdd fun k ↦
      if i = 0 then (vecS k : ZMod 2) else (vecT k : ZMod 2)) fun i ↦
    Multiplicative.toAdd.injective (funext fun k ↦ by
      have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
      simp [toAdd_mul, h2])).comp dihedralEquivUniversalCoxeter.toMonoidHom

private theorem mod2Trans_eq_mod2Dihedral (g : Irred4D.G) :
    mod2TransHom 4 ⟨g.1, (G_le_pullback g.2).1⟩ = mod2Dihedral (proj g) := by
  let toAff : Irred4D.G →* congr2AffineSubgroup 4 :=
    { toFun := fun x ↦ ⟨x.1, (G_le_pullback x.2).1⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  let eqSub := MonoidHom.eqLocus ((mod2TransHom 4).comp toAff) (mod2Dihedral.comp proj)
  have hle : Irred4D.G ≤ eqSub.map Irred4D.G.subtype := by
    change Subgroup.closure ({genS, genT} ∪ Set.range (evenTrans (n := 4))) ≤ _
    rw [Subgroup.closure_le]
    rintro y ((rfl | rfl) | ⟨v, rfl⟩)
    · refine ⟨genSG, ?_, rfl⟩
      change mod2TransHom 4 (toAff genSG) = mod2Dihedral (proj genSG)
      rw [proj_genSG, mod2Dihedral, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        dihedralEquivUniversalCoxeter_sr0, universalCoxeterLift_gen]
      exact Multiplicative.toAdd.injective (funext fun k ↦ by
        change ((matS *ᵥ 0 + vecS) k : ZMod 2) = (vecS k : ZMod 2); simp)
    · refine ⟨genTG, ?_, rfl⟩
      change mod2TransHom 4 (toAff genTG) = mod2Dihedral (proj genTG)
      rw [proj_genTG, mod2Dihedral, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        dihedralEquivUniversalCoxeter_sr1, universalCoxeterLift_gen]
      exact Multiplicative.toAdd.injective (funext fun k ↦ by
        change ((matT *ᵥ 0 + vecT) k : ZMod 2) = _; simp)
    · refine ⟨transG v, ?_, rfl⟩
      change mod2TransHom 4 (toAff (transG v)) = mod2Dihedral (proj (transG v))
      rw [proj_transG, map_one]
      exact Multiplicative.toAdd.injective (funext fun k ↦ by
        change ((0 + (2 : ℤ) • v) k : ZMod 2) = 0
        have h20 : (2 : ZMod 2) = 0 := by decide
        simp [h20])
  obtain ⟨y, hy, hyx⟩ := hle g.2
  exact Subtype.ext hyx ▸ hy

private theorem ker_surj (g : proj.ker) : ∃ v : Fin 4 → ℤ, g.1.1 = evenTrans v :=
  eq_evenTrans_of_lin_eq_one ⟨g.1.1, (G_le_pullback g.1.2).1⟩
    (by rw [← evalMat_factorLinProj evalMat evalMat_injective G_le_pullback g.1,
      show factorLinProj evalMat evalMat_injective G_le_pullback g.1 = 1 from g.2, map_one])
    (by rw [mod2Trans_eq_mod2Dihedral g.1, g.2, map_one])

private noncomputable def kerEquiv : proj.ker ≃* Multiplicative (Fin 4 → ℤ) :=
  kerEquivEvenTrans proj (fun v ↦ (transG v).2) proj_transG ker_surj

private theorem conjAddEquiv_genSG (v : Fin 4 → ℤ) :
    conjAddEquiv proj kerEquiv genSG v = matS *ᵥ v :=
  conjAddEquiv_kerEquivEvenTrans_glide proj _ proj_transG ker_surj matS_sq matS_vecS genSG.2 v

private theorem conjAddEquiv_genTG (v : Fin 4 → ℤ) :
    conjAddEquiv proj kerEquiv genTG v = matT *ᵥ v :=
  conjAddEquiv_kerEquivEvenTrans_glide proj _ proj_transG ker_surj matT_sq matT_vecT genTG.2 v

private theorem squareVec_genSG :
    squareVec proj kerEquiv genSG (by rw [map_pow, proj_genSG, sq]; rfl) = vecS :=
  squareVec_kerEquivEvenTrans_glide proj _ proj_transG ker_surj matS_sq matS_vecS genSG.2 _

private theorem squareVec_genTG :
    squareVec proj kerEquiv genTG (by rw [map_pow, proj_genTG, sq]; rfl) = vecT :=
  squareVec_kerEquivEvenTrans_glide proj _ proj_transG ker_surj matT_sq matT_vecT genTG.2 _

/-! ### Golden-ratio real eigenforms in `ℤ[(1 + √5)/2]` -/

private noncomputable def tau : ℝ := (1 + Real.sqrt 5) / 2

private theorem tau_sq : tau ^ 2 = tau + 1 := by
  unfold tau; have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num); nlinarith

private theorem tau_pos : 0 < tau := by
  unfold tau; linarith [Real.sqrt_nonneg 5]

private theorem one_ne_two_mul_ztau (a b : ℤ) : (1 : ℝ) ≠ 2 * ((a : ℝ) + (b : ℝ) * tau) := by
  intro heq
  have h1 : (1 - 2 * (a : ℝ) - (b : ℝ)) = (b : ℝ) * Real.sqrt 5 := by unfold tau at heq; linarith
  have hsq : (1 - 2 * a - b) ^ 2 = 5 * b ^ 2 := by
    exact_mod_cast (by
      have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      push_cast; rw [h1, mul_pow, h5]; ring :
      ((1 - 2 * a - b : ℤ) : ℝ) ^ 2 = ((5 * b ^ 2 : ℤ) : ℝ))
  rcases Int.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have : (1 - 2 * a - (k + k)) ^ 2 = 2 * (2 * (a + k) ^ 2 - 2 * (a + k)) + 1 := by ring
    have : 5 * (k + k) ^ 2 = 2 * (10 * k ^ 2) := by ring
    omega
  · have : (1 - 2 * a - (2 * k + 1)) ^ 2 = 2 * (2 * (a + k) ^ 2) := by ring
    have : 5 * (2 * k + 1) ^ 2 = 2 * (10 * k ^ 2 + 10 * k + 2) + 1 := by ring
    omega

private noncomputable def phiS : (Fin 4 → ℤ) →+ ℝ where
  toFun v := (v 0 : ℝ) + tau * (v 1 : ℝ)
  map_zero' := by simp
  map_add' _ _ := by simp; ring

private noncomputable def phiT : (Fin 4 → ℤ) →+ ℝ where
  toFun v := (2 + tau) * (v 0 : ℝ) + (1 + 3 * tau) * (v 1 : ℝ) + (v 2 : ℝ) + tau * (v 3 : ℝ)
  map_zero' := by simp
  map_add' _ _ := by simp; ring

private theorem phiS_inv (v : Fin 4 → ℤ) : phiS (conjAddEquiv proj kerEquiv genSG v) = phiS v := by
  rw [conjAddEquiv_genSG]; simp [phiS, matS, dotProduct, Fin.sum_univ_four]

private theorem phiT_inv (v : Fin 4 → ℤ) : phiT (conjAddEquiv proj kerEquiv genTG v) = phiT v := by
  rw [conjAddEquiv_genTG]
  simp only [phiT, matT, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast; ring

private theorem phiS_par (v : Fin 4 → ℤ) :
    phiS (squareVec proj kerEquiv genSG (by rw [map_pow, proj_genSG, sq]; rfl)) ≠ 2 * phiS v := by
  rw [squareVec_genSG, show phiS vecS = 1 by simp [phiS, vecS]]
  simpa [phiS, mul_comm] using one_ne_two_mul_ztau (v 0) (v 1)

private theorem phiT_par (v : Fin 4 → ℤ) :
    phiT (squareVec proj kerEquiv genTG (by rw [map_pow, proj_genTG, sq]; rfl)) ≠ 2 * phiT v := by
  rw [squareVec_genTG, show phiT vecT = 1 by simp [phiT, vecT]; ring]
  rw [show phiT v = ((2 * v 0 + v 1 + v 2 : ℤ) : ℝ) + ((v 0 + 3 * v 1 + v 3 : ℤ) : ℝ) * tau by
    simp only [phiT, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; push_cast; ring]
  exact one_ne_two_mul_ztau (2 * v 0 + v 1 + v 2) (v 0 + 3 * v 1 + v 3)

private theorem phi_cross_s (v : Fin 4 → ℤ) :
    phiT v + phiT (conjAddEquiv proj kerEquiv genSG v) = 2 * (2 + tau) * phiS v := by
  rw [conjAddEquiv_genSG]
  simp only [phiS, phiT, matS, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast; linear_combination (-2 * (v 1 : ℝ)) * tau_sq

private theorem phi_cross_t (v : Fin 4 → ℤ) :
    phiS v + phiS (conjAddEquiv proj kerEquiv genTG v) = 2 * 1 * phiT v := by
  rw [conjAddEquiv_genTG]
  simp only [phiS, phiT, matT, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast; ring

/-! ### Four-glide failure of `UniqueProds` in `Irred4D.G` -/

private def irredChart : LatticeChart (Fin 4 → ℤ) Irred4D.G where
  f := transG
  map_add u v := Subtype.ext (evenTrans_add u v)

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
    change matS *ᵥ (matT *ᵥ (matS *ᵥ x + vecS) + vecT) + vecS = (matS * matT * matS) *ᵥ x + gSqVec 2
    simp only [mulVec_add, ← mulVec_mulVec, add_assoc]; rw [← hconst]; simp only [mulVec_add, add_assoc]
  · have hconst : matT *ᵥ (matS *ᵥ (matT *ᵥ (matS *ᵥ vecT + vecS) + vecT) + vecS) + vecT = gSqVec 3 := by decide
    change matT *ᵥ (matS *ᵥ (matT *ᵥ (matS *ᵥ (matT *ᵥ x + vecT) + vecS) + vecT) + vecS) + vecT =
      (matT * matS * matT * matS * matT) *ᵥ x + gSqVec 3
    simp only [mulVec_add, ← mulVec_mulVec, add_assoc]; rw [← hconst]; simp only [mulVec_add, add_assoc]

private theorem gMat_sq (idx : Fin 4) : gMat idx * gMat idx = 1 := by
  have hconj : ∀ A B : Matrix (Fin 4) (Fin 4) ℤ, A * A = 1 → B * B = 1 → (A * B * A) * (A * B * A) = 1 :=
    fun A B hA hB ↦ by
      calc (A * B * A) * (A * B * A) = A * B * (A * A) * B * A := by simp only [mul_assoc]
        _ = A * (B * B) * A := by rw [hA, mul_one]; simp only [mul_assoc]
        _ = 1 := by rw [hB, mul_one, hA]
  fin_cases idx
  · exact matS_sq
  · exact matT_sq
  · exact hconj matS matT matS_sq matT_sq
  · change gMat 3 * gMat 3 = 1
    have h3 : gMat 3 = matT * gMat 2 * matT := by simp [gMat, mul_assoc]
    rw [h3]; exact hconj matT (gMat 2) matT_sq (hconj matS matT matS_sq matT_sq)

private theorem gMat_fix (idx : Fin 4) : gMat idx *ᵥ gSqVec idx = gSqVec idx := by fin_cases idx <;> decide
private theorem gMat_flip (idx : Fin 4) : gMat idx *ᵥ gFlip idx = -gFlip idx := by fin_cases idx <;> decide

private def mkGlide (idx : Fin 4) (M : ℕ) : Glide irredChart where
  b := gElt idx
  w := gSqVec idx
  u := (M : ℤ) • gFlip idx
  s := { toFun := fun v ↦ gMat idx *ᵥ v, map_zero' := mulVec_zero _, map_add' := mulVec_add _ }
  act v := Subtype.ext (by
    ext x k
    change (gElt idx).1 (x + (2 : ℤ) • v) k = ((gElt idx).1 x + (2 : ℤ) • (gMat idx *ᵥ v)) k
    rw [gElt_eq_affine, gElt_eq_affine, mulVec_add, mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
  sq := Subtype.ext (by
    ext x k
    change (gElt idx).1 ((gElt idx).1 x) k = (x + (2 : ℤ) • gSqVec idx) k
    rw [gElt_eq_affine, gElt_eq_affine, mulVec_add, mulVec_mulVec, gMat_sq, one_mulVec, gMat_fix]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
  fix := gMat_fix idx
  flip := by change gMat idx *ᵥ ((M : ℤ) • gFlip idx) = -((M : ℤ) • gFlip idx); rw [mulVec_smul, gMat_flip, smul_neg]

private def inBand (rLo rHi srLo srHi : ℤ) : DihedralGroup 0 → Prop
  | DihedralGroup.r k => rLo ≤ zMod0ToInt k ∧ zMod0ToInt k ≤ rHi
  | DihedralGroup.sr k => srLo ≤ zMod0ToInt k ∧ zMod0ToInt k ≤ srHi

set_option linter.unusedDecidableInType false in
private theorem not_uniqueProds_irred4D_aux
    [DecidableEq (Fin 4 → ℤ)] [DecidableEq Irred4D.G] :
    ¬ UniqueProds Irred4D.G := by
  let adjRed : Matrix (Fin 4) (Fin 4) ℤ :=
    !![80, -80, 72, -54; -186, 150, 0, 9; -23, -13, 0, -9; 1, -1, 0, 0]
  have hinv_id : ∀ z : Fin 4 → ℤ, (72 : ℤ) • z = ∑ j : Fin 4, (adjRed *ᵥ z) j • gFlip j := fun z ↦ by
    ext k; fin_cases k <;> simp [adjRed, gFlip, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring
  let c : Fin 4 → ℤ := gSqVec 0 + gSqVec 1 + gSqVec 2 + gSqVec 3
  let α : (Fin 4 → ℤ) → Fin 4 → ℤ := fun z ↦ adjRed *ᵥ (z - c)
  let Y0 : Finset (Fin 4 → ℤ) := multiCore [mkGlide 3 0, mkGlide 2 0, mkGlide 1 0, mkGlide 0 0]
  obtain ⟨M, hM_gt⟩ : ∃ M : ℕ, Y0.sup (fun z ↦ ∑ j : Fin 4, (α z j).natAbs) < M := ⟨_, Nat.lt_succ_self _⟩
  have hcore_eq : multiCore [mkGlide 3 M, mkGlide 2 M, mkGlide 1 M, mkGlide 0 M] = Y0 :=
    multiCore_congr (.cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ .nil))))
  have hband_step : ∀ (idx : Fin 4) (d : ℤ) (a b c1 d1 a' b' c1' d1' : ℤ)
      (S_core : Finset (Fin 4 → ℤ)) (A : Finset Irred4D.G),
      proj (gElt idx) = DihedralGroup.sr (intToZMod0 d) →
      (∀ x ∈ A, inBand a b c1 d1 (proj x)) →
      (∀ k : ℤ, a ≤ k ∧ k ≤ b → ¬ (c1 ≤ d + k ∧ d + k ≤ d1)) →
      (∀ k : ℤ, c1 ≤ k ∧ k ≤ d1 → ¬ (a ≤ k - d ∧ k - d ≤ b)) →
      (∀ k : ℤ, a ≤ k ∧ k ≤ b → (a' ≤ k ∧ k ≤ b') ∧ (c1' ≤ d + k ∧ d + k ≤ d1')) →
      (∀ k : ℤ, c1 ≤ k ∧ k ≤ d1 → (c1' ≤ k ∧ k ≤ d1') ∧ (a' ≤ k - d ∧ k - d ≤ b')) →
      (mkGlide idx M).Sep A ∧
      ∀ x ∈ (mkGlide idx M).leftSet S_core * A, inBand a' b' c1' d1' (proj x) := by
    intro idx d a b c1 d1 a' b' c1' d1' S_core A hpd hA hdisjR hdisjSR hQR hQSR
    constructor
    · intro i j x hx y hy heq
      have hπ := congrArg proj heq
      simp only [irredChart, mkGlide, map_mul, proj_transG, one_mul, hpd] at hπ
      have hhy := hA y hy; have hhx := hπ ▸ hA x hx
      cases hs : proj y with
      | r k => rw [hs] at hhy hhx; exact hdisjR (zMod0ToInt k) hhy hhx
      | sr k => rw [hs] at hhy hhx; exact hdisjSR (zMod0ToInt k) hhy hhx
    · intro x hx
      obtain ⟨l, hl, y, hy, rfl⟩ := mem_mul.mp hx
      obtain ⟨t, _, hl'⟩ := mem_biUnion.mp hl
      rw [map_mul]
      have hhy := hA y hy
      rcases mem_union.mp hl' with h | h <;> obtain ⟨e, _, rfl⟩ := mem_image.mp h
      · simp only [Glide.leftEven, irredChart, proj_transG, one_mul]
        cases hs : proj y with
        | r k => rw [hs] at hhy; exact (hQR (zMod0ToInt k) hhy).1
        | sr k => rw [hs] at hhy; exact (hQSR (zMod0ToInt k) hhy).1
      · simp only [Glide.leftOdd, irredChart, mkGlide, map_mul, proj_transG, one_mul, hpd]
        cases hs : proj y with
        | r k => rw [hs] at hhy; exact (hQR (zMod0ToInt k) hhy).2
        | sr k => rw [hs] at hhy; exact (hQSR (zMod0ToInt k) hhy).2
  have hA0 : ∀ x ∈ multiLeft ([] : List (Glide irredChart)), inBand 0 0 1 0 (proj x) := fun x hx ↦ by
    rw [multiLeft, mem_singleton] at hx; subst hx; rw [map_one]; exact ⟨le_rfl, le_rfl⟩
  obtain ⟨hsep0, hA1⟩ := hband_step 0 0 0 0 1 0 0 0 0 0 _ _ proj_genSG hA0
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨hsep1, hA2⟩ := hband_step 1 1 0 0 0 0 (-1) 0 0 1 _ _ proj_genTG hA1
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨hsep2, hA3⟩ := hband_step 2 (-1) (-1) 0 0 1 (-1) 2 (-2) 1 _ _
    (by simp only [gElt, map_mul, proj_genSG, proj_genTG]; rfl) hA2
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨hsep3, _⟩ := hband_step 3 3 (-1) 2 (-2) 1 (-10) 10 (-10) 10 ∅ _
    (by simp only [gElt, map_mul, proj_genSG, proj_genTG]; rfl) hA3
    (by omega) (by omega) (by omega) (by omega)
  apply not_uniqueProds_of_glides [mkGlide 3 M, mkGlide 2 M, mkGlide 1 M, mkGlide 0 M]
    (List.cons_ne_nil _ _) ⟨hsep3, hsep2, hsep1, hsep0, trivial⟩
  intro y hy
  have hle_sup := Finset.le_sup (f := fun z ↦ ∑ j : Fin 4, (α z j).natAbs) (hcore_eq ▸ hy)
  let K : ℤ := 144 * (M : ℤ)
  have hα_bd : ∀ j : Fin 4, -K ≤ α y j ∧ α y j ≤ K := fun j ↦ by
    have := Finset.single_le_sum (f := fun i : Fin 4 ↦ (α y i).natAbs)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    dsimp [K]; omega
  have hspan : K • (y - c) = ∑ j : Fin 4, α y j • ((M : ℤ) • gFlip j + (M : ℤ) • gFlip j) := by
    have h1 := congrArg ((2 * (M : ℤ)) • ·) (hinv_id (y - c))
    rw [smul_smul, Finset.smul_sum, show 2 * (M : ℤ) * 72 = K by dsimp [K]; ring] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun j _ ↦ by
      ext k; simp only [α, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  refine hasReturnCycle_of_box (by dsimp [K]; omega) hα_bd hspan fun σ ↦ ?_
  simp only [multiCorners, mem_biUnion, mem_insert, mem_singleton]
  let s (j : Fin 4) : Fin 4 → ℤ :=
    if σ j then (M : ℤ) • gFlip j + (M : ℤ) • gFlip j
    else -((M : ℤ) • gFlip j) + -((M : ℤ) • gFlip j)
  refine ⟨gSqVec 0 + s 0 + gSqVec 1 + s 1 + gSqVec 2 + s 2,
    ⟨gSqVec 0 + s 0 + gSqVec 1 + s 1, ⟨gSqVec 0 + s 0, ⟨0, rfl, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · cases h0 : σ 0 <;> simp [mkGlide, s, h0]
  · cases h1 : σ 1 <;> simp [mkGlide, s, h1]
  · cases h2 : σ 2 <;> simp [mkGlide, s, h2]
  · cases h3 : σ 3 <;> [right; left] <;>
      · unfold boxCorner
        simp only [c, s, h3, mkGlide, Fin.sum_univ_four, Bool.false_eq_true, ↓reduceIte]; abel

private theorem not_uniqueProds_irred4D : ¬ UniqueProds Irred4D.G :=
  @not_uniqueProds_irred4D_aux (Classical.decEq _) (Classical.decEq _)

/-! ### Index-2 left-orderable rotation subgroup ceiling and the proof of Theorem D -/

private theorem collisionCapacity_le_two : Collision.collisionCapacity Irred4D.G ≤ 2 := by
  let H := Flagship2.rotSubgroup proj
  have hidx : H.index = 2 := Flagship2.rotSubgroup_index proj genSG proj_genSG
  have : H.FiniteIndex := ⟨by omega⟩
  let rotVal : H → ZMod 0 := fun h ↦ Classical.choose h.2
  have hrotVal : ∀ h : H, proj h.1 = DihedralGroup.r (rotVal h) := fun h ↦ Classical.choose_spec h.2
  let q : H →* Multiplicative ℤ :=
    { toFun := fun h ↦ Multiplicative.ofAdd (zMod0ToInt (rotVal h))
      map_one' := by
        rw [DihedralGroup.r.inj ((hrotVal 1).symm.trans (map_one proj))]; rfl
      map_mul' := fun x y ↦ by
        have hadd : rotVal (x * y) = rotVal x + rotVal y := DihedralGroup.r.inj (by
          rw [← hrotVal (x * y), Subgroup.coe_mul, map_mul, hrotVal x, hrotVal y]; rfl)
        change Multiplicative.ofAdd (zMod0ToInt (rotVal (x * y))) = _
        rw [hadd]; exact ofAdd_add .. }
  let kerToL : q.ker →* Multiplicative (Fin 4 → ℤ) :=
    { toFun := fun x ↦ kerEquiv ⟨x.1.1, by
        change proj x.1.1 = 1
        rw [hrotVal x.1, show rotVal x.1 = 0 from Multiplicative.ofAdd.injective x.2]; rfl⟩
      map_one' := by rw [← map_one kerEquiv]; congr 1
      map_mul' := fun _ _ ↦ by rw [← map_mul kerEquiv]; congr 1 }
  have hkerInj : Function.Injective kerToL := fun _ _ h ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : proj.ker ↦ z.1) (kerEquiv.injective h)))
  have hlo : Collision.IsLeftOrderable H :=
    Flagship2.isLeftOrderable_of_hom q
      (Collision.IsLeftOrderable.of_injective kerToL hkerInj (isLeftOrderable_multiplicative_fin_int 4))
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
  let iso := dihedralEquivUniversalCoxeter
  let π' : Irred4D.G →* UniversalCoxeter (Fin 2) := iso.toMonoidHom.comp proj
  let e' : π'.ker ≃* Multiplicative (Fin 4 → ℤ) :=
    (MulEquiv.subgroupCongr (Subgroup.ext fun g ↦ map_eq_one_iff iso iso.injective)).trans kerEquiv
  let a : Fin 2 → Irred4D.G | 0 => genSG | 1 => genTG
  have ha : ∀ i : Fin 2, π' (a i) = universalGen i := fun i ↦ by
    fin_cases i
    · change iso (proj genSG) = universalGen 0; rw [proj_genSG]; exact dihedralEquivUniversalCoxeter_sr0
    · change iso (proj genTG) = universalGen 1; rw [proj_genTG]; exact dihedralEquivUniversalCoxeter_sr1
  let φ : Fin 2 → (Fin 4 → ℤ) →+ ℝ | 0 => phiS | 1 => phiT
  have htf : IsMulTorsionFree Irred4D.G :=
    isMulTorsionFree_of_parity π' e' a ha φ
      (fun i v ↦ by fin_cases i; exacts [phiS_inv v, phiT_inv v])
      (fun i v ↦ by fin_cases i; exacts [phiS_par v, phiT_par v])
  have hnonUP : ¬ UniqueProds Irred4D.G := not_uniqueProds_irred4D
  have hprod : 1 ≤ |(1 : ℝ) * (2 + tau)| := by
    rw [one_mul, abs_of_nonneg (by linarith [tau_pos])]; linarith [tau_pos]
  exact ⟨htf,
    le_antisymm collisionCapacity_le_two (Collision.two_le_collisionCapacity_of_not_uniqueProds hnonUP),
    hnonUP,
    fun htop ↦ hnonUP (Collision.uniqueProds_iff_mUnit_eq_top.mpr htop),
    hasTrivialUnits_of_dihedralRealWidth proj kerEquiv genSG genTG proj_genSG proj_genTG
      phiS phiT 1 (2 + tau) hprod phiS_inv phiT_inv phiS_par phiT_par phi_cross_s phi_cross_t⟩

end UnitGen.Proofs.Irred4D
