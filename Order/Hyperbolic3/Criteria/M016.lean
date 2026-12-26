module

public import Order.Hyperbolic3.Criteria.Statement
import Order.Hyperbolic3.Criteria.TwoMonoid
import Order.Hyperbolic3.Criteria.M016Data

/-!
# Closed Hyperbolic 3-Manifold `m016(-2, 3)`

This module proves `m016MatGroup_relators` and `m016MatGroup_not_uniqueProds` from Section 3A of
`Order.Hyperbolic3.Criteria.Statement`, lifting the kernel-decided `ℤ[ζ₁₂]` algebra certificate in `Order.Hyperbolic3.Criteria.M016Data` to
`SL₂(ℂ)` and applying `not_uniqueProds_of_orthogonalAxes`.
-/

@[expose] public section

namespace HyperbolicUP.Proof

open Matrix HyperbolicUP.M016Data

section M016

private lemma zeta12_sq : zeta12 ^ 2 = zeta6 := by
  rw [sq]
  apply Complex.ext
  · simp only [Complex.mul_re, zeta12, zeta6]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    linarith
  · simp only [Complex.mul_im, zeta12, zeta6]
    ring

private lemma zeta12_cube : zeta12 ^ 3 = Complex.I := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, zeta12_sq]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.I_re, zeta12, zeta6]
    ring
  · simp only [Complex.mul_im, Complex.I_im, zeta12, zeta6]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    linarith

private lemma zeta12_pow_four : zeta12 ^ 4 = zeta12 ^ 2 - 1 := by
  rw [show (4 : ℕ) = 3 + 1 by rfl, pow_add, pow_one, zeta12_cube, zeta12_sq]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.I_re, Complex.I_im,
      zeta12, zeta6]
    ring
  · simp only [Complex.mul_im, Complex.sub_im, Complex.one_im, Complex.I_re, Complex.I_im,
      zeta12, zeta6]
    ring

private lemma m016U0_add_inv : m016U0 + m016U0⁻¹ = zeta6 := by
  have hq := m016U0_quad
  have hne := m016U0_ne_zero
  field_simp [hne]
  linear_combination hq

/-- Evaluation of `Z12` into `ℂ`. -/
private noncomputable def z12ToC (z : Z12) : ℂ :=
  (z.c0 : ℂ) + (z.c1 : ℂ) * zeta12 + (z.c2 : ℂ) * zeta12 ^ 2 + (z.c3 : ℂ) * zeta12 ^ 3

private lemma z12ToC_zero : z12ToC Z12.zero = 0 := by simp [z12ToC, Z12.zero]
private lemma z12ToC_one : z12ToC Z12.one = 1 := by simp [z12ToC, Z12.one]
private lemma z12ToC_negOne : z12ToC Z12.negOne = -1 := by simp [z12ToC, Z12.negOne]
private lemma z12ToC_two : z12ToC Z12.two = 2 := by simp [z12ToC, Z12.two]
private lemma z12ToC_zeta : z12ToC Z12.zeta = zeta12 := by simp [z12ToC, Z12.zeta]
private lemma z12ToC_zeta2 : z12ToC Z12.zeta2 = zeta12 ^ 2 := by simp [z12ToC, Z12.zeta2]
private lemma z12ToC_zeta3 : z12ToC Z12.zeta3 = zeta12 ^ 3 := by simp [z12ToC, Z12.zeta3]
private lemma z12ToC_negZeta3 : z12ToC Z12.negZeta3 = -(zeta12 ^ 3) := by
  simp [z12ToC, Z12.negZeta3]
private lemma z12ToC_twoZeta2SubOne : z12ToC Z12.twoZeta2SubOne = 2 * zeta12 ^ 2 - 1 := by
  simp [z12ToC, Z12.twoZeta2SubOne]; ring

private lemma z12ToC_add (x y : Z12) : z12ToC (Z12.add x y) = z12ToC x + z12ToC y := by
  simp only [z12ToC, Z12.add, Int.cast_add]; ring

private lemma z12ToC_sub (x y : Z12) : z12ToC (Z12.sub x y) = z12ToC x - z12ToC y := by
  simp only [z12ToC, Z12.sub, Int.cast_sub]; ring

private lemma z12ToC_neg (x : Z12) : z12ToC (Z12.neg x) = -z12ToC x := by
  simp only [z12ToC, Z12.neg, Int.cast_neg]; ring

private lemma z12ToC_mul (x y : Z12) : z12ToC (Z12.mul x y) = z12ToC x * z12ToC y := by
  have h4 : zeta12 ^ 4 = zeta12 ^ 2 - 1 := zeta12_pow_four
  have h5 : zeta12 ^ 5 = zeta12 ^ 3 - zeta12 := by
    rw [show (5 : ℕ) = 4 + 1 by rfl, pow_add, pow_one, h4]; ring
  have h6 : zeta12 ^ 6 = -1 := by
    rw [show (6 : ℕ) = 4 + 2 by rfl, pow_add, h4]; linear_combination h4
  simp only [z12ToC, Z12.mul, Int.cast_add, Int.cast_sub, Int.cast_mul]
  linear_combination
    -(((x.c1 : ℂ) * (y.c3 : ℂ) + (x.c2 : ℂ) * (y.c2 : ℂ) + (x.c3 : ℂ) * (y.c1 : ℂ)) * h4) -
    (((x.c2 : ℂ) * (y.c3 : ℂ) + (x.c3 : ℂ) * (y.c2 : ℂ)) * h5) -
    ((x.c3 : ℂ) * (y.c3 : ℂ) * h6)

private noncomputable abbrev mA : Matrix (Fin 2) (Fin 2) ℂ :=
  (m016GenA : Matrix (Fin 2) (Fin 2) ℂ)
private noncomputable abbrev mB : Matrix (Fin 2) (Fin 2) ℂ :=
  (m016GenB : Matrix (Fin 2) (Fin 2) ℂ)

/-- Evaluation of `M016Alg` into `M₂(ℂ)`. -/
private noncomputable def m016ToMat (x : M016Alg) : Matrix (Fin 2) (Fin 2) ℂ :=
  z12ToC x.x0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) + z12ToC x.x1 • mA +
  z12ToC x.x2 • mB + z12ToC x.x3 • (mA * mB)

private lemma m016ToMat_add (x y : M016Alg) :
    m016ToMat (M016Alg.add x y) = m016ToMat x + m016ToMat y := by
  simp only [m016ToMat, M016Alg.add, z12ToC_add, add_smul]
  abel

private lemma m016ToMat_smul (c : Z12) (x : M016Alg) :
    m016ToMat (M016Alg.smul c x) = z12ToC c • m016ToMat x := by
  simp only [m016ToMat, M016Alg.smul, z12ToC_mul, smul_add, mul_smul]

private lemma mA_sq : mA * mA = -(1 : Matrix (Fin 2) (Fin 2) ℂ) + zeta12 • mA := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mA, m016GenA, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma mB_sq : mB * mB = -(1 : Matrix (Fin 2) (Fin 2) ℂ) + (-(zeta12 ^ 3)) • mB := by
  rw [zeta12_cube]
  have hu := m016U0_ne_zero
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mB, m016GenB, Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hu,
      inv_mul_cancel₀ hu]
  ring

private lemma mB_mul_mA :
    mB * mA = (2 * zeta12 ^ 2 - 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (-(zeta12 ^ 3)) • mA + zeta12 • mB - mA * mB := by
  have hiz : Complex.I * zeta12 = zeta6 - 1 := by
    rw [← zeta12_cube, ← pow_succ, zeta12_pow_four, zeta12_sq]
  rw [zeta12_cube, zeta12_sq]
  have hu := m016U0_add_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mA, mB, m016GenA, m016GenB, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination hu + hiz
  · ring
  · ring
  · linear_combination hu + hiz

private lemma mA_mul_mAB : mA * (mA * mB) = -mB + zeta12 • (mA * mB) := by
  rw [← Matrix.mul_assoc, mA_sq, add_mul, neg_mul, one_mul, smul_mul_assoc]

private lemma mAB_mul_mB : (mA * mB) * mB = -mA + (-(zeta12 ^ 3)) • (mA * mB) := by
  rw [Matrix.mul_assoc, mB_sq, mul_add, mul_neg, mul_one, mul_smul_comm]

private lemma mAB_mul_mA :
    (mA * mB) * mA = (zeta12 ^ 3) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (zeta12 ^ 2) • mA + mB := by
  have h4 := zeta12_pow_four
  rw [Matrix.mul_assoc, mB_mul_mA]
  simp only [mul_sub, mul_add, mul_smul_comm, mul_one, mA_sq, mA_mul_mAB, smul_add, smul_neg,
    smul_smul]
  have hc1 : -(-(zeta12 ^ 3)) = zeta12 ^ 3 := by ring
  have hc2 : (2 * zeta12 ^ 2 - 1) + -(zeta12 ^ 3) * zeta12 = zeta12 ^ 2 := by
    linear_combination -h4
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination (mA i j) * hc2

private lemma mB_mul_mAB :
    mB * (mA * mB) = (-zeta12) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + mA + (zeta12 ^ 2) • mB := by
  have h4 := zeta12_pow_four
  rw [← Matrix.mul_assoc, mB_mul_mA]
  simp only [sub_mul, add_mul, smul_mul_assoc, one_mul, mB_sq, mAB_mul_mB, smul_add, smul_neg,
    smul_smul]
  have hc2 : (2 * zeta12 ^ 2 - 1) + zeta12 * -(zeta12 ^ 3) = zeta12 ^ 2 := by
    linear_combination -h4
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination (mB i j) * hc2

private lemma mAB_sq :
    (mA * mB) * (mA * mB) = -(1 : Matrix (Fin 2) (Fin 2) ℂ) + (zeta12 ^ 2) • (mA * mB) := by
  have hu := m016U0_add_inv
  have hne := m016U0_ne_zero
  have hinv_sq : 1 + m016U0⁻¹ * m016U0⁻¹ = zeta6 * m016U0⁻¹ := by
    have h := congrArg (· * m016U0⁻¹) hu
    rwa [add_mul, mul_inv_cancel₀ hne] at h
  rw [zeta12_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mA, mB, m016GenA, m016GenB, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination hinv_sq
  · linear_combination (zeta12 * m016U0 + Complex.I) * hu
  · linear_combination m016U0_quad

private noncomputable def basisMat (i : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  match i.1 with
  | 0 => 1
  | 1 => mA
  | 2 => mB
  | _ => mA * mB

private lemma m016ToMat_mulBasis (i j : Fin 4) :
    m016ToMat (M016Alg.mulBasis i j) = basisMat i * basisMat j := by
  fin_cases i <;> fin_cases j <;>
    simp only [M016Alg.mulBasis, M016Alg.eOne, M016Alg.eA, M016Alg.eB, M016Alg.eAB,
      m016ToMat, basisMat, z12ToC_zero, z12ToC_one, z12ToC_negOne, z12ToC_zeta, z12ToC_zeta2,
      z12ToC_zeta3, z12ToC_negZeta3, z12ToC_twoZeta2SubOne, z12ToC_neg,
      zero_smul, one_smul, neg_one_smul, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one]
  · exact mA_sq.symm
  · exact mA_mul_mAB.symm
  · rw [mB_mul_mA]; abel
  · exact mB_sq.symm
  · exact mB_mul_mAB.symm
  · exact mAB_mul_mA.symm
  · exact mAB_mul_mB.symm
  · exact mAB_sq.symm

private lemma m016ToMat_mul (x y : M016Alg) :
    m016ToMat (M016Alg.mul x y) = m016ToMat x * m016ToMat y := by
  have hc0 : M016Alg.coeff x 0 = x.x0 := rfl
  have hc1 : M016Alg.coeff x 1 = x.x1 := rfl
  have hc2 : M016Alg.coeff x 2 = x.x2 := rfl
  have hc3 : M016Alg.coeff x 3 = x.x3 := rfl
  have hb0 : basisMat 0 = 1 := rfl
  have hb1 : basisMat 1 = mA := rfl
  have hb2 : basisMat 2 = mB := rfl
  have hb3 : basisMat 3 = mA * mB := rfl
  simp only [M016Alg.mul, m016ToMat_add, m016ToMat_smul, z12ToC_mul, m016ToMat_mulBasis,
    hc0, hc1, hc2, hc3, hb0, hb1, hb2, hb3]
  simp only [m016ToMat, z12ToC_zero, zero_smul, add_zero, zero_add,
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma m016ToMat_tr (x : M016Alg) :
    Matrix.trace (m016ToMat x) = z12ToC (M016Alg.tr x) := by
  have htr1 : Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ) = 2 := by simp
  have htrA : Matrix.trace mA = zeta12 := by
    simp [mA, m016GenA, Matrix.trace_fin_two]
  have htrB : Matrix.trace mB = -(zeta12 ^ 3) := by
    rw [zeta12_cube]
    simp [mB, m016GenB, Matrix.trace_fin_two]
  have htrAB : Matrix.trace (mA * mB) = zeta12 ^ 2 := by
    rw [zeta12_sq, ← m016U0_add_inv]
    simp [mA, mB, m016GenA, m016GenB, Matrix.trace_fin_two]
    ring
  simp only [m016ToMat, M016Alg.tr, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    htr1, htrA, htrB, htrAB, z12ToC_add, z12ToC_mul, z12ToC_two, z12ToC_zeta,
    z12ToC_negZeta3, z12ToC_zeta2]
  ring

private lemma m016ToMat_eOne : m016ToMat M016Alg.eOne = 1 := by
  simp [m016ToMat, M016Alg.eOne, z12ToC_one, z12ToC_zero]

private lemma m016ToMat_eA : m016ToMat M016Alg.eA = mA := by
  simp [m016ToMat, M016Alg.eA, z12ToC_one, z12ToC_zero]

private lemma m016ToMat_eB : m016ToMat M016Alg.eB = mB := by
  simp [m016ToMat, M016Alg.eB, z12ToC_one, z12ToC_zero]

private lemma m016ToMat_inv_of_sl2 {x : M016Alg} {M : Matrix.SpecialLinearGroup (Fin 2) ℂ}
    (hx : m016ToMat x = (M : Matrix (Fin 2) (Fin 2) ℂ)) :
    m016ToMat (M016Alg.inv x) =
      ((M⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hinv : ((M⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.trace (M : Matrix (Fin 2) (Fin 2) ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (M : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_inv]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.adjugate_fin_two, Matrix.trace_fin_two]
  rw [hinv, ← hx, m016ToMat_tr]
  simp only [m016ToMat, M016Alg.inv, z12ToC_sub, z12ToC_neg, sub_smul, neg_smul]
  abel

private lemma m016ToMat_eAInv :
    m016ToMat M016Alg.eAInv = ((m016GenA⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) :=
  m016ToMat_inv_of_sl2 m016ToMat_eA

private lemma m016ToMat_eBInv :
    m016ToMat M016Alg.eBInv = ((m016GenB⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) :=
  m016ToMat_inv_of_sl2 m016ToMat_eB

private noncomputable def evalLetterSL : M016Alg.Letter → Matrix.SpecialLinearGroup (Fin 2) ℂ
  | .a => m016GenA
  | .aInv => m016GenA⁻¹
  | .b => m016GenB
  | .bInv => m016GenB⁻¹

private lemma m016ToMat_evalLetter (l : M016Alg.Letter) :
    m016ToMat (M016Alg.evalLetter l) = (evalLetterSL l : Matrix (Fin 2) (Fin 2) ℂ) := by
  cases l
  · exact m016ToMat_eA
  · exact m016ToMat_eAInv
  · exact m016ToMat_eB
  · exact m016ToMat_eBInv

private lemma m016ToMat_evalWord_aux (acc : M016Alg) (w : List M016Alg.Letter) :
    m016ToMat (w.foldl (fun a l ↦ M016Alg.mul a (M016Alg.evalLetter l)) acc) =
      m016ToMat acc * ((w.map evalLetterSL).prod : Matrix (Fin 2) (Fin 2) ℂ) := by
  induction w generalizing acc with
  | nil => simp
  | cons l t ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, m016ToMat_mul,
      m016ToMat_evalLetter, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]

private lemma m016ToMat_evalWord (w : List M016Alg.Letter) :
    m016ToMat (M016Alg.evalWord w) =
      ((w.map evalLetterSL).prod : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [M016Alg.evalWord, m016ToMat_evalWord_aux, m016ToMat_eOne, Matrix.one_mul]

private lemma m016ToMat_pow (x : M016Alg) (n : ℕ) :
    m016ToMat (M016Alg.pow x n) = (m016ToMat x) ^ n := by
  induction n with
  | zero => exact m016ToMat_eOne
  | succ n ih => rw [M016Alg.pow, m016ToMat_mul, ih, pow_succ]

/-- Both SnapPy defining relators of `π₁(m016(-2, 3))` hold in `M016MatGroup`. -/
theorem m016MatGroup_relators :
    let a := m016GenA
    let b := m016GenB
    a * b * b * a⁻¹ * a⁻¹ * b * a⁻¹ * a⁻¹ * b * b = 1 ∧
    a * b * b * a * b * a * a * a * b * a * b * b * a * b = 1 := by
  have hcert := M016Alg.m016_algebraic_cert
  refine ⟨?_, ?_⟩
  · apply Subtype.ext
    have h := congrArg m016ToMat hcert.1
    rw [m016ToMat_evalWord, m016ToMat_eOne] at h
    simpa [M016Alg.rel1Word, evalLetterSL, mul_assoc] using h
  · apply Subtype.ext
    have h := congrArg m016ToMat hcert.2.1
    rw [m016ToMat_evalWord, m016ToMat_eOne] at h
    simpa [M016Alg.rel2Word, evalLetterSL, mul_assoc] using h

/-- `M016MatGroup` fails `UniqueProds`. -/
theorem m016MatGroup_not_uniqueProds : ¬ UniqueProds M016MatGroup := by
  have hcert := M016Alg.m016_algebraic_cert
  have ha : m016GenA ∈ M016MatGroup := Subgroup.subset_closure (by simp)
  have hb : m016GenB ∈ M016MatGroup := Subgroup.subset_closure (by simp)
  let aG : M016MatGroup := ⟨m016GenA, ha⟩
  let bG : M016MatGroup := ⟨m016GenB, hb⟩
  let u : M016MatGroup := aG * bG⁻¹ * aG
  let s : M016MatGroup := aG * bG⁻¹ * aG * aG
  have hu_mat : ((u : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      m016ToMat (M016Alg.evalWord M016Alg.uWord) := by
    rw [m016ToMat_evalWord]
    simp [u, aG, bG, M016Alg.uWord, evalLetterSL, mul_assoc]
  have hs_mat : ((s : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      m016ToMat (M016Alg.evalWord M016Alg.sWord) := by
    rw [m016ToMat_evalWord]
    simp [s, aG, bG, M016Alg.sWord, evalLetterSL, mul_assoc]
  have htru : Matrix.trace ((u : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      zeta12 - Complex.I := by
    rw [hu_mat, m016ToMat_tr, hcert.2.2.1]
    simp [z12ToC, zeta12_cube]
    ring
  have htrs : Matrix.trace ((s : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      2 * zeta6 := by
    rw [hs_mat, m016ToMat_tr, hcert.2.2.2.1]
    simp [z12ToC, zeta12_sq]
  have hu_ne : u ≠ 1 := by
    intro h1
    have htr1 : Matrix.trace ((u : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) = 2 := by
      rw [h1]; simp
    rw [htru] at htr1
    have him := congrArg Complex.im htr1
    simp [zeta12] at him
    norm_num at him
  have hs_ne : s ≠ 1 := by
    intro h1
    have htr1 : Matrix.trace ((s : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) = 2 := by
      rw [h1]; simp
    rw [htrs] at htr1
    have hre := congrArg Complex.re htr1
    simp [zeta6] at hre
  have htr_ne :
      (Matrix.trace ((s : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) ^ 2 ≠
        4 := by
    rw [htrs]
    intro h4
    have hre := congrArg Complex.re h4
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    simp only [sq, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zeta6] at hre
    linarith
  have hortho :
      2 * Matrix.trace (((u * s : M016MatGroup) : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.trace ((u : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
      Matrix.trace ((s : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hmul_mat :
        (((u * s : M016MatGroup) : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) =
        m016ToMat (M016Alg.mul (M016Alg.evalWord M016Alg.uWord)
          (M016Alg.evalWord M016Alg.sWord)) := by
      rw [m016ToMat_mul, ← hu_mat, ← hs_mat]
      rfl
    rw [hmul_mat, hu_mat, hs_mat, m016ToMat_tr, m016ToMat_tr, m016ToMat_tr]
    have h := congrArg z12ToC hcert.2.2.2.2.1
    rw [z12ToC_mul, z12ToC_mul, z12ToC_two] at h
    exact h
  have hpos : (M016Alg.orthoPs.map fun p ↦ u ^ p * s).prod = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    have hfold : ∀ (acc : M016Alg) (ps : List ℕ),
        m016ToMat (ps.foldl (fun a p ↦ M016Alg.mul a
            (M016Alg.mul (M016Alg.pow (M016Alg.evalWord M016Alg.uWord) p)
              (M016Alg.evalWord M016Alg.sWord))) acc) =
        m016ToMat acc * (((ps.map fun p ↦ u ^ p * s).prod : M016MatGroup) :
          Matrix.SpecialLinearGroup (Fin 2) ℂ).1 := by
      intro acc ps
      induction ps generalizing acc with
      | nil => simp
      | cons p t ih =>
        have hupow : (((u ^ p : M016MatGroup) : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
            Matrix (Fin 2) (Fin 2) ℂ) =
            ((u : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) ^ p := by
          induction p with
          | zero => rfl
          | succ k _ => simp [pow_succ]
        simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, m016ToMat_mul,
          m016ToMat_pow, ← hu_mat, ← hs_mat, Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
          hupow, Matrix.mul_assoc]
    have h := congrArg m016ToMat hcert.2.2.2.2.2
    rw [hfold, m016ToMat_eOne, Matrix.one_mul] at h
    exact h
  exact not_uniqueProds_of_orthogonalAxes (by norm_num) M016MatGroup hu_ne hs_ne htr_ne hortho
    M016Alg.orthoPs (by decide) (by decide) hpos

end M016

end HyperbolicUP.Proof
end
