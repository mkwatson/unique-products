module

public import Order.Hyperbolic3.Criteria.Statement
import Order.Hyperbolic3.Criteria.TraceExtremal
import Order.Hyperbolic3.Criteria.M036Data

/-!
# Closed Hyperbolic 3-Manifold `m036(-3, 2)` and Index-5 Cover `N₅`

This module proves all six Section 3B headline theorems of `Order.Hyperbolic3.Criteria.Statement`:
- `m036MatGroup_relators`
- `m036MatCover5_trace_ge_two` (genuine algebraic proof valid for every element of the infinite
  group `M036MatCover5`, via the mod-3 homomorphism and mod-2 16-element unipotent invariant on the
  rank-4 `ℤ[ζ₆]`-order spanned by `{I, a, b, ab}`)
- `m036MatCover5_diffuse` and `m036MatCover5_uniqueProds`
- `m036MatCover5_not_isLeftOrderable` (via the verified 11-leaf sign-obstruction tree)
- `m036MatCover5_fails_bowditch_and_kr`
-/

@[expose] public section

namespace HyperbolicUP.Proof

open Matrix HyperbolicUP.M036Data

section M036

private lemma zeta6_sq : zeta6 ^ 2 = zeta6 - 1 := by
  rw [sq]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, zeta6]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    linarith
  · simp only [Complex.mul_im, Complex.sub_im, Complex.one_im, zeta6]
    ring

private lemma m036U1_add_inv : m036U1 + m036U1⁻¹ = 1 - zeta6 := by
  have hq := m036U1_quad
  have hne := m036U1_ne_zero
  unfold m036Z at hq
  field_simp [hne]
  linear_combination hq

/-- Evaluation of an Eisenstein integer `Eis` into `ℂ`. -/
private noncomputable def eisToC (z : Eis) : ℂ :=
  (z.a : ℂ) + (z.b : ℂ) * zeta6

private lemma eisToC_zero : eisToC Eis.zero = 0 := by simp [eisToC, Eis.zero]
private lemma eisToC_one : eisToC Eis.one = 1 := by simp [eisToC, Eis.one]
private lemma eisToC_negOne : eisToC Eis.negOne = -1 := by simp [eisToC, Eis.negOne]
private lemma eisToC_two : eisToC Eis.two = 2 := by simp [eisToC, Eis.two]
private lemma eisToC_zeta : eisToC Eis.zeta = zeta6 := by simp [eisToC, Eis.zeta]
private lemma eisToC_negZeta : eisToC Eis.negZeta = -zeta6 := by simp [eisToC, Eis.negZeta]
private lemma eisToC_oneSubZeta : eisToC Eis.oneSubZeta = 1 - zeta6 := by
  simp [eisToC, Eis.oneSubZeta]; ring
private lemma eisToC_twoSubTwoZeta : eisToC Eis.twoSubTwoZeta = 2 - 2 * zeta6 := by
  simp [eisToC, Eis.twoSubTwoZeta]; ring

private lemma eisToC_add (x y : Eis) : eisToC (Eis.add x y) = eisToC x + eisToC y := by
  simp only [eisToC, Eis.add, Int.cast_add]; ring

private lemma eisToC_sub (x y : Eis) : eisToC (Eis.sub x y) = eisToC x - eisToC y := by
  simp only [eisToC, Eis.sub, Int.cast_sub]; ring

private lemma eisToC_neg (x : Eis) : eisToC (Eis.neg x) = -eisToC x := by
  simp only [eisToC, Eis.neg, Int.cast_neg]; ring

private lemma eisToC_mul (x y : Eis) : eisToC (Eis.mul x y) = eisToC x * eisToC y := by
  have h2 := zeta6_sq
  simp only [eisToC, Eis.mul, Int.cast_add, Int.cast_sub, Int.cast_mul]
  linear_combination -((x.b : ℂ) * (y.b : ℂ) * h2)

private lemma eisToC_injective : Function.Injective eisToC := by
  intro x y h
  have him := congrArg Complex.im h
  simp only [eisToC, Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    zeta6] at him
  have hsqrt3 : Real.sqrt 3 / 2 ≠ 0 := by positivity
  have hbR : (x.b : ℝ) = (y.b : ℝ) := by
    have : ((x.b : ℝ) - (y.b : ℝ)) * (Real.sqrt 3 / 2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · linarith
    · exact (hsqrt3 h0).elim
  have hb : x.b = y.b := Int.cast_injective hbR
  have hre := congrArg Complex.re h
  simp only [eisToC, Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    zeta6, hb] at hre
  have haR : (x.a : ℝ) = (y.a : ℝ) := by linarith
  have ha : x.a = y.a := Int.cast_injective haR
  cases x; cases y; simp_all

private lemma eisToC_norm_sq (z : Eis) :
    ‖eisToC z‖ ^ 2 = ((z.a ^ 2 + z.a * z.b + z.b ^ 2 : Int) : ℝ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  simp only [eisToC, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, zeta6, Int.cast_add, Int.cast_mul, Int.cast_pow]
  nlinarith

private noncomputable abbrev nA : Matrix (Fin 2) (Fin 2) ℂ :=
  (m036GenA : Matrix (Fin 2) (Fin 2) ℂ)
private noncomputable abbrev nB : Matrix (Fin 2) (Fin 2) ℂ :=
  (m036GenB : Matrix (Fin 2) (Fin 2) ℂ)

/-- Evaluation of `M036Alg` into `M₂(ℂ)`. -/
private noncomputable def m036ToMat (x : M036Alg) : Matrix (Fin 2) (Fin 2) ℂ :=
  eisToC x.x0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) + eisToC x.x1 • nA +
  eisToC x.x2 • nB + eisToC x.x3 • (nA * nB)

private lemma m036ToMat_add (x y : M036Alg) :
    m036ToMat (M036Alg.add x y) = m036ToMat x + m036ToMat y := by
  simp only [m036ToMat, M036Alg.add, eisToC_add, add_smul]
  abel

private lemma m036ToMat_smul (c : Eis) (x : M036Alg) :
    m036ToMat (M036Alg.smul c x) = eisToC c • m036ToMat x := by
  simp only [m036ToMat, M036Alg.smul, eisToC_mul, smul_add, mul_smul]

private lemma nA_sq : nA * nA = -(1 : Matrix (Fin 2) (Fin 2) ℂ) + zeta6 • nA := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nA, m036GenA, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma nB_sq : nB * nB = -(1 : Matrix (Fin 2) (Fin 2) ℂ) + zeta6 • nB := by
  have hu := m036U1_ne_zero
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nB, m036GenB, Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hu,
      inv_mul_cancel₀ hu]
  ring

private lemma nB_mul_nA :
    nB * nA = (2 - 2 * zeta6) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      zeta6 • nA + zeta6 • nB - nA * nB := by
  have hu := m036U1_add_inv
  have h2 := zeta6_sq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nA, nB, m036GenA, m036GenB, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination hu - h2
  · ring
  · ring
  · linear_combination hu - h2

private lemma nA_mul_nAB : nA * (nA * nB) = -nB + zeta6 • (nA * nB) := by
  rw [← Matrix.mul_assoc, nA_sq, add_mul, neg_mul, one_mul, smul_mul_assoc]

private lemma nAB_mul_nB : (nA * nB) * nB = -nA + zeta6 • (nA * nB) := by
  rw [Matrix.mul_assoc, nB_sq, mul_add, mul_neg, mul_one, mul_smul_comm]

private lemma nAB_mul_nA :
    (nA * nB) * nA = (-zeta6) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (1 - zeta6) • nA + nB := by
  have h2 := zeta6_sq
  rw [Matrix.mul_assoc, nB_mul_nA]
  simp only [mul_sub, mul_add, mul_smul_comm, mul_one, nA_sq, nA_mul_nAB, smul_add, smul_neg,
    smul_smul]
  have hc : (2 - 2 * zeta6) + zeta6 * zeta6 = 1 - zeta6 := by linear_combination h2
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination (nA i j) * hc

private lemma nB_mul_nAB :
    nB * (nA * nB) = (-zeta6) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + nA + (1 - zeta6) • nB := by
  have h2 := zeta6_sq
  rw [← Matrix.mul_assoc, nB_mul_nA]
  simp only [sub_mul, add_mul, smul_mul_assoc, one_mul, nB_sq, nAB_mul_nB, smul_add, smul_neg,
    smul_smul]
  have hc : (2 - 2 * zeta6) + zeta6 * zeta6 = 1 - zeta6 := by linear_combination h2
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination (nB i j) * hc

private lemma nAB_sq :
    (nA * nB) * (nA * nB) = -(1 : Matrix (Fin 2) (Fin 2) ℂ) + (1 - zeta6) • (nA * nB) := by
  have hu := m036U1_add_inv
  have hne := m036U1_ne_zero
  have hinv_sq : 1 + m036U1⁻¹ * m036U1⁻¹ = (1 - zeta6) * m036U1⁻¹ := by
    have h := congrArg (· * m036U1⁻¹) hu
    rwa [add_mul, mul_inv_cancel₀ hne] at h
  have hq : m036U1 ^ 2 - (1 - zeta6) * m036U1 + 1 = 0 := m036U1_quad
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nA, nB, m036GenA, m036GenB, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination hinv_sq
  · linear_combination (zeta6 * m036U1 - zeta6) * hu
  · linear_combination hq

private noncomputable def nBasisMat (i : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  match i.1 with
  | 0 => 1
  | 1 => nA
  | 2 => nB
  | _ => nA * nB

private lemma m036ToMat_mulBasis (i j : Fin 4) :
    m036ToMat (M036Alg.mulBasis i j) = nBasisMat i * nBasisMat j := by
  fin_cases i <;> fin_cases j <;>
    simp only [M036Alg.mulBasis, M036Alg.eOne, M036Alg.eA, M036Alg.eB, M036Alg.eAB,
      m036ToMat, nBasisMat, eisToC_zero, eisToC_one, eisToC_negOne, eisToC_zeta, eisToC_negZeta,
      eisToC_oneSubZeta, eisToC_twoSubTwoZeta,
      zero_smul, one_smul, neg_one_smul, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one]
  · exact nA_sq.symm
  · exact nA_mul_nAB.symm
  · rw [nB_mul_nA]; abel
  · exact nB_sq.symm
  · exact nB_mul_nAB.symm
  · exact nAB_mul_nA.symm
  · exact nAB_mul_nB.symm
  · exact nAB_sq.symm

private lemma m036ToMat_mul (x y : M036Alg) :
    m036ToMat (M036Alg.mul x y) = m036ToMat x * m036ToMat y := by
  have hc0 : M036Alg.coeff x 0 = x.x0 := rfl
  have hc1 : M036Alg.coeff x 1 = x.x1 := rfl
  have hc2 : M036Alg.coeff x 2 = x.x2 := rfl
  have hc3 : M036Alg.coeff x 3 = x.x3 := rfl
  have hb0 : nBasisMat 0 = 1 := rfl
  have hb1 : nBasisMat 1 = nA := rfl
  have hb2 : nBasisMat 2 = nB := rfl
  have hb3 : nBasisMat 3 = nA * nB := rfl
  simp only [M036Alg.mul, m036ToMat_add, m036ToMat_smul, eisToC_mul, m036ToMat_mulBasis,
    hc0, hc1, hc2, hc3, hb0, hb1, hb2, hb3]
  simp only [m036ToMat, eisToC_zero, zero_smul, add_zero, zero_add,
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma m036ToMat_tr (x : M036Alg) :
    Matrix.trace (m036ToMat x) = eisToC (M036Alg.tr x) := by
  have htr1 : Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ) = 2 := by simp
  have htrA : Matrix.trace nA = zeta6 := by
    simp [nA, m036GenA, Matrix.trace_fin_two]
  have htrB : Matrix.trace nB = zeta6 := by
    simp [nB, m036GenB, Matrix.trace_fin_two]
  have htrAB : Matrix.trace (nA * nB) = 1 - zeta6 := by
    rw [← m036U1_add_inv]
    simp [nA, nB, m036GenA, m036GenB, Matrix.trace_fin_two]
    ring
  simp only [m036ToMat, M036Alg.tr, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    htr1, htrA, htrB, htrAB, eisToC_add, eisToC_mul, eisToC_two, eisToC_zeta, eisToC_oneSubZeta]
  ring

private lemma m036ToMat_eOne : m036ToMat M036Alg.eOne = 1 := by
  simp [m036ToMat, M036Alg.eOne, eisToC_one, eisToC_zero]

private lemma m036ToMat_eA : m036ToMat M036Alg.eA = nA := by
  simp [m036ToMat, M036Alg.eA, eisToC_one, eisToC_zero]

private lemma m036ToMat_eB : m036ToMat M036Alg.eB = nB := by
  simp [m036ToMat, M036Alg.eB, eisToC_one, eisToC_zero]

private lemma m036ToMat_inv_of_sl2 {x : M036Alg} {M : Matrix.SpecialLinearGroup (Fin 2) ℂ}
    (hx : m036ToMat x = (M : Matrix (Fin 2) (Fin 2) ℂ)) :
    m036ToMat (M036Alg.inv x) =
      ((M⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hinv : ((M⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.trace (M : Matrix (Fin 2) (Fin 2) ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (M : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_inv]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.adjugate_fin_two, Matrix.trace_fin_two]
  rw [hinv, ← hx, m036ToMat_tr]
  simp only [m036ToMat, M036Alg.inv, eisToC_sub, eisToC_neg, sub_smul, neg_smul]
  abel

private lemma m036ToMat_eAInv :
    m036ToMat M036Alg.eAInv = ((m036GenA⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) :=
  m036ToMat_inv_of_sl2 m036ToMat_eA

private lemma m036ToMat_eBInv :
    m036ToMat M036Alg.eBInv = ((m036GenB⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) :=
  m036ToMat_inv_of_sl2 m036ToMat_eB

private lemma m036ToMat_pow (x : M036Alg) (n : ℕ) :
    m036ToMat (M036Alg.pow x n) = (m036ToMat x) ^ n := by
  induction n with
  | zero => exact m036ToMat_eOne
  | succ n ih => rw [M036Alg.pow, m036ToMat_mul, ih, pow_succ]

private noncomputable def m036LetterSL : M036Alg.Letter → Matrix.SpecialLinearGroup (Fin 2) ℂ
  | .a => m036GenA
  | .aInv => m036GenA⁻¹
  | .b => m036GenB
  | .bInv => m036GenB⁻¹

private lemma m036ToMat_evalLetter (l : M036Alg.Letter) :
    m036ToMat (M036Alg.evalLetter l) = (m036LetterSL l : Matrix (Fin 2) (Fin 2) ℂ) := by
  cases l
  · exact m036ToMat_eA
  · exact m036ToMat_eAInv
  · exact m036ToMat_eB
  · exact m036ToMat_eBInv

private lemma m036ToMat_evalWord_aux (acc : M036Alg) (w : List M036Alg.Letter) :
    m036ToMat (w.foldl (fun a l ↦ M036Alg.mul a (M036Alg.evalLetter l)) acc) =
      m036ToMat acc * ((w.map m036LetterSL).prod : Matrix (Fin 2) (Fin 2) ℂ) := by
  induction w generalizing acc with
  | nil => simp
  | cons l t ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, m036ToMat_mul,
      m036ToMat_evalLetter, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]

private lemma m036ToMat_evalWord (w : List M036Alg.Letter) :
    m036ToMat (M036Alg.evalWord w) =
      ((w.map m036LetterSL).prod : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [M036Alg.evalWord, m036ToMat_evalWord_aux, m036ToMat_eOne, Matrix.one_mul]

/-- Both SnapPy defining relators of `π₁(m036(-3, 2))` hold in `M036MatGroup`. -/
theorem m036MatGroup_relators :
    let a := m036GenA
    let b := m036GenB
    a * a * b * a * a * b⁻¹ * b⁻¹ * a⁻¹ * b⁻¹ * b⁻¹ = 1 ∧
    a * b * b * a * b * b * b * a * b * b * a * b * a * a * b = 1 := by
  have hcert := M036Alg.m036_algebraic_cert
  refine ⟨?_, ?_⟩
  · apply Subtype.ext
    have h := congrArg m036ToMat hcert.1
    rw [m036ToMat_evalWord, m036ToMat_eOne] at h
    simpa [M036Alg.rel1Word, m036LetterSL, mul_assoc] using h
  · apply Subtype.ext
    have h := congrArg m036ToMat hcert.2.1
    rw [m036ToMat_evalWord, m036ToMat_eOne] at h
    simpa [M036Alg.rel2Word, m036LetterSL, mul_assoc] using h

/-! ### Closure of `P3` and `P2` on `M036Alg` (infinite-group proof of `‖tr g‖ ≥ 2`) -/

private lemma mod3Val_add (x y : M036Alg) :
    M036Alg.mod3Val (M036Alg.add x y) = M036Alg.mod3Val x + M036Alg.mod3Val y := by
  simp only [M036Alg.mod3Val, M036Alg.add, Eis.add]
  ring

private lemma mod3Val_smul_emod (c : Eis) (x : M036Alg) :
    M036Alg.mod3Val (M036Alg.smul c x) % 3 = ((c.a - c.b) * M036Alg.mod3Val x) % 3 := by
  have h : M036Alg.mod3Val (M036Alg.smul c x) - (c.a - c.b) * M036Alg.mod3Val x =
      3 * (-(c.b * (x.x0.b + x.x1.b + x.x2.b + x.x3.b))) := by
    simp only [M036Alg.mod3Val, M036Alg.smul, Eis.mul]
    ring
  omega

private lemma mod3Val_mulBasis (i j : Fin 4) :
    M036Alg.mod3Val (M036Alg.mulBasis i j) % 3 = 1 := by
  fin_cases i <;> fin_cases j <;> decide

private lemma eis_mul_sub_emod3 (c d : Eis) :
    ((Eis.mul c d).a - (Eis.mul c d).b) % 3 = ((c.a - c.b) * (d.a - d.b)) % 3 := by
  have h : (Eis.mul c d).a - (Eis.mul c d).b - (c.a - c.b) * (d.a - d.b) =
      3 * (-(c.b * d.b)) := by
    simp only [Eis.mul]; ring
  omega

private lemma mod3Val_mul_emod (x y : M036Alg) :
    M036Alg.mod3Val (M036Alg.mul x y) % 3 = (M036Alg.mod3Val x * M036Alg.mod3Val y) % 3 := by
  have hrow : ∀ i : Fin 4,
      M036Alg.mod3Val (M036Alg.add
        (M036Alg.add (M036Alg.smul (Eis.mul (M036Alg.coeff x i) y.x0) (M036Alg.mulBasis i 0))
                     (M036Alg.smul (Eis.mul (M036Alg.coeff x i) y.x1) (M036Alg.mulBasis i 1)))
        (M036Alg.add (M036Alg.smul (Eis.mul (M036Alg.coeff x i) y.x2) (M036Alg.mulBasis i 2))
                     (M036Alg.smul (Eis.mul (M036Alg.coeff x i) y.x3)
                       (M036Alg.mulBasis i 3)))) % 3 =
      (((M036Alg.coeff x i).a - (M036Alg.coeff x i).b) * M036Alg.mod3Val y) % 3 := by
    intro i
    simp only [mod3Val_add]
    have h0 := mod3Val_smul_emod (Eis.mul (M036Alg.coeff x i) y.x0) (M036Alg.mulBasis i 0)
    have h1 := mod3Val_smul_emod (Eis.mul (M036Alg.coeff x i) y.x1) (M036Alg.mulBasis i 1)
    have h2 := mod3Val_smul_emod (Eis.mul (M036Alg.coeff x i) y.x2) (M036Alg.mulBasis i 2)
    have h3 := mod3Val_smul_emod (Eis.mul (M036Alg.coeff x i) y.x3) (M036Alg.mulBasis i 3)
    have hb0 := mod3Val_mulBasis i 0
    have hb1 := mod3Val_mulBasis i 1
    have hb2 := mod3Val_mulBasis i 2
    have hb3 := mod3Val_mulBasis i 3
    have hm0 := eis_mul_sub_emod3 (M036Alg.coeff x i) y.x0
    have hm1 := eis_mul_sub_emod3 (M036Alg.coeff x i) y.x1
    have hm2 := eis_mul_sub_emod3 (M036Alg.coeff x i) y.x2
    have hm3 := eis_mul_sub_emod3 (M036Alg.coeff x i) y.x3
    have hstep : ∀ (a b : Int), b % 3 = 1 → (a * b) % 3 = a % 3 := fun a b hb ↦ by
      rw [Int.mul_emod, hb, mul_one, Int.emod_emod]
    rw [hstep _ _ hb0] at h0
    rw [hstep _ _ hb1] at h1
    rw [hstep _ _ hb2] at h2
    rw [hstep _ _ hb3] at h3
    rw [hm0] at h0; rw [hm1] at h1; rw [hm2] at h2; rw [hm3] at h3
    have hsum :
        ((M036Alg.coeff x i).a - (M036Alg.coeff x i).b) * M036Alg.mod3Val y =
        ((M036Alg.coeff x i).a - (M036Alg.coeff x i).b) * (y.x0.a - y.x0.b) +
        ((M036Alg.coeff x i).a - (M036Alg.coeff x i).b) * (y.x1.a - y.x1.b) +
        ((M036Alg.coeff x i).a - (M036Alg.coeff x i).b) * (y.x2.a - y.x2.b) +
        ((M036Alg.coeff x i).a - (M036Alg.coeff x i).b) * (y.x3.a - y.x3.b) := by
      simp only [M036Alg.mod3Val]; ring
    rw [hsum]
    omega
  have hadd4 : ∀ a b c d a' b' c' d' : Int,
      a % 3 = a' % 3 → b % 3 = b' % 3 → c % 3 = c' % 3 → d % 3 = d' % 3 →
      (0 + a + b + (c + d)) % 3 = (a' + b' + c' + d') % 3 := by
    intro a b c d a' b' c' d' ha hb hc hd; omega
  have hr0 := hrow 0
  have hr1 := hrow 1
  have hr2 := hrow 2
  have hr3 := hrow 3
  have hz : M036Alg.mod3Val ⟨Eis.zero, Eis.zero, Eis.zero, Eis.zero⟩ = 0 := rfl
  have hc0 : M036Alg.coeff x 0 = x.x0 := rfl
  have hc1 : M036Alg.coeff x 1 = x.x1 := rfl
  have hc2 : M036Alg.coeff x 2 = x.x2 := rfl
  have hc3 : M036Alg.coeff x 3 = x.x3 := rfl
  have hsum :
      M036Alg.mod3Val x * M036Alg.mod3Val y =
      ((M036Alg.coeff x 0).a - (M036Alg.coeff x 0).b) * M036Alg.mod3Val y +
      ((M036Alg.coeff x 1).a - (M036Alg.coeff x 1).b) * M036Alg.mod3Val y +
      ((M036Alg.coeff x 2).a - (M036Alg.coeff x 2).b) * M036Alg.mod3Val y +
      ((M036Alg.coeff x 3).a - (M036Alg.coeff x 3).b) * M036Alg.mod3Val y := by
    simp only [M036Alg.mod3Val, hc0, hc1, hc2, hc3]; ring
  simp only [M036Alg.mul, mod3Val_add, hz]
  simp only [mod3Val_add] at hr0 hr1 hr2 hr3
  rw [hsum]
  exact hadd4 _ _ _ _ _ _ _ _ hr0 hr1 hr2 hr3

private lemma P3_mul {x y : M036Alg} (hx : M036Alg.P3 x = true) (hy : M036Alg.P3 y = true) :
    M036Alg.P3 (M036Alg.mul x y) = true := by
  simp only [M036Alg.P3, beq_iff_eq] at hx hy ⊢
  rw [mod3Val_mul_emod, Int.mul_emod, hx, hy]
  norm_num

private lemma tr_mod3_of_P3 {x : M036Alg} (hx : M036Alg.P3 x = true) :
    ((M036Alg.tr x).a - (M036Alg.tr x).b) % 3 = 2 := by
  simp only [M036Alg.P3, beq_iff_eq] at hx
  have h : (M036Alg.tr x).a - (M036Alg.tr x).b =
      2 * M036Alg.mod3Val x - 3 * (x.x1.a + x.x2.a - x.x3.b) := by
    simp only [M036Alg.tr, M036Alg.mod3Val, Eis.add, Eis.mul, Eis.two, Eis.zeta, Eis.oneSubZeta]
    ring
  omega

private lemma P3_inv {x : M036Alg} (hx : M036Alg.P3 x = true) :
    M036Alg.P3 (M036Alg.inv x) = true := by
  have htr := tr_mod3_of_P3 hx
  simp only [M036Alg.P3, beq_iff_eq] at hx ⊢
  have h : M036Alg.mod3Val (M036Alg.inv x) =
      ((M036Alg.tr x).a - (M036Alg.tr x).b) - M036Alg.mod3Val x := by
    simp only [M036Alg.mod3Val, M036Alg.inv, Eis.sub, Eis.neg]
    ring
  omega

private def Cong2Eis (x y : Eis) : Prop := x.a % 2 = y.a % 2 ∧ x.b % 2 = y.b % 2

private def Cong2 (x y : M036Alg) : Prop :=
  Cong2Eis x.x0 y.x0 ∧ Cong2Eis x.x1 y.x1 ∧ Cong2Eis x.x2 y.x2 ∧ Cong2Eis x.x3 y.x3

private lemma cong2Eis_add {x₁ y₁ x₂ y₂ : Eis} (h₁ : Cong2Eis x₁ y₁) (h₂ : Cong2Eis x₂ y₂) :
    Cong2Eis (Eis.add x₁ x₂) (Eis.add y₁ y₂) := by
  rcases h₁ with ⟨ha1, hb1⟩; rcases h₂ with ⟨ha2, hb2⟩
  exact ⟨by simp only [Eis.add]; omega, by simp only [Eis.add]; omega⟩

private lemma cong2Eis_mul {x₁ y₁ x₂ y₂ : Eis} (h₁ : Cong2Eis x₁ y₁) (h₂ : Cong2Eis x₂ y₂) :
    Cong2Eis (Eis.mul x₁ x₂) (Eis.mul y₁ y₂) := by
  rcases h₁ with ⟨ha1, hb1⟩; rcases h₂ with ⟨ha2, hb2⟩
  refine ⟨?_, ?_⟩
  · simp only [Eis.mul]
    rw [Int.sub_emod, Int.mul_emod x₁.a, Int.mul_emod x₁.b, ha1, ha2, hb1, hb2,
      ← Int.mul_emod y₁.a, ← Int.mul_emod y₁.b, ← Int.sub_emod]
  · simp only [Eis.mul]
    rw [Int.add_emod, Int.add_emod (x₁.a * x₂.b), Int.mul_emod x₁.a, Int.mul_emod x₁.b,
      Int.mul_emod x₁.b, ha1, ha2, hb1, hb2, ← Int.mul_emod y₁.a, ← Int.mul_emod y₁.b,
      ← Int.mul_emod y₁.b, ← Int.add_emod (y₁.a * y₂.b), ← Int.add_emod]

private lemma cong2_add {x₁ y₁ x₂ y₂ : M036Alg} (h₁ : Cong2 x₁ y₁) (h₂ : Cong2 x₂ y₂) :
    Cong2 (M036Alg.add x₁ x₂) (M036Alg.add y₁ y₂) :=
  ⟨cong2Eis_add h₁.1 h₂.1, cong2Eis_add h₁.2.1 h₂.2.1,
   cong2Eis_add h₁.2.2.1 h₂.2.2.1, cong2Eis_add h₁.2.2.2 h₂.2.2.2⟩

private lemma cong2_smul {c₁ c₂ : Eis} {x : M036Alg} (hc : Cong2Eis c₁ c₂) :
    Cong2 (M036Alg.smul c₁ x) (M036Alg.smul c₂ x) :=
  ⟨cong2Eis_mul hc ⟨rfl, rfl⟩, cong2Eis_mul hc ⟨rfl, rfl⟩,
   cong2Eis_mul hc ⟨rfl, rfl⟩, cong2Eis_mul hc ⟨rfl, rfl⟩⟩

private lemma cong2_coeff {x y : M036Alg} (h : Cong2 x y) (i : Fin 4) :
    Cong2Eis (M036Alg.coeff x i) (M036Alg.coeff y i) := by
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

private lemma cong2_mul {x₁ y₁ x₂ y₂ : M036Alg} (h₁ : Cong2 x₁ y₁) (h₂ : Cong2 x₂ y₂) :
    Cong2 (M036Alg.mul x₁ x₂) (M036Alg.mul y₁ y₂) := by
  have hrow : ∀ i : Fin 4,
      Cong2 (M036Alg.add
        (M036Alg.add (M036Alg.smul (Eis.mul (M036Alg.coeff x₁ i) x₂.x0) (M036Alg.mulBasis i 0))
                     (M036Alg.smul (Eis.mul (M036Alg.coeff x₁ i) x₂.x1) (M036Alg.mulBasis i 1)))
        (M036Alg.add (M036Alg.smul (Eis.mul (M036Alg.coeff x₁ i) x₂.x2) (M036Alg.mulBasis i 2))
                     (M036Alg.smul (Eis.mul (M036Alg.coeff x₁ i) x₂.x3) (M036Alg.mulBasis i 3))))
        (M036Alg.add
        (M036Alg.add (M036Alg.smul (Eis.mul (M036Alg.coeff y₁ i) y₂.x0) (M036Alg.mulBasis i 0))
                     (M036Alg.smul (Eis.mul (M036Alg.coeff y₁ i) y₂.x1) (M036Alg.mulBasis i 1)))
        (M036Alg.add (M036Alg.smul (Eis.mul (M036Alg.coeff y₁ i) y₂.x2) (M036Alg.mulBasis i 2))
                     (M036Alg.smul (Eis.mul (M036Alg.coeff y₁ i) y₂.x3) (M036Alg.mulBasis i 3)))) :=
    fun i ↦ cong2_add
      (cong2_add (cong2_smul (cong2Eis_mul (cong2_coeff h₁ i) h₂.1))
                 (cong2_smul (cong2Eis_mul (cong2_coeff h₁ i) h₂.2.1)))
      (cong2_add (cong2_smul (cong2Eis_mul (cong2_coeff h₁ i) h₂.2.2.1))
                 (cong2_smul (cong2Eis_mul (cong2_coeff h₁ i) h₂.2.2.2)))
  exact cong2_add (cong2_add (cong2_add ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ (hrow 0))
    (hrow 1)) (cong2_add (hrow 2) (hrow 3))

private lemma P2_of_cong2 {x y : M036Alg} (h : Cong2 x y) (hy : M036Alg.P2 y = true) :
    M036Alg.P2 x = true := by
  rcases h with ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩, ⟨h2a, h2b⟩, ⟨h3a, h3b⟩⟩
  simp only [M036Alg.P2, Bool.and_eq_true, beq_iff_eq] at hy ⊢
  omega

private def red2Eis (e : Eis) : Eis := ⟨e.a % 2, e.b % 2⟩

private def red2 (x : M036Alg) : M036Alg :=
  let c1 := red2Eis x.x1
  let c3 := red2Eis x.x3
  ⟨⟨(1 + c3.a) % 2, c3.b % 2⟩, c1, ⟨(c1.a - c3.b) % 2, (c1.b + c3.a + c3.b) % 2⟩, c3⟩

private lemma red2_mem_s2Elems (x : M036Alg) : red2 x ∈ M036Alg.s2Elems := by
  simp only [red2, red2Eis, M036Alg.s2Elems, List.mem_flatMap, List.mem_map]
  have hmem : ∀ a b : Int, (⟨a % 2, b % 2⟩ : Eis) ∈ [⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩] := by
    intro a b
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]
  exact ⟨⟨x.x1.a % 2, x.x1.b % 2⟩, hmem _ _, ⟨x.x3.a % 2, x.x3.b % 2⟩, hmem _ _, rfl⟩

private lemma cong2_red2_of_P2 {x : M036Alg} (hx : M036Alg.P2 x = true) :
    Cong2 x (red2 x) := by
  simp only [M036Alg.P2, Bool.and_eq_true, beq_iff_eq] at hx
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [red2, red2Eis] <;> omega

private lemma P2_mul {x y : M036Alg} (hx : M036Alg.P2 x = true) (hy : M036Alg.P2 y = true) :
    M036Alg.P2 (M036Alg.mul x y) = true := by
  have hs2 := M036Alg.m036_algebraic_cert.2.2.2.2.2.2.1
  have hxy : M036Alg.P2 (M036Alg.mul (red2 x) (red2 y)) = true := by
    rw [List.all_eq_true] at hs2
    have h1 := hs2 (red2 x) (red2_mem_s2Elems x)
    rw [List.all_eq_true] at h1
    exact h1 (red2 y) (red2_mem_s2Elems y)
  exact P2_of_cong2 (cong2_mul (cong2_red2_of_P2 hx) (cong2_red2_of_P2 hy)) hxy

private lemma tr_even_of_P2 {x : M036Alg} (hx : M036Alg.P2 x = true) :
    (M036Alg.tr x).a % 2 = 0 ∧ (M036Alg.tr x).b % 2 = 0 := by
  simp only [M036Alg.P2, Bool.and_eq_true, beq_iff_eq] at hx
  have ha : (M036Alg.tr x).a = 2 * x.x0.a - x.x1.b - x.x2.b + x.x3.a + x.x3.b := by
    simp only [M036Alg.tr, Eis.add, Eis.mul, Eis.two, Eis.zeta, Eis.oneSubZeta]; ring
  have hb : (M036Alg.tr x).b = 2 * x.x0.b + x.x1.a + x.x1.b + x.x2.a + x.x2.b - x.x3.a := by
    simp only [M036Alg.tr, Eis.add, Eis.mul, Eis.two, Eis.zeta, Eis.oneSubZeta]; ring
  omega

private lemma P2_inv {x : M036Alg} (hx : M036Alg.P2 x = true) :
    M036Alg.P2 (M036Alg.inv x) = true := by
  obtain ⟨ha, hb⟩ := tr_even_of_P2 hx
  simp only [M036Alg.P2, Bool.and_eq_true, beq_iff_eq] at hx ⊢
  simp only [M036Alg.inv, Eis.sub, Eis.neg]
  omega

private lemma m036ToMat_g0 :
    m036ToMat M036Alg.g0 = ((m036GenA ^ 5 : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [M036Alg.g0, m036ToMat_pow, m036ToMat_eA]; simp

private lemma m036ToMat_g1 :
    m036ToMat M036Alg.g1 = ((m036GenA⁻¹ * m036GenB : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [M036Alg.g1, m036ToMat_mul, m036ToMat_eAInv, m036ToMat_eB]; rfl

private lemma m036ToMat_g2 :
    m036ToMat M036Alg.g2 =
      ((m036GenA * m036GenB * m036GenA⁻¹ ^ 2 : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [M036Alg.g2, m036ToMat_mul, m036ToMat_mul, m036ToMat_pow, m036ToMat_eA, m036ToMat_eB,
    m036ToMat_eAInv]
  simp

private lemma m036ToMat_g3 :
    m036ToMat M036Alg.g3 =
      ((m036GenA ^ 2 * m036GenB * m036GenA⁻¹ ^ 3 : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [M036Alg.g3, m036ToMat_mul, m036ToMat_mul, m036ToMat_pow, m036ToMat_pow, m036ToMat_eA,
    m036ToMat_eB, m036ToMat_eAInv]
  simp

private lemma m036ToMat_g4 :
    m036ToMat M036Alg.g4 =
      ((m036GenA ^ 3 * m036GenB * m036GenA⁻¹ ^ 4 : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [M036Alg.g4, m036ToMat_mul, m036ToMat_mul, m036ToMat_pow, m036ToMat_pow, m036ToMat_eA,
    m036ToMat_eB, m036ToMat_eAInv]
  simp

private lemma m036ToMat_g5 :
    m036ToMat M036Alg.g5 =
      ((m036GenA ^ 4 * m036GenB : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [M036Alg.g5, m036ToMat_mul, m036ToMat_pow, m036ToMat_eA, m036ToMat_eB]
  simp

/-- Every element of the infinite subgroup `M036MatCover5` is represented by an element of
`M036Alg` satisfying both the mod-3 invariant `P3` and the mod-2 invariant `P2`. -/
private lemma m036MatCover5_mem_alg {g : Matrix.SpecialLinearGroup (Fin 2) ℂ}
    (hg : g ∈ M036MatCover5) :
    ∃ x : M036Alg, m036ToMat x = (g : Matrix (Fin 2) (Fin 2) ℂ) ∧
      M036Alg.P3 x = true ∧ M036Alg.P2 x = true := by
  have hcert := M036Alg.m036_algebraic_cert
  have hp3 := hcert.2.2.2.2.1
  have hp2 := hcert.2.2.2.2.2.1
  simp only [Bool.and_eq_true] at hp3 hp2
  unfold M036MatCover5 at hg
  dsimp only at hg
  refine Subgroup.closure_induction
    (p := fun (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) _ ↦
      ∃ x : M036Alg, m036ToMat x = (g : Matrix (Fin 2) (Fin 2) ℂ) ∧
        M036Alg.P3 x = true ∧ M036Alg.P2 x = true)
    ?_ ?_ ?_ ?_ hg
  · intro g hg_gen
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg_gen
    rcases hg_gen with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨M036Alg.g0, m036ToMat_g0, hp3.1.1.1.1.1, hp2.1.1.1.1.1⟩
    · exact ⟨M036Alg.g1, m036ToMat_g1, hp3.1.1.1.1.2, hp2.1.1.1.1.2⟩
    · exact ⟨M036Alg.g2, m036ToMat_g2, hp3.1.1.1.2, hp2.1.1.1.2⟩
    · exact ⟨M036Alg.g3, m036ToMat_g3, hp3.1.1.2, hp2.1.1.2⟩
    · exact ⟨M036Alg.g4, m036ToMat_g4, hp3.1.2, hp2.1.2⟩
    · exact ⟨M036Alg.g5, m036ToMat_g5, hp3.2, hp2.2⟩
  · exact ⟨M036Alg.eOne, m036ToMat_eOne, by decide, by decide⟩
  · rintro g₁ g₂ _ _ ⟨x₁, hx₁, hp3₁, hp2₁⟩ ⟨x₂, hx₂, hp3₂, hp2₂⟩
    exact ⟨M036Alg.mul x₁ x₂, by rw [m036ToMat_mul, hx₁, hx₂]; rfl,
      P3_mul hp3₁ hp3₂, P2_mul hp2₁ hp2₂⟩
  · rintro g _ ⟨x, hx, hp3x, hp2x⟩
    exact ⟨M036Alg.inv x, m036ToMat_inv_of_sl2 hx, P3_inv hp3x, P2_inv hp2x⟩

private lemma sl2C_sq_eq_one_iff (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (hg : g ^ 2 = 1) :
    g = 1 ∨ (g : Matrix (Fin 2) (Fin 2) ℂ) = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hinv : g = g⁻¹ := by
    calc g = g * (g * g⁻¹) := by rw [mul_inv_cancel, mul_one]
      _ = (g * g) * g⁻¹ := (mul_assoc _ _ _).symm
      _ = g ^ 2 * g⁻¹ := by rw [sq]
      _ = g⁻¹ := by rw [hg, one_mul]
  have hadd : (g : Matrix (Fin 2) (Fin 2) ℂ) +
      ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    rw [Matrix.add_apply, Matrix.SpecialLinearGroup.coe_inv]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.adjugate_fin_two, Matrix.trace_fin_two, add_comm]
  rw [← hinv] at hadd
  have hsc : (g : Matrix (Fin 2) (Fin 2) ℂ) =
      (Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    have hij := congrFun (congrFun hadd i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
    linear_combination hij / 2
  have hdet := g.2
  rw [hsc, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hdet
  have hpm : Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) / 2 = 1 ∨
      Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) / 2 = -1 := sq_eq_one_iff.mp hdet
  rcases hpm with h1 | h1
  · left
    apply Subtype.ext
    rw [hsc, h1, one_smul]
    rfl
  · right
    rw [hsc, h1, neg_one_smul]

/-- Every nontrivial element of `M036MatCover5` has trace modulus at least `2` (and `M036MatCover5`
has no elements of order `2`). -/
theorem m036MatCover5_trace_ge_two :
    (∀ g : M036MatCover5, g ^ 2 = 1 → g = 1) ∧
    (∀ g : M036MatCover5, g ≠ 1 →
      2 ≤ ‖Matrix.trace ((g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ)‖) := by
  constructor
  · intro g hg2
    obtain ⟨x, hx, hp3, -⟩ := m036MatCover5_mem_alg g.2
    have hg12 : g.1 ^ 2 = 1 := by simpa using congrArg Subtype.val hg2
    rcases sl2C_sq_eq_one_iff g.1 hg12 with h1 | hm1
    · exact Subtype.ext h1
    · exfalso
      have htr : Matrix.trace (m036ToMat x) = -2 := by
        rw [hx, hm1]; simp
      rw [m036ToMat_tr] at htr
      have htr_eq : M036Alg.tr x = ⟨-2, 0⟩ := eisToC_injective (by
        rw [htr]; simp [eisToC])
      have hmod3 := tr_mod3_of_P3 hp3
      rw [htr_eq] at hmod3
      norm_num at hmod3
  · intro g _
    obtain ⟨x, hx, hp3, hp2⟩ := m036MatCover5_mem_alg g.2
    have htr : Matrix.trace ((g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) = eisToC (M036Alg.tr x) := by
      rw [← hx, m036ToMat_tr]
    rw [htr]
    obtain ⟨ha_even, hb_even⟩ := tr_even_of_P2 hp2
    have hmod3 := tr_mod3_of_P3 hp3
    let u : Int := (M036Alg.tr x).a / 2
    let v : Int := (M036Alg.tr x).b / 2
    have ha_eq : (M036Alg.tr x).a = 2 * u := by omega
    have hb_eq : (M036Alg.tr x).b = 2 * v := by omega
    have huv_ne : u ≠ 0 ∨ v ≠ 0 := by omega
    have hquad_pos : 1 ≤ u ^ 2 + u * v + v ^ 2 := by
      have h4 : 4 * (u ^ 2 + u * v + v ^ 2) = (2 * u + v) ^ 2 + 3 * v ^ 2 := by ring
      have hgt : 0 < (2 * u + v) ^ 2 + 3 * v ^ 2 := by
        by_cases hv0 : v = 0
        · rw [hv0]
          have hu : u ≠ 0 := by omega
          rcases lt_or_gt_of_ne hu with h | h <;> nlinarith
        · rcases lt_or_gt_of_ne hv0 with h | h <;> nlinarith [sq_nonneg (2 * u + v)]
      omega
    have hnsq : 4 ≤ ‖eisToC (M036Alg.tr x)‖ ^ 2 := by
      rw [eisToC_norm_sq, ha_eq, hb_eq]
      have hge4 : (4 : Int) ≤ (2 * u) ^ 2 + (2 * u) * (2 * v) + (2 * v) ^ 2 := by
        have : (2 * u) ^ 2 + (2 * u) * (2 * v) + (2 * v) ^ 2 =
            4 * (u ^ 2 + u * v + v ^ 2) := by ring
        omega
      exact_mod_cast hge4
    nlinarith [norm_nonneg (eisToC (M036Alg.tr x))]

/-- `M036MatCover5` is diffuse. -/
theorem m036MatCover5_diffuse : Collision.Diffuse M036MatCover5 :=
  sl2C_diffuse_of_trace_ge_two M036MatCover5 m036MatCover5_trace_ge_two.1
    m036MatCover5_trace_ge_two.2

/-- `M036MatCover5` has the unique product property `UniqueProds`. -/
theorem m036MatCover5_uniqueProds : UniqueProds M036MatCover5 :=
  sl2C_uniqueProds_of_trace_ge_two M036MatCover5 m036MatCover5_trace_ge_two.1
    m036MatCover5_trace_ge_two.2

/-! ### Non-left-orderability of `M036MatCover5` via the 11-leaf sign-obstruction tree -/

private lemma x1_mem_cover5 : m036GenB * m036GenA⁻¹ ∈ M036MatCover5 := by
  have hcert := M036Alg.m036_algebraic_cert.2.2.1
  have hg0 : m036GenA ^ 5 ∈ M036MatCover5 := Subgroup.subset_closure (by simp)
  have hg2 : m036GenA * m036GenB * m036GenA⁻¹ ^ 2 ∈ M036MatCover5 :=
    Subgroup.subset_closure (by simp)
  have hg3 : m036GenA ^ 2 * m036GenB * m036GenA⁻¹ ^ 3 ∈ M036MatCover5 :=
    Subgroup.subset_closure (by simp)
  have hg4 : m036GenA ^ 3 * m036GenB * m036GenA⁻¹ ^ 4 ∈ M036MatCover5 :=
    Subgroup.subset_closure (by simp)
  have hg5 : m036GenA ^ 4 * m036GenB ∈ M036MatCover5 :=
    Subgroup.subset_closure (by simp)
  have hprod :
      (m036GenA ^ 2 * m036GenB * m036GenA⁻¹ ^ 3) * (m036GenA ^ 5) *
        (m036GenA ^ 4 * m036GenB)⁻¹ * (m036GenA ^ 3 * m036GenB * m036GenA⁻¹ ^ 4)⁻¹ *
        (m036GenA * m036GenB * m036GenA⁻¹ ^ 2)⁻¹ = m036GenB * m036GenA⁻¹ := by
    apply Subtype.ext
    have h := congrArg m036ToMat hcert
    rw [M036Alg.gx1, m036ToMat_mul, m036ToMat_eB, m036ToMat_eAInv] at h
    rw [m036ToMat_mul, m036ToMat_mul, m036ToMat_mul, m036ToMat_mul,
      m036ToMat_g3, m036ToMat_g0,
      m036ToMat_inv_of_sl2 m036ToMat_g5,
      m036ToMat_inv_of_sl2 m036ToMat_g4,
      m036ToMat_inv_of_sl2 m036ToMat_g2] at h
    exact h.symm
  rw [← hprod]
  exact M036MatCover5.mul_mem (M036MatCover5.mul_mem (M036MatCover5.mul_mem
    (M036MatCover5.mul_mem hg3 hg0) (M036MatCover5.inv_mem hg5))
    (M036MatCover5.inv_mem hg4)) (M036MatCover5.inv_mem hg2)

private noncomputable def evalCoverGenG : M036Alg.CoverGen → M036MatCover5
  | .g0 => ⟨m036GenA ^ 5, Subgroup.subset_closure (by simp)⟩
  | .g0Inv => ⟨m036GenA ^ 5, Subgroup.subset_closure (by simp)⟩⁻¹
  | .x1 => ⟨m036GenB * m036GenA⁻¹, x1_mem_cover5⟩
  | .x1Inv => ⟨m036GenB * m036GenA⁻¹, x1_mem_cover5⟩⁻¹
  | .g2 => ⟨m036GenA * m036GenB * m036GenA⁻¹ ^ 2, Subgroup.subset_closure (by simp)⟩
  | .g2Inv => ⟨m036GenA * m036GenB * m036GenA⁻¹ ^ 2, Subgroup.subset_closure (by simp)⟩⁻¹
  | .g3 => ⟨m036GenA ^ 2 * m036GenB * m036GenA⁻¹ ^ 3, Subgroup.subset_closure (by simp)⟩
  | .g3Inv => ⟨m036GenA ^ 2 * m036GenB * m036GenA⁻¹ ^ 3, Subgroup.subset_closure (by simp)⟩⁻¹
  | .g4 => ⟨m036GenA ^ 3 * m036GenB * m036GenA⁻¹ ^ 4, Subgroup.subset_closure (by simp)⟩
  | .g4Inv => ⟨m036GenA ^ 3 * m036GenB * m036GenA⁻¹ ^ 4, Subgroup.subset_closure (by simp)⟩⁻¹
  | .g5 => ⟨m036GenA ^ 4 * m036GenB, Subgroup.subset_closure (by simp)⟩
  | .g5Inv => ⟨m036GenA ^ 4 * m036GenB, Subgroup.subset_closure (by simp)⟩⁻¹

private lemma m036ToMat_gx1 :
    m036ToMat M036Alg.gx1 =
      ((m036GenB * m036GenA⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) := by
  unfold M036Alg.gx1
  rw [m036ToMat_mul, m036ToMat_eB, m036ToMat_eAInv]
  rfl

private lemma m036ToMat_evalCoverGen (c : M036Alg.CoverGen) :
    m036ToMat (M036Alg.evalCoverGen c) =
      ((evalCoverGenG c : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
  cases c
  · exact m036ToMat_g0
  · exact m036ToMat_inv_of_sl2 m036ToMat_g0
  · exact m036ToMat_gx1
  · exact m036ToMat_inv_of_sl2 m036ToMat_gx1
  · exact m036ToMat_g2
  · exact m036ToMat_inv_of_sl2 m036ToMat_g2
  · exact m036ToMat_g3
  · exact m036ToMat_inv_of_sl2 m036ToMat_g3
  · exact m036ToMat_g4
  · exact m036ToMat_inv_of_sl2 m036ToMat_g4
  · exact m036ToMat_g5
  · exact m036ToMat_inv_of_sl2 m036ToMat_g5

private noncomputable def evalCoverWordG (w : List M036Alg.CoverGen) : M036MatCover5 :=
  (w.map evalCoverGenG).prod

private lemma m036ToMat_evalCoverWord_aux (acc : M036Alg) (w : List M036Alg.CoverGen) :
    m036ToMat (w.foldl (fun a l ↦ M036Alg.mul a (M036Alg.evalCoverGen l)) acc) =
      m036ToMat acc * ((evalCoverWordG w : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) := by
  induction w generalizing acc with
  | nil => simp [evalCoverWordG]
  | cons l t ih =>
    simp only [List.foldl_cons, evalCoverWordG, List.map_cons, List.prod_cons, ih,
      m036ToMat_mul, m036ToMat_evalCoverGen, Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_assoc]

private lemma m036ToMat_evalCoverWord (w : List M036Alg.CoverGen) :
    m036ToMat (M036Alg.evalCoverWord w) =
      ((evalCoverWordG w : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [M036Alg.evalCoverWord, m036ToMat_evalCoverWord_aux, m036ToMat_eOne, Matrix.one_mul]

private noncomputable def varG (i : ℕ) : M036MatCover5 :=
  match M036Alg.nonLOWords[i]? with
  | some w => evalCoverWordG w
  | none => 1

private noncomputable def litG (l : M036Alg.Lit) : M036MatCover5 :=
  if l.2 then varG l.1 else (varG l.1)⁻¹

private lemma litG_neg (l : M036Alg.Lit) : litG (M036Alg.negLit l) = (litG l)⁻¹ := by
  rcases l with ⟨v, b⟩
  cases b <;> simp [litG, M036Alg.negLit]

private lemma m036ToMat_litG (l : M036Alg.Lit) :
    m036ToMat (M036Alg.evalLitAlg M036Alg.nonLOAlgs l) =
      ((litG l : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
  unfold M036Alg.evalLitAlg M036Alg.nonLOAlgs litG varG
  by_cases hi : l.1 < M036Alg.nonLOWords.length
  · have h1 : (M036Alg.nonLOWords.map M036Alg.evalCoverWord)[l.1]? =
        some (M036Alg.evalCoverWord (M036Alg.nonLOWords[l.1]'hi)) := by
      simp [hi]
    have h2 : M036Alg.nonLOWords[l.1]? = some (M036Alg.nonLOWords[l.1]'hi) := by
      simp [hi]
    rw [h1, h2]
    cases l.2
    · exact m036ToMat_inv_of_sl2 (m036ToMat_evalCoverWord _)
    · exact m036ToMat_evalCoverWord _
  · have h1 : (M036Alg.nonLOWords.map M036Alg.evalCoverWord)[l.1]? = none := by
      simp [hi]
    have h2 : M036Alg.nonLOWords[l.1]? = none := by
      simp [hi]
    rw [h1, h2]
    cases l.2 <;> simp [m036ToMat_eOne]

private lemma varG_ne_one {i : ℕ} (hi : i < M036Alg.nonLOWords.length) : varG i ≠ 1 := by
  have hcheck := M036Alg.m036_algebraic_cert.2.2.2.2.2.2.2.1
  simp only [M036Alg.checkTriplesAndTraces, Bool.and_eq_true] at hcheck
  have hall := List.all_eq_true.mp hcheck.1
  have hmem : M036Alg.evalCoverWord (M036Alg.nonLOWords[i]'hi) ∈ M036Alg.nonLOAlgs :=
    List.mem_map.mpr ⟨M036Alg.nonLOWords[i]'hi, List.getElem_mem hi, rfl⟩
  have htr_ne :
      M036Alg.tr (M036Alg.evalCoverWord (M036Alg.nonLOWords[i]'hi)) ≠ Eis.two := by
    have h := hall _ hmem
    simpa [bne_iff_ne] using h
  intro h1
  have hmat :
      m036ToMat (M036Alg.evalCoverWord (M036Alg.nonLOWords[i]'hi)) = 1 := by
    rw [m036ToMat_evalCoverWord]
    have hv : varG i = evalCoverWordG (M036Alg.nonLOWords[i]'hi) := by simp [varG, hi]
    rw [← hv, h1]
    rfl
  have htr :
      Matrix.trace (m036ToMat (M036Alg.evalCoverWord (M036Alg.nonLOWords[i]'hi))) = 2 := by
    rw [hmat]; simp
  rw [m036ToMat_tr, ← eisToC_two] at htr
  exact htr_ne (eisToC_injective htr)

private lemma triple_mul_eq {ti : ℕ} {a b c : M036Alg.Lit}
    (hti : M036Alg.nonLOTriples[ti]? = some (a, b, c)) :
    litG a * litG b = litG c := by
  have hcheck := M036Alg.m036_algebraic_cert.2.2.2.2.2.2.2.1
  simp only [M036Alg.checkTriplesAndTraces, Bool.and_eq_true] at hcheck
  have hall := List.all_eq_true.mp hcheck.2
  have hmem : (a, b, c) ∈ M036Alg.nonLOTriples := List.mem_of_getElem? hti
  have hti_ok := hall (a, b, c) hmem
  simp only [Bool.and_eq_true, beq_iff_eq] at hti_ok
  apply Subtype.ext
  apply Subtype.ext
  have h := congrArg m036ToMat hti_ok.2
  rw [m036ToMat_mul, m036ToMat_litG, m036ToMat_litG, m036ToMat_litG] at h
  exact h

section OrderTree

variable [LinearOrder M036MatCover5] [MulLeftStrictMono M036MatCover5]

private lemma one_lt_mul_of_one_lt {x y : M036MatCover5} (hx : 1 < x) (hy : 1 < y) :
    1 < x * y := by
  have hxy : x * 1 < x * y := mul_lt_mul_right hy x
  rw [mul_one] at hxy
  exact lt_trans hx hxy

private lemma not_one_lt_inv_of_one_lt {x : M036MatCover5}
    (hx : 1 < x) (hxi : 1 < x⁻¹) : False := by
  have h := one_lt_mul_of_one_lt hx hxi
  rw [mul_inv_cancel] at h
  exact lt_irrefl 1 h

private lemma one_lt_of_lit_ne {x : M036MatCover5} (hx : x ≠ 1) : 1 < x ∨ 1 < x⁻¹ := by
  rcases lt_trichotomy 1 x with h | h | h
  · exact Or.inl h
  · exact (hx h.symm).elim
  · right
    have h1 : x⁻¹ * x < x⁻¹ * 1 := mul_lt_mul_right h x⁻¹
    simpa [inv_mul_cancel] using h1

private lemma checkStep_sound {env : List M036Alg.Lit} {l : M036Alg.Lit} {ti : ℕ}
    (henv : ∀ k ∈ env, (1 : M036MatCover5) < litG k)
    (hstep : M036Alg.checkStep env l ti = true) :
    (1 : M036MatCover5) < litG l := by
  unfold M036Alg.checkStep at hstep
  split at hstep
  · cases hstep
  · rename_i a b c hti
    have hmul : litG a * litG b = litG c := triple_mul_eq hti
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_eq_mem,
      decide_eq_true_eq] at hstep
    rcases hstep with (⟨⟨rfl, ha⟩, hb⟩ | ⟨⟨rfl, hb⟩, hnc⟩) | ⟨⟨rfl, ha⟩, hnc⟩
    · rw [← hmul]
      exact one_lt_mul_of_one_lt (henv a ha) (henv b hb)
    · rw [litG_neg]
      have h1 : 1 < litG b := henv b hb
      have h2 : 1 < (litG c)⁻¹ := by simpa [litG_neg] using henv _ hnc
      have hprod : 1 < litG b * (litG c)⁻¹ := one_lt_mul_of_one_lt h1 h2
      have heq : litG b * (litG c)⁻¹ = (litG a)⁻¹ := by
        rw [← hmul, _root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
      rwa [heq] at hprod
    · rw [litG_neg]
      have h1 : 1 < litG a := henv a ha
      have h2 : 1 < (litG c)⁻¹ := by simpa [litG_neg] using henv _ hnc
      have hprod : 1 < (litG c)⁻¹ * litG a := one_lt_mul_of_one_lt h2 h1
      have heq : (litG c)⁻¹ * litG a = (litG b)⁻¹ := by
        rw [← hmul, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      rwa [heq] at hprod

private lemma applySteps_sound {env env' : List M036Alg.Lit} {steps : List (M036Alg.Lit × ℕ)}
    (henv : ∀ k ∈ env, (1 : M036MatCover5) < litG k)
    (happ : M036Alg.applySteps env steps = some env') :
    ∀ k ∈ env', (1 : M036MatCover5) < litG k := by
  induction steps generalizing env with
  | nil =>
    simp only [M036Alg.applySteps, Option.some.injEq] at happ
    subst happ; exact henv
  | cons s rest ih =>
    rcases s with ⟨l, ti⟩
    simp only [M036Alg.applySteps] at happ
    split at happ
    · rename_i hstep
      apply ih (fun k hk ↦ ?_) happ
      rcases List.mem_cons.mp hk with rfl | hk'
      · exact checkStep_sound henv hstep
      · exact henv k hk'
    · cases happ

private lemma checkContra_sound {env : List M036Alg.Lit} {ti : ℕ}
    (henv : ∀ k ∈ env, (1 : M036MatCover5) < litG k)
    (hcontra : M036Alg.checkContra env ti = true) : False := by
  unfold M036Alg.checkContra at hcontra
  split at hcontra
  · cases hcontra
  · rename_i a b c hti
    simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hcontra
    have hmul : litG a * litG b = litG c := triple_mul_eq hti
    have hc : 1 < litG c := hmul ▸ one_lt_mul_of_one_lt (henv a hcontra.1.1) (henv b hcontra.1.2)
    have hci : 1 < (litG c)⁻¹ := by simpa [litG_neg] using henv _ hcontra.2
    exact not_one_lt_inv_of_one_lt hc hci

private lemma checkTree_sound {t : M036Alg.SignTree} {env : List M036Alg.Lit}
    (henv : ∀ k ∈ env, (1 : M036MatCover5) < litG k)
    (ht : M036Alg.checkTree env t = true) : False := by
  induction t generalizing env with
  | leaf steps ti =>
    simp only [M036Alg.checkTree] at ht
    cases happ : M036Alg.applySteps env steps with
    | none => rw [happ] at ht; cases ht
    | some env' =>
      rw [happ] at ht
      exact checkContra_sound (applySteps_sound henv happ) ht
  | branch steps v tPos tNeg ihPos ihNeg =>
    simp only [M036Alg.checkTree] at ht
    cases happ : M036Alg.applySteps env steps with
    | none => rw [happ] at ht; cases ht
    | some env' =>
      rw [happ] at ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      have henv' := applySteps_sound henv happ
      rcases one_lt_of_lit_ne (varG_ne_one ht.1.1) with hpos | hneg
      · refine ihPos (fun k hk ↦ ?_) ht.1.2
        rcases List.mem_cons.mp hk with rfl | hk'
        · exact hpos
        · exact henv' k hk'
      · refine ihNeg (fun k hk ↦ ?_) ht.2
        rcases List.mem_cons.mp hk with rfl | hk'
        · exact hneg
        · exact henv' k hk'

private lemma not_one_lt_var0 : ¬ ((1 : M036MatCover5) < varG 0) := by
  intro h0
  refine checkTree_sound (env := [(0, true)]) (fun k hk ↦ ?_)
    M036Alg.m036_algebraic_cert.2.2.2.2.2.2.2.2
  simp only [List.mem_singleton] at hk
  subst hk
  exact h0

end OrderTree

/-- `M036MatCover5` is not left-orderable. -/
theorem m036MatCover5_not_isLeftOrderable : ¬ Collision.IsLeftOrderable M036MatCover5 := by
  rintro ⟨instLO, instMono⟩
  let _ : LinearOrder M036MatCover5 := instLO
  let _ : MulLeftStrictMono M036MatCover5 := instMono
  rcases one_lt_of_lit_ne (varG_ne_one (by decide : 0 < M036Alg.nonLOWords.length)) with hpos | hneg
  · exact not_one_lt_var0 hpos
  · -- Reverse the linear order to obtain a left-invariant order with `1 < varG 0`.
    have hlt : varG 0 < (1 : M036MatCover5) := by
      have h := instMono.elim (varG 0) hneg
      simpa [mul_inv_cancel] using h
    let instLO' : LinearOrder M036MatCover5 := OrderDual.instLinearOrder M036MatCover5
    have instMono' : @MulLeftStrictMono M036MatCover5 _ instLO'.toLT :=
      ⟨fun a _ _ hbc ↦ instMono.elim a hbc⟩
    exact @not_one_lt_var0 instLO' instMono' hlt

/-- Separation from both Bowditch and Kionke–Raimbault Proposition 4.5. -/
theorem m036MatCover5_fails_bowditch_and_kr :
    m036GenA * m036GenB⁻¹ ∈ M036MatCover5 ∧
    ‖Matrix.trace ((m036GenA * m036GenB⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ)‖ = 2 ∧
    let ch : ℝ := 1 + Real.sqrt 3
    let ct : ℝ := 1 - Real.sqrt 3
    ch < 3 ∧ ch < 1 + Real.sqrt (2 - 2 * ct) ∧ 2 - ct ≤ ch := by
  have hmem : m036GenA * m036GenB⁻¹ ∈ M036MatCover5 := by
    have hinv : (m036GenB * m036GenA⁻¹)⁻¹ = m036GenA * m036GenB⁻¹ := by
      rw [_root_.mul_inv_rev, inv_inv]
    rw [← hinv]
    exact M036MatCover5.inv_mem x1_mem_cover5
  have htr_norm :
      ‖Matrix.trace ((m036GenA * m036GenB⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ)‖ = 2 := by
    have hmat : ((m036GenA * m036GenB⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) = m036ToMat (M036Alg.mul M036Alg.eA M036Alg.eBInv) := by
      rw [m036ToMat_mul, m036ToMat_eA, m036ToMat_eBInv]; rfl
    rw [hmat, m036ToMat_tr, M036Alg.m036_algebraic_cert.2.2.2.1]
    have hsq : ‖eisToC ⟨-2, 2⟩‖ ^ 2 = 2 ^ 2 := by
      rw [eisToC_norm_sq]; norm_num
    nlinarith [norm_nonneg (eisToC ⟨-2, 2⟩)]
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_lt2 : Real.sqrt 3 < 2 := by
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  have h3_lt : 3 < 2 * Real.sqrt 3 := by
    have hsq : (3 : ℝ) ^ 2 < (2 * Real.sqrt 3) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    nlinarith
  have hkr : Real.sqrt 3 < Real.sqrt (2 - 2 * (1 - Real.sqrt 3)) := by
    rw [show 2 - 2 * (1 - Real.sqrt 3) = 2 * Real.sqrt 3 by ring]
    exact Real.sqrt_lt_sqrt (by norm_num) h3_lt
  exact ⟨hmem, htr_norm, by linarith, by linarith, by linarith⟩

end M036

end HyperbolicUP.Proof
end
