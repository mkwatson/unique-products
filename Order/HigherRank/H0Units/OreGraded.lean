module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Defs

/-!
# Weighted Ore extension `k[Z₁,…,Z₆,X][Y; id, X² ∂/∂X]` in characteristic `2`

Defines the graded noncommutative Ore extension `OrePoly k` over a field `k` of characteristic `2`,
represented as polynomials in `Y` over `A = k[Z₁,…,Z₆,X] = MvPolynomial (Fin 7) k` with weights
`w(Zᵢ) = 2` (`i : Fin 6`), `w(X) = 1` (variable `6`), and `w(Y) = 1`.
-/

@[expose] public section

namespace H0Units.OreGraded

open MvPolynomial Polynomial

section Definitions

variable (k : Type*) [Field k] [CharP k 2]

/-- Base polynomial ring `k[Z₁,…,Z₆,X]`, with `Z₁,…,Z₆` as indices `0,…,5` and `X` as index `6`. -/
abbrev BasePoly : Type _ := MvPolynomial (Fin 7) k

/-- Underlying type of the Ore extension `k[Z₁,…,Z₆,X][Y; id, X² ∂/∂X]`. -/
abbrev OrePoly : Type _ := Polynomial (BasePoly k)

/-- Weighted degree of an exponent vector on `(Z₁,…,Z₆,X)`: `2 ∑ᵢ cᵢ + a`. -/
def polyWeight (e : Fin 7 →₀ ℕ) : ℕ :=
  2 * (e 0 + e 1 + e 2 + e 3 + e 4 + e 5) + e 6

lemma polyWeight_zero : polyWeight 0 = 0 := by
  simp [polyWeight]

lemma polyWeight_add (e₁ e₂ : Fin 7 →₀ ℕ) :
    polyWeight (e₁ + e₂) = polyWeight e₁ + polyWeight e₂ := by
  simp only [polyWeight, Finsupp.add_apply]
  ring

lemma polyWeight_single_six (n : ℕ) :
    polyWeight (Finsupp.single (6 : Fin 7) n) = n := by
  simp [polyWeight]

/-- The derivation `δ = X² ∂/∂X` on `k[Z₁,…,Z₆,X]` in characteristic `2`. -/
noncomputable def deltaX : BasePoly k →ₗ[k] BasePoly k where
  toFun f :=
    AddMonoidAlgebra.ofCoeff <|
      Finsupp.mapDomain (fun e : Fin 7 →₀ ℕ => e + Finsupp.single (6 : Fin 7) 1)
        (f.coeff.filter fun e => e 6 % 2 = 1)
  map_add' f g := by
    apply AddMonoidAlgebra.ext
    change Finsupp.mapDomain _ ((f.coeff + g.coeff).filter _) =
      Finsupp.mapDomain _ (f.coeff.filter _) + Finsupp.mapDomain _ (g.coeff.filter _)
    rw [← Finsupp.mapDomain_add]
    congr 1
    ext e
    simp only [Finsupp.filter_apply, Finsupp.add_apply]
    split_ifs <;> simp
  map_smul' c f := by
    apply AddMonoidAlgebra.ext
    change Finsupp.mapDomain _ ((c • f.coeff).filter _) =
      c • Finsupp.mapDomain _ (f.coeff.filter _)
    rw [← Finsupp.mapDomain_smul]
    congr 1
    ext e
    simp only [Finsupp.filter_apply, Finsupp.smul_apply]
    split_ifs <;> simp

lemma deltaX_monomial (e : Fin 7 →₀ ℕ) (c : k) :
    deltaX k (MvPolynomial.monomial e c) =
      if e 6 % 2 = 1 then MvPolynomial.monomial (e + Finsupp.single (6 : Fin 7) 1) c else 0 := by
  have hcoeff : (MvPolynomial.monomial e c : BasePoly k).coeff = Finsupp.single e c := rfl
  split_ifs with h
  · apply AddMonoidAlgebra.ext
    change Finsupp.mapDomain _ ((MvPolynomial.monomial e c : BasePoly k).coeff.filter _) =
      Finsupp.single (e + Finsupp.single (6 : Fin 7) 1) c
    rw [hcoeff]
    have hf : (Finsupp.single e c).filter (fun e' : Fin 7 →₀ ℕ => e' 6 % 2 = 1) =
        Finsupp.single e c := by
      ext e'
      by_cases he : e' = e
      · subst he; simp [Finsupp.filter_apply, h]
      · simp [Finsupp.filter_apply, Finsupp.single_apply, he]
    rw [hf, Finsupp.mapDomain_single]
  · apply AddMonoidAlgebra.ext
    change Finsupp.mapDomain _ ((MvPolynomial.monomial e c : BasePoly k).coeff.filter _) = 0
    rw [hcoeff]
    have hf : (Finsupp.single e c).filter (fun e' : Fin 7 →₀ ℕ => e' 6 % 2 = 1) = 0 := by
      ext e'
      by_cases he : e' = e
      · subst he; simp [Finsupp.filter_apply, h]
      · simp [Finsupp.filter_apply, Finsupp.single_apply, he]
    rw [hf, Finsupp.mapDomain_zero]

lemma deltaX_support_weight {d : ℕ} {f : BasePoly k}
    (hf : ∀ e ∈ f.support, polyWeight e = d) :
    ∀ e ∈ (deltaX k f).support, polyWeight e = d + 1 := by
  intro e he
  have hdom : e ∈ (Finsupp.mapDomain (fun e' : Fin 7 →₀ ℕ => e' + Finsupp.single (6 : Fin 7) 1)
      (f.coeff.filter (fun e' => e' 6 % 2 = 1))).support := he
  have hmem := Finsupp.mapDomain_support hdom
  rw [Finset.mem_image] at hmem
  obtain ⟨e', he', rfl⟩ := hmem
  rw [Finsupp.support_filter, Finset.mem_filter] at he'
  rw [polyWeight_add, hf e' he'.1, polyWeight_single_six]

/-- Left multiplication by `Y` in `OrePoly k`: `Y * (∑ a_j Y^j) = ∑ a_j Y^{j+1} + ∑ δ(a_j) Y^j`. -/
noncomputable def leftMulY : OrePoly k →ₗ[k] OrePoly k where
  toFun P := P * Polynomial.X +
    Polynomial.ofFinsupp (AddMonoidAlgebra.ofCoeff (P.toFinsupp.coeff.mapRange (deltaX k) (map_zero _)))
  map_add' P Q := by
    ext j
    simp only [add_mul, Polynomial.coeff_add, Polynomial.coeff_ofFinsupp,
      AddMonoidAlgebra.coeff_ofCoeff, Finsupp.mapRange_apply, Polynomial.toFinsupp_apply,
      map_add]
    abel
  map_smul' c P := by
    ext j
    simp only [RingHom.id_apply, Polynomial.coeff_add, Polynomial.coeff_smul,
      Polynomial.coeff_ofFinsupp, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.mapRange_apply,
      Polynomial.toFinsupp_apply, smul_add, map_smul, Polynomial.coeff_mul_X]
    cases j with
    | zero => simp
    | succ j => simp

lemma leftMulY_coeff (P : OrePoly k) (j : ℕ) :
    (leftMulY k P).coeff j =
      (match j with | 0 => 0 | j' + 1 => P.coeff j') + deltaX k (P.coeff j) := by
  cases j with
  | zero =>
    simp [leftMulY, Polynomial.coeff_add, Polynomial.coeff_mul_X, Polynomial.coeff_ofFinsupp,
      AddMonoidAlgebra.coeff_ofCoeff, Finsupp.mapRange_apply, Polynomial.toFinsupp_apply]
  | succ j' =>
    simp [leftMulY, Polynomial.coeff_add, Polynomial.coeff_mul_X, Polynomial.coeff_ofFinsupp,
      AddMonoidAlgebra.coeff_ofCoeff, Finsupp.mapRange_apply, Polynomial.toFinsupp_apply]

lemma leftMulY_iter_coeff_gt (i : ℕ) (Q : OrePoly k) (e : ℕ)
    (hQ : ∀ j > e, Q.coeff j = 0) :
    ∀ j > i + e, ((leftMulY k)^[i] Q).coeff j = 0 := by
  induction i with
  | zero => simpa using hQ
  | succ i ih =>
    intro j hj
    rw [Function.iterate_succ_apply', leftMulY_coeff]
    cases j with
    | zero => omega
    | succ j' =>
      dsimp only
      rw [ih j' (by omega), ih (j' + 1) (by omega), map_zero, add_zero]

lemma leftMulY_iter_coeff_top (i : ℕ) (Q : OrePoly k) (e : ℕ)
    (hQ : ∀ j > e, Q.coeff j = 0) :
    ((leftMulY k)^[i] Q).coeff (i + e) = Q.coeff e := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', Nat.succ_add, leftMulY_coeff]
    dsimp only
    have hgt : ((leftMulY k)^[i] Q).coeff (i + e + 1) = 0 :=
      leftMulY_iter_coeff_gt k i Q e hQ (i + e + 1) (by omega)
    rw [ih, hgt, map_zero, add_zero]

/-- Skew multiplication on `OrePoly k`: `(∑ aᵢ Yⁱ) * Q = ∑ aᵢ (Yⁱ * Q)`. -/
noncomputable def oreMul (P Q : OrePoly k) : OrePoly k :=
  P.sum fun i a => Polynomial.C a * (leftMulY k)^[i] Q

lemma oreMul_add_left (P₁ P₂ Q : OrePoly k) :
    oreMul k (P₁ + P₂) Q = oreMul k P₁ Q + oreMul k P₂ Q := by
  unfold oreMul
  rw [Polynomial.sum_add_index]
  · intro _; simp
  · intro _ _ _; rw [map_add, add_mul]

lemma oreMul_monomial_left (a : BasePoly k) (b : ℕ) (Q : OrePoly k) :
    oreMul k (Polynomial.monomial b a) Q = Polynomial.C a * (leftMulY k)^[b] Q := by
  unfold oreMul
  rw [Polynomial.sum_monomial_index]
  simp

/-- Weighted homogeneity of degree `d` in `OrePoly k`: every monomial `e * Y^j` has
`polyWeight e + j = d`. -/
def IsWeightedHomog (d : ℕ) (P : OrePoly k) : Prop :=
  ∀ j : ℕ, ∀ e ∈ (P.coeff j).support, polyWeight e + j = d

lemma isWeightedHomog_zero (d : ℕ) : IsWeightedHomog k d 0 := by
  intro j e he; simp at he

lemma isWeightedHomog_add {d : ℕ} {P Q : OrePoly k}
    (hP : IsWeightedHomog k d P) (hQ : IsWeightedHomog k d Q) :
    IsWeightedHomog k d (P + Q) := by
  intro j e he
  rw [Polynomial.coeff_add] at he
  rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h1 | h2
  · exact hP j e h1
  · exact hQ j e h2

lemma isWeightedHomog_smul {d : ℕ} (c : k) {P : OrePoly k}
    (hP : IsWeightedHomog k d P) :
    IsWeightedHomog k d (c • P) := by
  intro j e he
  rw [Polynomial.coeff_smul] at he
  exact hP j e (Finsupp.support_smul he)

lemma isWeightedHomog_leftMulY {d : ℕ} {P : OrePoly k} (hP : IsWeightedHomog k d P) :
    IsWeightedHomog k (d + 1) (leftMulY k P) := by
  intro j e he
  rw [leftMulY_coeff] at he
  rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h1 | h2
  · cases j with
    | zero => simp at h1
    | succ j' =>
      have := hP j' e h1
      omega
  · have hdeg : ∀ e' ∈ (P.coeff j).support, polyWeight e' = d - j := by
      intro e' he'
      have := hP j e' he'
      omega
    have hne : (P.coeff j).support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, MvPolynomial.support_eq_empty] at hempty
      rw [hempty, map_zero] at h2
      simp at h2
    obtain ⟨e₀, he₀⟩ := hne
    have hjle : j ≤ d := by have := hP j e₀ he₀; omega
    have hw := deltaX_support_weight k hdeg e h2
    omega

lemma isWeightedHomog_leftMulY_iter {d : ℕ} (i : ℕ) {P : OrePoly k}
    (hP : IsWeightedHomog k d P) :
    IsWeightedHomog k (d + i) ((leftMulY k)^[i] P) := by
  induction i with
  | zero => simpa using hP
  | succ i ih =>
    rw [Function.iterate_succ_apply', ← Nat.add_assoc]
    exact isWeightedHomog_leftMulY k ih

/-- Product of weighted homogeneous elements is weighted homogeneous of the sum of weights. -/
theorem isWeightedHomog_oreMul {d₁ d₂ : ℕ} {P Q : OrePoly k}
    (hP : IsWeightedHomog k d₁ P) (hQ : IsWeightedHomog k d₂ Q) :
    IsWeightedHomog k (d₁ + d₂) (oreMul k P Q) := by
  unfold oreMul
  rw [Polynomial.sum_def]
  intro j e he
  rw [Polynomial.finset_sum_coeff] at he
  have hmem : (∑ i ∈ P.support, (Polynomial.C (P.coeff i) * (leftMulY k)^[i] Q).coeff j).coeff e ≠ 0 :=
    Finsupp.mem_support_iff.mp he
  have hex : ∃ i ∈ P.support, e ∈ ((Polynomial.C (P.coeff i) * (leftMulY k)^[i] Q).coeff j).support := by
    by_contra hall
    push Not at hall
    apply hmem
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply]
    apply Finset.sum_eq_zero
    intro i hi
    exact Finsupp.notMem_support_iff.mp (hall i hi)
  obtain ⟨i, hi, hei⟩ := hex
  rw [Polynomial.coeff_C_mul] at hei
  have hmul_supp := MvPolynomial.support_mul (P.coeff i) (((leftMulY k)^[i] Q).coeff j) hei
  rw [Finset.mem_add] at hmul_supp
  obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := hmul_supp
  have hw1 := hP i e₁ he₁
  have hw2 := isWeightedHomog_leftMulY_iter k i hQ j e₂ he₂
  rw [polyWeight_add]
  omega

/-- **No zero divisors in the weighted Ore extension `OrePoly k`**: the product of any two
nonzero elements is nonzero (detected at the leading `Y`-degree). -/
theorem oreMul_ne_zero {P Q : OrePoly k} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    oreMul k P Q ≠ 0 := by
  intro hzero
  set d := P.natDegree
  set e := Q.natDegree
  have hcoeff := congrArg (fun R : OrePoly k => R.coeff (d + e)) hzero
  rw [Polynomial.coeff_zero] at hcoeff
  unfold oreMul at hcoeff
  rw [Polynomial.sum_def, Polynomial.finset_sum_coeff] at hcoeff
  have hQ_gt : ∀ j > e, Q.coeff j = 0 := fun j hj => Polynomial.coeff_eq_zero_of_natDegree_lt hj
  have hd_mem : d ∈ P.support := Polynomial.natDegree_mem_support_of_nonzero hP
  have hsum_single :
      ∑ i ∈ P.support, (Polynomial.C (P.coeff i) * (leftMulY k)^[i] Q).coeff (d + e) =
      P.coeff d * Q.coeff e := by
    rw [Finset.sum_eq_single d]
    · rw [Polynomial.coeff_C_mul, leftMulY_iter_coeff_top k d Q e hQ_gt]
    · intro i hi hne
      have hilt : i < d := lt_of_le_of_ne (Polynomial.le_natDegree_of_mem_supp i hi) hne
      rw [Polynomial.coeff_C_mul,
        leftMulY_iter_coeff_gt k i Q e hQ_gt (d + e) (by omega), mul_zero]
    · intro hd_not; exact absurd hd_mem hd_not
  rw [hsum_single] at hcoeff
  have ha : P.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hb : Q.coeff e ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
  exact mul_ne_zero ha hb hcoeff

end Definitions

end H0Units.OreGraded
