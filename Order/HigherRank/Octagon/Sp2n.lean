module

public import Order.HigherRank.Octagon.Octagon
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Tactic.FinCases

/-!
# Applications to `OctagonGroup`, `SpGamma n N`, and finite-index subgroups of `Sp_{2n}(ℤ)`

Constructs the eight signed symplectic root transvections in `Matrix.symplecticGroup (Fin n) ℤ`
(`n ≥ 2`) in Mathlib's `fromBlocks` convention `J = fromBlocks 0 (-1) 1 0`, verifies all twenty
`B₂` octagon relations with uniform parameters `(α, β, γ) = (N, N², 2N)`, and derives the
corollaries for `OctagonGroup`, `Sp4OctagonGroup`, principal congruence subgroups `SpGamma n N`,
and finite-index subgroups of `Sp_{2n}(ℤ)`.
-/

@[expose] public section

namespace Collision.HexGen.Proof

open Matrix

/-! ### Elementary `n × n` matrices and symplectic transvections -/

/-- Single-entry matrix `c * E_{i, j}` in `Mₙ(ℤ)`. -/
def singleMat {n : ℕ} (i j : Fin n) (c : ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun r s => if r = i ∧ s = j then c else 0

private lemma singleMat_apply {n : ℕ} (i j : Fin n) (c : ℤ) (r s : Fin n) :
    singleMat i j c r s = if r = i ∧ s = j then c else 0 := rfl

private lemma singleMat_zero {n : ℕ} (i j : Fin n) : singleMat i j 0 = 0 := by
  ext r s; simp [singleMat_apply]

private lemma singleMat_add {n : ℕ} (i j : Fin n) (a b : ℤ) :
    singleMat i j a + singleMat i j b = singleMat i j (a + b) := by
  ext r s; by_cases h : r = i ∧ s = j <;> simp [singleMat_apply, h]

private lemma singleMat_neg {n : ℕ} (i j : Fin n) (a : ℤ) :
    -singleMat i j a = singleMat i j (-a) := by
  ext r s; by_cases h : r = i ∧ s = j <;> simp [singleMat_apply, h]

private lemma singleMat_smul {n : ℕ} (i j : Fin n) (m a : ℤ) :
    m • singleMat i j a = singleMat i j (m * a) := by
  ext r s; by_cases h : r = i ∧ s = j <;> simp [singleMat_apply, h]

lemma singleMat_transpose {n : ℕ} (i j : Fin n) (c : ℤ) :
    (singleMat i j c)ᵀ = singleMat j i c := by
  ext r s; simp [singleMat_apply, and_comm]

private lemma singleMat_mul_eq_zero {n : ℕ} {i j k l : Fin n} (hjk : j ≠ k) (a b : ℤ) :
    singleMat i j a * singleMat k l b = 0 := by
  ext r s
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro t _
  by_cases htj : t = j
  · subst htj; simp [singleMat_apply, hjk]
  · simp [singleMat_apply, htj]

private lemma singleMat_mul_chain {n : ℕ} {i j k : Fin n} (a b : ℤ) :
    singleMat i j a * singleMat j k b = singleMat i k (a * b) := by
  ext r s
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · by_cases hri : r = i <;> by_cases hsk : s = k <;> simp [singleMat_apply, hri, hsk]
  · intro t _ htj; simp [singleMat_apply, htj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma singleMat_map_modN {n N : ℕ} (i j : Fin n) (c : ℤ) :
    (singleMat i j (c * (N : ℤ))).map (Int.castRingHom (ZMod N)) = 0 := by
  ext r s
  change ((singleMat i j (c * (N : ℤ)) r s : ℤ) : ZMod N) = 0
  by_cases h : r = i ∧ s = j <;> simp [singleMat_apply, h]

/-- Symmetric off-diagonal matrix `c * (E_{i, j} + E_{j, i})`. -/
def symOffMat {n : ℕ} (i j : Fin n) (c : ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  singleMat i j c + singleMat j i c

lemma symOffMat_transpose {n : ℕ} (i j : Fin n) (c : ℤ) :
    (symOffMat i j c)ᵀ = symOffMat i j c := by
  simp [symOffMat, singleMat_transpose, add_comm]

private lemma symOffMat_smul {n : ℕ} (i j : Fin n) (m c : ℤ) :
    m • symOffMat i j c = symOffMat i j (m * c) := by
  rw [symOffMat, smul_add, singleMat_smul, singleMat_smul, symOffMat]

/-- Upper-right symmetric symplectic transvection `fromBlocks 1 S 0 1` (`Sᵀ = S`). -/
def upperSymSp {n : ℕ} {S : Matrix (Fin n) (Fin n) ℤ} (hS : Sᵀ = S) :
    Matrix.symplecticGroup (Fin n) ℤ :=
  ⟨Matrix.fromBlocks 1 S 0 1, by
    rw [SymplecticGroup.mem_iff, Matrix.J, Matrix.fromBlocks_transpose,
      Matrix.transpose_one, Matrix.transpose_zero, hS,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp⟩

/-- Lower-left symmetric symplectic transvection `fromBlocks 1 0 S 1` (`Sᵀ = S`). -/
def lowerSymSp {n : ℕ} {S : Matrix (Fin n) (Fin n) ℤ} (hS : Sᵀ = S) :
    Matrix.symplecticGroup (Fin n) ℤ :=
  ⟨Matrix.fromBlocks 1 0 S 1, by
    rw [SymplecticGroup.mem_iff, Matrix.J, Matrix.fromBlocks_transpose,
      Matrix.transpose_one, Matrix.transpose_zero, hS,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp⟩

private lemma one_add_singleMat_mul_one_add {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a b : ℤ) :
    (1 + singleMat i j a) * (1 + singleMat i j b) = 1 + singleMat i j (a + b) := by
  simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one,
    singleMat_mul_eq_zero hij.symm, add_zero]
  ext r c
  simp only [Matrix.add_apply, Matrix.one_apply, singleMat_apply]
  split_ifs <;> ring

private lemma one_sub_singleMat_mul_one_sub {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a b : ℤ) :
    (1 - singleMat i j a) * (1 - singleMat i j b) = 1 - singleMat i j (a + b) := by
  simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one,
    singleMat_mul_eq_zero hij.symm, sub_zero]
  ext r c
  simp only [Matrix.sub_apply, Matrix.one_apply, singleMat_apply]
  split_ifs <;> ring

private lemma one_add_singleMat_mul_one_sub {n : ℕ} {i j : Fin n} (hij : i ≠ j) (c : ℤ) :
    (1 + singleMat i j c) * (1 - singleMat i j c) = 1 := by
  simp only [add_mul, mul_sub, Matrix.one_mul, Matrix.mul_one,
    singleMat_mul_eq_zero hij.symm]
  ext r c'
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.zero_apply,
    singleMat_apply]
  split_ifs <;> ring

private lemma one_sub_singleMat_mul_one_add {n : ℕ} {i j : Fin n} (hij : i ≠ j) (c : ℤ) :
    (1 - singleMat i j c) * (1 + singleMat i j c) = 1 := by
  simp only [sub_mul, mul_add, Matrix.one_mul, Matrix.mul_one,
    singleMat_mul_eq_zero hij.symm]
  ext r c'
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.zero_apply,
    singleMat_apply]
  split_ifs <;> ring

/-- Block-diagonal symplectic transvection `fromBlocks (1 + c E_{i,j}) 0 0 (1 - c E_{j,i})`
for `i ≠ j`. -/
def diagTransSp {n : ℕ} {i j : Fin n} (hij : i ≠ j) (c : ℤ) :
    Matrix.symplecticGroup (Fin n) ℤ :=
  ⟨Matrix.fromBlocks (1 + singleMat i j c) 0 0 (1 - singleMat j i c), by
    rw [SymplecticGroup.mem_iff, Matrix.J, Matrix.fromBlocks_transpose,
      Matrix.transpose_zero, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one,
      singleMat_transpose, singleMat_transpose,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    have hprod1 : (-singleMat i j c + -1) * (1 - singleMat i j c) = -1 := by
      rw [← neg_add, add_comm, Matrix.neg_mul, one_add_singleMat_mul_one_sub hij c]
    have hprod2 : (1 - singleMat j i c) * (1 + singleMat j i c) = 1 :=
      one_sub_singleMat_mul_one_add hij.symm c
    simp [hprod1, hprod2]⟩

private lemma upperSymSp_zero {n : ℕ} :
    upperSymSp (n := n) (S := 0) Matrix.transpose_zero = 1 := by
  apply Subtype.ext
  change Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℤ) 0 0 1 = 1
  exact Matrix.fromBlocks_one

private lemma upperSymSp_mul {n : ℕ} {S₁ S₂ : Matrix (Fin n) (Fin n) ℤ}
    (h₁ : S₁ᵀ = S₁) (h₂ : S₂ᵀ = S₂) :
    upperSymSp h₁ * upperSymSp h₂ =
      upperSymSp (S := S₁ + S₂) (by rw [Matrix.transpose_add, h₁, h₂]) := by
  apply Subtype.ext
  change Matrix.fromBlocks 1 S₁ 0 1 * Matrix.fromBlocks 1 S₂ 0 1 =
    Matrix.fromBlocks 1 (S₁ + S₂) 0 1
  rw [Matrix.fromBlocks_multiply]
  simp [add_comm]

private lemma upperSymSp_inv {n : ℕ} {S : Matrix (Fin n) (Fin n) ℤ} (hS : Sᵀ = S) :
    (upperSymSp hS)⁻¹ = upperSymSp (S := -S) (by rw [Matrix.transpose_neg, hS]) := by
  apply inv_eq_of_mul_eq_one_right
  rw [upperSymSp_mul]
  apply Subtype.ext
  change Matrix.fromBlocks 1 (S + -S) 0 1 = 1
  rw [add_neg_cancel, Matrix.fromBlocks_one]

private lemma upperSymSp_zpow {n : ℕ} {S : Matrix (Fin n) (Fin n) ℤ} (hS : Sᵀ = S) (m : ℤ) :
    (upperSymSp hS) ^ m = upperSymSp (S := m • S) (by rw [Matrix.transpose_smul, hS]) := by
  induction m using Int.induction_on with
  | zero =>
    rw [zpow_zero]
    apply Subtype.ext
    change (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ) =
      Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℤ) ((0 : ℤ) • S) 0
        (1 : Matrix (Fin n) (Fin n) ℤ)
    rw [zero_smul, Matrix.fromBlocks_one]
  | succ k ih =>
    rw [zpow_add, zpow_one, ih, upperSymSp_mul]
    apply Subtype.ext
    change Matrix.fromBlocks 1 (k • S + S) 0 1 = Matrix.fromBlocks 1 ((k + 1) • S) 0 1
    rw [add_smul, one_smul]
  | pred k ih =>
    rw [zpow_sub, zpow_one, ih, upperSymSp_inv, upperSymSp_mul]
    apply Subtype.ext
    simp only [upperSymSp]
    congr 1
    rw [sub_smul, one_smul, sub_eq_add_neg]

private lemma upperSymSp_commute {n : ℕ} {S₁ S₂ : Matrix (Fin n) (Fin n) ℤ}
    (h₁ : S₁ᵀ = S₁) (h₂ : S₂ᵀ = S₂) :
    Commute (upperSymSp h₁) (upperSymSp h₂) := by
  change upperSymSp h₁ * upperSymSp h₂ = upperSymSp h₂ * upperSymSp h₁
  rw [upperSymSp_mul, upperSymSp_mul]
  apply Subtype.ext
  change Matrix.fromBlocks 1 (S₁ + S₂) 0 1 = Matrix.fromBlocks 1 (S₂ + S₁) 0 1
  rw [add_comm]

private lemma lowerSymSp_mul {n : ℕ} {S₁ S₂ : Matrix (Fin n) (Fin n) ℤ}
    (h₁ : S₁ᵀ = S₁) (h₂ : S₂ᵀ = S₂) :
    lowerSymSp h₁ * lowerSymSp h₂ =
      lowerSymSp (S := S₁ + S₂) (by rw [Matrix.transpose_add, h₁, h₂]) := by
  apply Subtype.ext
  change Matrix.fromBlocks 1 0 S₁ 1 * Matrix.fromBlocks 1 0 S₂ 1 =
    Matrix.fromBlocks 1 0 (S₁ + S₂) 1
  rw [Matrix.fromBlocks_multiply]
  simp [add_comm]

private lemma lowerSymSp_inv {n : ℕ} {S : Matrix (Fin n) (Fin n) ℤ} (hS : Sᵀ = S) :
    (lowerSymSp hS)⁻¹ = lowerSymSp (S := -S) (by rw [Matrix.transpose_neg, hS]) := by
  apply inv_eq_of_mul_eq_one_right
  rw [lowerSymSp_mul]
  apply Subtype.ext
  change Matrix.fromBlocks 1 0 (S + -S) 1 = 1
  rw [add_neg_cancel, Matrix.fromBlocks_one]

private lemma lowerSymSp_zpow {n : ℕ} {S : Matrix (Fin n) (Fin n) ℤ} (hS : Sᵀ = S) (m : ℤ) :
    (lowerSymSp hS) ^ m = lowerSymSp (S := m • S) (by rw [Matrix.transpose_smul, hS]) := by
  induction m using Int.induction_on with
  | zero =>
    rw [zpow_zero]
    apply Subtype.ext
    change (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ) =
      Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℤ) 0 ((0 : ℤ) • S)
        (1 : Matrix (Fin n) (Fin n) ℤ)
    rw [zero_smul, Matrix.fromBlocks_one]
  | succ k ih =>
    rw [zpow_add, zpow_one, ih, lowerSymSp_mul]
    apply Subtype.ext
    change Matrix.fromBlocks 1 0 (k • S + S) 1 = Matrix.fromBlocks 1 0 ((k + 1) • S) 1
    rw [add_smul, one_smul]
  | pred k ih =>
    rw [zpow_sub, zpow_one, ih, lowerSymSp_inv, lowerSymSp_mul]
    apply Subtype.ext
    simp only [lowerSymSp]
    congr 1
    rw [sub_smul, one_smul, sub_eq_add_neg]

private lemma lowerSymSp_commute {n : ℕ} {S₁ S₂ : Matrix (Fin n) (Fin n) ℤ}
    (h₁ : S₁ᵀ = S₁) (h₂ : S₂ᵀ = S₂) :
    Commute (lowerSymSp h₁) (lowerSymSp h₂) := by
  change lowerSymSp h₁ * lowerSymSp h₂ = lowerSymSp h₂ * lowerSymSp h₁
  rw [lowerSymSp_mul, lowerSymSp_mul]
  apply Subtype.ext
  change Matrix.fromBlocks 1 0 (S₁ + S₂) 1 = Matrix.fromBlocks 1 0 (S₂ + S₁) 1
  rw [add_comm]

private lemma diagTransSp_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    diagTransSp hij 0 = 1 := by
  apply Subtype.ext
  change Matrix.fromBlocks (1 + singleMat i j 0) 0 0 (1 - singleMat j i 0) = 1
  simp [singleMat_zero, Matrix.fromBlocks_one]

private lemma diagTransSp_mul {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a b : ℤ) :
    diagTransSp hij a * diagTransSp hij b = diagTransSp hij (a + b) := by
  apply Subtype.ext
  change Matrix.fromBlocks (1 + singleMat i j a) 0 0 (1 - singleMat j i a) *
      Matrix.fromBlocks (1 + singleMat i j b) 0 0 (1 - singleMat j i b) =
    Matrix.fromBlocks (1 + singleMat i j (a + b)) 0 0 (1 - singleMat j i (a + b))
  rw [Matrix.fromBlocks_multiply]
  simp [one_add_singleMat_mul_one_add hij a b, one_sub_singleMat_mul_one_sub hij.symm a b]

private lemma diagTransSp_inv {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a : ℤ) :
    (diagTransSp hij a)⁻¹ = diagTransSp hij (-a) := by
  apply inv_eq_of_mul_eq_one_right
  rw [diagTransSp_mul, add_neg_cancel, diagTransSp_zero]

private lemma diagTransSp_zpow {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a m : ℤ) :
    (diagTransSp hij a) ^ m = diagTransSp hij (m * a) := by
  induction m using Int.induction_on with
  | zero => simp [diagTransSp_zero]
  | succ k ih =>
    rw [zpow_add, zpow_one, ih, diagTransSp_mul]
    congr 1; ring
  | pred k ih =>
    rw [zpow_sub, zpow_one, ih, diagTransSp_inv, diagTransSp_mul]
    congr 1; ring

private lemma mem_spGamma_of_fromBlocks {n N : ℕ} {A B C D : Matrix (Fin n) (Fin n) ℤ}
    (hM : Matrix.fromBlocks A B C D ∈ Matrix.symplecticGroup (Fin n) ℤ)
    (hA : A.map (Int.castRingHom (ZMod N)) = 1)
    (hB : B.map (Int.castRingHom (ZMod N)) = 0)
    (hC : C.map (Int.castRingHom (ZMod N)) = 0)
    (hD : D.map (Int.castRingHom (ZMod N)) = 1) :
    (⟨Matrix.fromBlocks A B C D, hM⟩ : Matrix.symplecticGroup (Fin n) ℤ) ∈ SpGamma n N := by
  change spModNHom n N ⟨Matrix.fromBlocks A B C D, hM⟩ = 1
  apply Subtype.ext
  change (Matrix.fromBlocks A B C D).map (Int.castRingHom (ZMod N)) = 1
  rw [Matrix.fromBlocks_map, hA, hB, hC, hD, Matrix.fromBlocks_one]

/-! ### The eight `B₂` octagon generators in `Sp_{2n}(ℤ)` (`n ≥ 2`) -/

/-- The eight signed `B₂` root transvections in `Sp_{2n}(ℤ)` (`n ≥ 2`) at level `N : ℤ`, with
uniform sign vector `(+1, +1, +1, +1, -1, -1, -1, -1)`. -/
def spOctGen {n : ℕ} (hn : 2 ≤ n) (N : ℤ) (i : ZMod 8) :
    Matrix.symplecticGroup (Fin n) ℤ :=
  let f0 : Fin n := ⟨0, by omega⟩
  let f1 : Fin n := ⟨1, by omega⟩
  have h01 : f0 ≠ f1 := by simp [f0, f1, Fin.ext_iff]
  match i with
  | 0 => upperSymSp (singleMat_transpose f0 f0 N)
  | 1 => upperSymSp (symOffMat_transpose f0 f1 N)
  | 2 => upperSymSp (singleMat_transpose f1 f1 N)
  | 3 => diagTransSp h01.symm N
  | 4 => lowerSymSp (singleMat_transpose f0 f0 (-N))
  | 5 => lowerSymSp (symOffMat_transpose f0 f1 (-N))
  | 6 => lowerSymSp (singleMat_transpose f1 f1 (-N))
  | 7 => diagTransSp h01 (-N)

private lemma spOctGen_zpow {n : ℕ} (hn : 2 ≤ n) (N m : ℤ) (i : ZMod 8) :
    (spOctGen hn N i) ^ m = spOctGen hn (m * N) i := by
  let f0 : Fin n := ⟨0, by omega⟩
  let f1 : Fin n := ⟨1, by omega⟩
  have h01 : f0 ≠ f1 := by simp [f0, f1, Fin.ext_iff]
  fin_cases i
  · change (upperSymSp (singleMat_transpose f0 f0 N)) ^ m =
      upperSymSp (singleMat_transpose f0 f0 (m * N))
    rw [upperSymSp_zpow]; apply Subtype.ext
    change Matrix.fromBlocks 1 (m • singleMat f0 f0 N) 0 1 =
      Matrix.fromBlocks 1 (singleMat f0 f0 (m * N)) 0 1
    rw [singleMat_smul]
  · change (upperSymSp (symOffMat_transpose f0 f1 N)) ^ m =
      upperSymSp (symOffMat_transpose f0 f1 (m * N))
    rw [upperSymSp_zpow]; apply Subtype.ext
    change Matrix.fromBlocks 1 (m • symOffMat f0 f1 N) 0 1 =
      Matrix.fromBlocks 1 (symOffMat f0 f1 (m * N)) 0 1
    rw [symOffMat_smul]
  · change (upperSymSp (singleMat_transpose f1 f1 N)) ^ m =
      upperSymSp (singleMat_transpose f1 f1 (m * N))
    rw [upperSymSp_zpow]; apply Subtype.ext
    change Matrix.fromBlocks 1 (m • singleMat f1 f1 N) 0 1 =
      Matrix.fromBlocks 1 (singleMat f1 f1 (m * N)) 0 1
    rw [singleMat_smul]
  · change (diagTransSp h01.symm N) ^ m = diagTransSp h01.symm (m * N)
    exact diagTransSp_zpow h01.symm N m
  · change (lowerSymSp (singleMat_transpose f0 f0 (-N))) ^ m =
      lowerSymSp (singleMat_transpose f0 f0 (-(m * N)))
    rw [lowerSymSp_zpow]; apply Subtype.ext
    change Matrix.fromBlocks 1 0 (m • singleMat f0 f0 (-N)) 1 =
      Matrix.fromBlocks 1 0 (singleMat f0 f0 (-(m * N))) 1
    rw [singleMat_smul, mul_neg]
  · change (lowerSymSp (symOffMat_transpose f0 f1 (-N))) ^ m =
      lowerSymSp (symOffMat_transpose f0 f1 (-(m * N)))
    rw [lowerSymSp_zpow]; apply Subtype.ext
    change Matrix.fromBlocks 1 0 (m • symOffMat f0 f1 (-N)) 1 =
      Matrix.fromBlocks 1 0 (symOffMat f0 f1 (-(m * N))) 1
    rw [symOffMat_smul, mul_neg]
  · change (lowerSymSp (singleMat_transpose f1 f1 (-N))) ^ m =
      lowerSymSp (singleMat_transpose f1 f1 (-(m * N)))
    rw [lowerSymSp_zpow]; apply Subtype.ext
    change Matrix.fromBlocks 1 0 (m • singleMat f1 f1 (-N)) 1 =
      Matrix.fromBlocks 1 0 (singleMat f1 f1 (-(m * N))) 1
    rw [singleMat_smul, mul_neg]
  · change (diagTransSp h01 (-N)) ^ m = diagTransSp h01 (-(m * N))
    rw [diagTransSp_zpow, mul_neg]

private lemma spOctGen_pow {n : ℕ} (hn : 2 ≤ n) (N : ℤ) (k : ℕ) (i : ZMod 8) :
    (spOctGen hn N i) ^ k = spOctGen hn ((k : ℤ) * N) i := by
  simpa using spOctGen_zpow hn N (k : ℤ) i

/-- Every generator `spOctGen hn N i` has infinite order whenever `N ≠ 0`. -/
lemma spOctGen_inf_order {n : ℕ} (hn : 2 ≤ n) {N : ℤ} (hN : N ≠ 0) :
    ∀ i : ZMod 8, ∀ m : ℤ, m ≠ 0 → (spOctGen hn N i) ^ m ≠ 1 := by
  let f0 : Fin n := ⟨0, by omega⟩
  let f1 : Fin n := ⟨1, by omega⟩
  have h01 : f0 ≠ f1 := by simp [f0, f1, Fin.ext_iff]
  have h10 : f1 ≠ f0 := h01.symm
  intro i m hm
  rw [spOctGen_zpow]
  have hmN : m * N ≠ 0 := mul_ne_zero hm hN
  intro heq
  have hval := congrArg Subtype.val heq
  fin_cases i
  · have h := congrFun (congrFun hval (Sum.inl f0)) (Sum.inr f0)
    have h0 : m * N = 0 := by
      simpa [f0, spOctGen, upperSymSp, singleMat_apply] using h
    exact hmN h0
  · have h := congrFun (congrFun hval (Sum.inl f0)) (Sum.inr f1)
    have h0 : m * N = 0 := by
      simpa [f0, f1, spOctGen, upperSymSp, symOffMat, singleMat_apply] using h
    exact hmN h0
  · have h := congrFun (congrFun hval (Sum.inl f1)) (Sum.inr f1)
    have h0 : m * N = 0 := by
      simpa [f1, spOctGen, upperSymSp, singleMat_apply] using h
    exact hmN h0
  · have h := congrFun (congrFun hval (Sum.inl f1)) (Sum.inl f0)
    have h0 : m * N = 0 := by
      simpa [f0, f1, spOctGen, diagTransSp, singleMat_apply] using h
    exact hmN h0
  · have h := congrFun (congrFun hval (Sum.inr f0)) (Sum.inl f0)
    have h0 : -(m * N) = 0 := by
      simpa [f0, spOctGen, lowerSymSp, singleMat_apply] using h
    exact hmN (neg_eq_zero.mp h0)
  · have h := congrFun (congrFun hval (Sum.inr f0)) (Sum.inl f1)
    have h0 : -(m * N) = 0 := by
      simpa [f0, f1, spOctGen, lowerSymSp, symOffMat, singleMat_apply] using h
    exact hmN (neg_eq_zero.mp h0)
  · have h := congrFun (congrFun hval (Sum.inr f1)) (Sum.inl f1)
    have h0 : -(m * N) = 0 := by
      simpa [f1, spOctGen, lowerSymSp, singleMat_apply] using h
    exact hmN (neg_eq_zero.mp h0)
  · have h := congrFun (congrFun hval (Sum.inl f0)) (Sum.inl f1)
    have h0 : -(m * N) = 0 := by
      simpa [f0, f1, spOctGen, diagTransSp, singleMat_apply] using h
    exact hmN (neg_eq_zero.mp h0)

/-- The eight symplectic root transvections `spOctGen hn N` satisfy all twenty `B₂` octagon
relations with uniform parameters `α = N`, `β = N²`, and `γ = 2N` (for any `N ≠ 0`). -/
lemma spOctGen_isB2Octagon {n : ℕ} (hn : 2 ≤ n) {N : ℤ} (hN : N ≠ 0) :
    IsB2Octagon (spOctGen hn N) (fun _ => N) (fun _ => N ^ 2) (fun _ => 2 * N) := by
  let f0 : Fin n := ⟨0, by omega⟩
  let f1 : Fin n := ⟨1, by omega⟩
  have h01 : f0 ≠ f1 := by simp [f0, f1, Fin.ext_iff]
  have h10 : f1 ≠ f0 := h01.symm
  -- Helper lemmas for block-matrix conjugations and commutations.
  have hmul_zero_01 : ∀ a b : ℤ, singleMat f0 f0 a * singleMat f1 f1 b = 0 := fun a b =>
    singleMat_mul_eq_zero h01 a b
  have hmul_zero_10 : ∀ a b : ℤ, singleMat f1 f1 a * singleMat f0 f0 b = 0 := fun a b =>
    singleMat_mul_eq_zero h10 a b
  refine ⟨?_, ?_, ?_, ?_, fun _ => by ring, fun _ => hN,
    fun _ => mul_ne_zero (by norm_num) hN, ⟨0, ?_⟩⟩
  · -- Adjacent commutations `comm_adj`.
    intro i
    fin_cases i
    · exact upperSymSp_commute (singleMat_transpose f0 f0 N) (symOffMat_transpose f0 f1 N)
    · exact upperSymSp_commute (symOffMat_transpose f0 f1 N) (singleMat_transpose f1 f1 N)
    · -- `[s 2, s 3] = 1`
      change upperSymSp (singleMat_transpose f1 f1 N) * diagTransSp h10 N =
        diagTransSp h10 N * upperSymSp (singleMat_transpose f1 f1 N)
      apply Subtype.ext
      change Matrix.fromBlocks 1 (singleMat f1 f1 N) 0 1 *
          Matrix.fromBlocks (1 + singleMat f1 f0 N) 0 0 (1 - singleMat f0 f1 N) =
        Matrix.fromBlocks (1 + singleMat f1 f0 N) 0 0 (1 - singleMat f0 f1 N) *
          Matrix.fromBlocks 1 (singleMat f1 f1 N) 0 1
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp [mul_sub, add_mul, singleMat_mul_eq_zero h10, singleMat_mul_eq_zero h01]
    · -- `[s 3, s 4] = 1`
      change diagTransSp h10 N * lowerSymSp (singleMat_transpose f0 f0 (-N)) =
        lowerSymSp (singleMat_transpose f0 f0 (-N)) * diagTransSp h10 N
      apply Subtype.ext
      change Matrix.fromBlocks (1 + singleMat f1 f0 N) 0 0 (1 - singleMat f0 f1 N) *
          Matrix.fromBlocks 1 0 (singleMat f0 f0 (-N)) 1 =
        Matrix.fromBlocks 1 0 (singleMat f0 f0 (-N)) 1 *
          Matrix.fromBlocks (1 + singleMat f1 f0 N) 0 0 (1 - singleMat f0 f1 N)
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp [sub_mul, mul_add, singleMat_mul_eq_zero h10, singleMat_mul_eq_zero h01]
    · exact lowerSymSp_commute (singleMat_transpose f0 f0 (-N)) (symOffMat_transpose f0 f1 (-N))
    · exact lowerSymSp_commute (symOffMat_transpose f0 f1 (-N)) (singleMat_transpose f1 f1 (-N))
    · -- `[s 6, s 7] = 1`
      change lowerSymSp (singleMat_transpose f1 f1 (-N)) * diagTransSp h01 (-N) =
        diagTransSp h01 (-N) * lowerSymSp (singleMat_transpose f1 f1 (-N))
      apply Subtype.ext
      change Matrix.fromBlocks 1 0 (singleMat f1 f1 (-N)) 1 *
          Matrix.fromBlocks (1 + singleMat f0 f1 (-N)) 0 0 (1 - singleMat f1 f0 (-N)) =
        Matrix.fromBlocks (1 + singleMat f0 f1 (-N)) 0 0 (1 - singleMat f1 f0 (-N)) *
          Matrix.fromBlocks 1 0 (singleMat f1 f1 (-N)) 1
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp [sub_mul, mul_add, singleMat_mul_eq_zero h10, singleMat_mul_eq_zero h01]
    · -- `[s 7, s 0] = 1`
      change diagTransSp h01 (-N) * upperSymSp (singleMat_transpose f0 f0 N) =
        upperSymSp (singleMat_transpose f0 f0 N) * diagTransSp h01 (-N)
      apply Subtype.ext
      change Matrix.fromBlocks (1 + singleMat f0 f1 (-N)) 0 0 (1 - singleMat f1 f0 (-N)) *
          Matrix.fromBlocks 1 (singleMat f0 f0 N) 0 1 =
        Matrix.fromBlocks 1 (singleMat f0 f0 N) 0 1 *
          Matrix.fromBlocks (1 + singleMat f0 f1 (-N)) 0 0 (1 - singleMat f1 f0 (-N))
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp [mul_sub, add_mul, singleMat_mul_eq_zero h10, singleMat_mul_eq_zero h01]
  · -- Orthogonal long-root commutations `comm_long`.
    intro j
    fin_cases j
    · exact upperSymSp_commute (singleMat_transpose f0 f0 N) (singleMat_transpose f1 f1 N)
    · -- `[s 2, s 4] = 1`
      change upperSymSp (singleMat_transpose f1 f1 N) *
          lowerSymSp (singleMat_transpose f0 f0 (-N)) =
        lowerSymSp (singleMat_transpose f0 f0 (-N)) * upperSymSp (singleMat_transpose f1 f1 N)
      apply Subtype.ext
      change Matrix.fromBlocks 1 (singleMat f1 f1 N) 0 1 *
          Matrix.fromBlocks 1 0 (singleMat f0 f0 (-N)) 1 =
        Matrix.fromBlocks 1 0 (singleMat f0 f0 (-N)) 1 *
          Matrix.fromBlocks 1 (singleMat f1 f1 N) 0 1
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp [hmul_zero_01, hmul_zero_10]
    · exact lowerSymSp_commute (singleMat_transpose f0 f0 (-N)) (singleMat_transpose f1 f1 (-N))
    · -- `[s 6, s 0] = 1`
      change lowerSymSp (singleMat_transpose f1 f1 (-N)) *
          upperSymSp (singleMat_transpose f0 f0 N) =
        upperSymSp (singleMat_transpose f0 f0 N) * lowerSymSp (singleMat_transpose f1 f1 (-N))
      apply Subtype.ext
      change Matrix.fromBlocks 1 0 (singleMat f1 f1 (-N)) 1 *
          Matrix.fromBlocks 1 (singleMat f0 f0 N) 0 1 =
        Matrix.fromBlocks 1 (singleMat f0 f0 N) 0 1 *
          Matrix.fromBlocks 1 0 (singleMat f1 f1 (-N)) 1
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp [hmul_zero_01, hmul_zero_10]
  · -- Step-2 Heisenberg conjugations `conj_short`.
    intro j
    fin_cases j
    · -- `j = 0`: `s 3 * s 1 * (s 3)⁻¹ = s 1 * s 2 ^ (2 * N)`
      change diagTransSp h10 N * upperSymSp (symOffMat_transpose f0 f1 N) *
          (diagTransSp h10 N)⁻¹ =
        upperSymSp (symOffMat_transpose f0 f1 N) *
          (upperSymSp (singleMat_transpose f1 f1 N)) ^ (2 * N)
      rw [diagTransSp_inv, upperSymSp_zpow, upperSymSp_mul]
      apply Subtype.ext
      change Matrix.fromBlocks (1 + singleMat f1 f0 N) 0 0 (1 - singleMat f0 f1 N) *
          Matrix.fromBlocks 1 (symOffMat f0 f1 N) 0 1 *
          Matrix.fromBlocks (1 + singleMat f1 f0 (-N)) 0 0 (1 - singleMat f0 f1 (-N)) =
        Matrix.fromBlocks 1 (symOffMat f0 f1 N + (2 * N) • singleMat f1 f1 N) 0 1
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
        Matrix.mul_one, singleMat_smul]
      congr 1
      · rw [one_add_singleMat_mul_one_add h10 N (-N), add_neg_cancel, singleMat_zero, add_zero]
      · simp only [symOffMat, add_mul, mul_add, mul_sub, Matrix.one_mul, Matrix.mul_one,
          singleMat_mul_chain, singleMat_mul_eq_zero h01, singleMat_mul_eq_zero h10,
          Matrix.zero_mul]
        ext r c
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, singleMat_apply]
        split_ifs <;> ring
      · rw [one_sub_singleMat_mul_one_sub h01 N (-N), add_neg_cancel, singleMat_zero, sub_zero]
    · -- `j = 1`: `s 5 * s 3 * (s 5)⁻¹ = s 3 * s 4 ^ (2 * N)`
      change lowerSymSp (symOffMat_transpose f0 f1 (-N)) * diagTransSp h10 N *
          (lowerSymSp (symOffMat_transpose f0 f1 (-N)))⁻¹ =
        diagTransSp h10 N * (lowerSymSp (singleMat_transpose f0 f0 (-N))) ^ (2 * N)
      rw [lowerSymSp_inv, lowerSymSp_zpow]
      apply Subtype.ext
      change Matrix.fromBlocks 1 0 (symOffMat f0 f1 (-N)) 1 *
          Matrix.fromBlocks (1 + singleMat f1 f0 N) 0 0 (1 - singleMat f0 f1 N) *
          Matrix.fromBlocks 1 0 (-symOffMat f0 f1 (-N)) 1 =
        Matrix.fromBlocks (1 + singleMat f1 f0 N) 0 0 (1 - singleMat f0 f1 N) *
          Matrix.fromBlocks 1 0 ((2 * N) • singleMat f0 f0 (-N)) 1
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul,
        Matrix.mul_one, singleMat_smul]
      congr 1
      simp only [symOffMat, neg_add, add_mul, mul_add, sub_mul, Matrix.one_mul, Matrix.mul_one,
        singleMat_neg, singleMat_mul_chain, singleMat_mul_eq_zero h01, singleMat_mul_eq_zero h10]
      ext r c
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, singleMat_apply]
      split_ifs <;> ring
    · -- `j = 2`: `s 7 * s 5 * (s 7)⁻¹ = s 5 * s 6 ^ (2 * N)`
      change diagTransSp h01 (-N) * lowerSymSp (symOffMat_transpose f0 f1 (-N)) *
          (diagTransSp h01 (-N))⁻¹ =
        lowerSymSp (symOffMat_transpose f0 f1 (-N)) *
          (lowerSymSp (singleMat_transpose f1 f1 (-N))) ^ (2 * N)
      rw [diagTransSp_inv, lowerSymSp_zpow, lowerSymSp_mul]
      apply Subtype.ext
      change Matrix.fromBlocks (1 + singleMat f0 f1 (-N)) 0 0 (1 - singleMat f1 f0 (-N)) *
          Matrix.fromBlocks 1 0 (symOffMat f0 f1 (-N)) 1 *
          Matrix.fromBlocks (1 + singleMat f0 f1 (- -N)) 0 0 (1 - singleMat f1 f0 (- -N)) =
        Matrix.fromBlocks 1 0 (symOffMat f0 f1 (-N) + (2 * N) • singleMat f1 f1 (-N)) 1
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
        Matrix.mul_one, singleMat_smul, neg_neg]
      congr 1
      · rw [one_add_singleMat_mul_one_add h01 (-N) N, neg_add_cancel, singleMat_zero, add_zero]
      · simp only [symOffMat, add_mul, mul_add, sub_mul, Matrix.one_mul, Matrix.mul_one,
          singleMat_mul_chain, singleMat_mul_eq_zero h01, singleMat_mul_eq_zero h10,
          Matrix.zero_mul]
        ext r c
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, singleMat_apply]
        split_ifs <;> ring
      · rw [one_sub_singleMat_mul_one_sub h10 (-N) N, neg_add_cancel, singleMat_zero, sub_zero]
    · -- `j = 3`: `s 1 * s 7 * (s 1)⁻¹ = s 7 * s 0 ^ (2 * N)`
      change upperSymSp (symOffMat_transpose f0 f1 N) * diagTransSp h01 (-N) *
          (upperSymSp (symOffMat_transpose f0 f1 N))⁻¹ =
        diagTransSp h01 (-N) * (upperSymSp (singleMat_transpose f0 f0 N)) ^ (2 * N)
      rw [upperSymSp_inv, upperSymSp_zpow]
      apply Subtype.ext
      change Matrix.fromBlocks 1 (symOffMat f0 f1 N) 0 1 *
          Matrix.fromBlocks (1 + singleMat f0 f1 (-N)) 0 0 (1 - singleMat f1 f0 (-N)) *
          Matrix.fromBlocks 1 (-symOffMat f0 f1 N) 0 1 =
        Matrix.fromBlocks (1 + singleMat f0 f1 (-N)) 0 0 (1 - singleMat f1 f0 (-N)) *
          Matrix.fromBlocks 1 ((2 * N) • singleMat f0 f0 N) 0 1
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul,
        Matrix.mul_one, singleMat_smul]
      congr 1
      simp only [symOffMat, neg_add, add_mul, mul_add, mul_sub, Matrix.one_mul, Matrix.mul_one,
        singleMat_neg, singleMat_mul_chain, singleMat_mul_eq_zero h01, singleMat_mul_eq_zero h10]
      ext r c
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, singleMat_apply]
      split_ifs <;> ring
  · -- Step-3 Borel conjugations `conj_long`.
    intro j
    fin_cases j
    · -- `j = 0`: `s 3 * s 0 * (s 3)⁻¹ = s 0 * s 1 ^ N * s 2 ^ (N ^ 2)`
      change diagTransSp h10 N * upperSymSp (singleMat_transpose f0 f0 N) *
          (diagTransSp h10 N)⁻¹ =
        upperSymSp (singleMat_transpose f0 f0 N) *
          (upperSymSp (symOffMat_transpose f0 f1 N)) ^ N *
          (upperSymSp (singleMat_transpose f1 f1 N)) ^ (N ^ 2)
      rw [diagTransSp_inv, upperSymSp_zpow, upperSymSp_zpow, upperSymSp_mul, upperSymSp_mul]
      apply Subtype.ext
      change Matrix.fromBlocks (1 + singleMat f1 f0 N) 0 0 (1 - singleMat f0 f1 N) *
          Matrix.fromBlocks 1 (singleMat f0 f0 N) 0 1 *
          Matrix.fromBlocks (1 + singleMat f1 f0 (-N)) 0 0 (1 - singleMat f0 f1 (-N)) =
        Matrix.fromBlocks 1
          (singleMat f0 f0 N + N • symOffMat f0 f1 N + (N ^ 2) • singleMat f1 f1 N) 0 1
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
        Matrix.mul_one, symOffMat_smul, singleMat_smul]
      congr 1
      · rw [one_add_singleMat_mul_one_add h10 N (-N), add_neg_cancel, singleMat_zero, add_zero]
      · simp only [symOffMat, add_mul, mul_sub, Matrix.one_mul, Matrix.mul_one,
          singleMat_mul_chain]
        ext r c
        simp only [Matrix.add_apply, Matrix.sub_apply, singleMat_apply]
        split_ifs <;> ring
      · rw [one_sub_singleMat_mul_one_sub h01 N (-N), add_neg_cancel, singleMat_zero, sub_zero]
    · -- `j = 1`: `s 5 * s 2 * (s 5)⁻¹ = s 2 * s 3 ^ N * s 4 ^ (N ^ 2)`
      change lowerSymSp (symOffMat_transpose f0 f1 (-N)) *
          upperSymSp (singleMat_transpose f1 f1 N) *
          (lowerSymSp (symOffMat_transpose f0 f1 (-N)))⁻¹ =
        upperSymSp (singleMat_transpose f1 f1 N) *
          (diagTransSp h10 N) ^ N *
          (lowerSymSp (singleMat_transpose f0 f0 (-N))) ^ (N ^ 2)
      rw [lowerSymSp_inv, diagTransSp_zpow, lowerSymSp_zpow]
      apply Subtype.ext
      change Matrix.fromBlocks 1 0 (symOffMat f0 f1 (-N)) 1 *
          Matrix.fromBlocks 1 (singleMat f1 f1 N) 0 1 *
          Matrix.fromBlocks 1 0 (-symOffMat f0 f1 (-N)) 1 =
        Matrix.fromBlocks 1 (singleMat f1 f1 N) 0 1 *
          Matrix.fromBlocks (1 + singleMat f1 f0 (N * N)) 0 0 (1 - singleMat f0 f1 (N * N)) *
          Matrix.fromBlocks 1 0 ((N ^ 2) • singleMat f0 f0 (-N)) 1
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul,
        Matrix.mul_one, singleMat_smul]
      congr 1
      · simp only [symOffMat, neg_add, mul_add, mul_sub, Matrix.mul_one, singleMat_neg,
          singleMat_mul_chain, singleMat_mul_eq_zero h10, sub_zero]
        ext r c
        simp only [Matrix.add_apply, Matrix.one_apply, Matrix.zero_apply,
          singleMat_apply]
        split_ifs <;> ring
      · simp only [mul_sub, Matrix.mul_one, singleMat_mul_eq_zero h10, sub_zero]
      · simp only [symOffMat, neg_add, mul_add, add_mul, sub_mul, Matrix.one_mul,
          singleMat_neg, singleMat_mul_chain, singleMat_mul_eq_zero h01, singleMat_mul_eq_zero h10,
          Matrix.zero_mul]
        ext r c
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, singleMat_apply]
        split_ifs <;> ring
      · simp only [symOffMat, add_mul, singleMat_mul_chain, singleMat_mul_eq_zero h01]
        ext r c
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.zero_apply,
          singleMat_apply]
        split_ifs <;> ring
    · -- `j = 2`: `s 7 * s 4 * (s 7)⁻¹ = s 4 * s 5 ^ N * s 6 ^ (N ^ 2)`
      change diagTransSp h01 (-N) * lowerSymSp (singleMat_transpose f0 f0 (-N)) *
          (diagTransSp h01 (-N))⁻¹ =
        lowerSymSp (singleMat_transpose f0 f0 (-N)) *
          (lowerSymSp (symOffMat_transpose f0 f1 (-N))) ^ N *
          (lowerSymSp (singleMat_transpose f1 f1 (-N))) ^ (N ^ 2)
      rw [diagTransSp_inv, lowerSymSp_zpow, lowerSymSp_zpow, lowerSymSp_mul, lowerSymSp_mul]
      apply Subtype.ext
      change Matrix.fromBlocks (1 + singleMat f0 f1 (-N)) 0 0 (1 - singleMat f1 f0 (-N)) *
          Matrix.fromBlocks 1 0 (singleMat f0 f0 (-N)) 1 *
          Matrix.fromBlocks (1 + singleMat f0 f1 (- -N)) 0 0 (1 - singleMat f1 f0 (- -N)) =
        Matrix.fromBlocks 1 0
          (singleMat f0 f0 (-N) + N • symOffMat f0 f1 (-N) + (N ^ 2) • singleMat f1 f1 (-N)) 1
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
        Matrix.mul_one, symOffMat_smul, singleMat_smul, neg_neg]
      congr 1
      · rw [one_add_singleMat_mul_one_add h01 (-N) N, neg_add_cancel, singleMat_zero, add_zero]
      · simp only [symOffMat, mul_add, sub_mul, Matrix.one_mul, Matrix.mul_one,
          singleMat_mul_chain]
        ext r c
        simp only [Matrix.add_apply, Matrix.sub_apply, singleMat_apply]
        split_ifs <;> ring
      · rw [one_sub_singleMat_mul_one_sub h10 (-N) N, neg_add_cancel, singleMat_zero, sub_zero]
    · -- `j = 3`: `s 1 * s 6 * (s 1)⁻¹ = s 6 * s 7 ^ N * s 0 ^ (N ^ 2)`
      change upperSymSp (symOffMat_transpose f0 f1 N) *
          lowerSymSp (singleMat_transpose f1 f1 (-N)) *
          (upperSymSp (symOffMat_transpose f0 f1 N))⁻¹ =
        lowerSymSp (singleMat_transpose f1 f1 (-N)) *
          (diagTransSp h01 (-N)) ^ N *
          (upperSymSp (singleMat_transpose f0 f0 N)) ^ (N ^ 2)
      rw [upperSymSp_inv, diagTransSp_zpow, upperSymSp_zpow]
      apply Subtype.ext
      change Matrix.fromBlocks 1 (symOffMat f0 f1 N) 0 1 *
          Matrix.fromBlocks 1 0 (singleMat f1 f1 (-N)) 1 *
          Matrix.fromBlocks 1 (-symOffMat f0 f1 N) 0 1 =
        Matrix.fromBlocks 1 0 (singleMat f1 f1 (-N)) 1 *
          Matrix.fromBlocks (1 + singleMat f0 f1 (N * (-N))) 0 0 (1 - singleMat f1 f0 (N * (-N))) *
          Matrix.fromBlocks 1 ((N ^ 2) • singleMat f0 f0 N) 0 1
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul,
        Matrix.mul_one, singleMat_smul]
      congr 1
      · simp only [symOffMat, add_mul, singleMat_mul_chain, singleMat_mul_eq_zero h01, add_zero]
      · simp only [symOffMat, neg_add, mul_add, add_mul, Matrix.one_mul, singleMat_neg,
          singleMat_mul_chain, singleMat_mul_eq_zero h01, singleMat_mul_eq_zero h10,
          Matrix.zero_mul]
        ext r c
        simp only [Matrix.add_apply, Matrix.zero_apply, singleMat_apply]
        split_ifs <;> ring
      · simp only [mul_add, Matrix.mul_one, singleMat_mul_eq_zero h10, add_zero]
      · simp only [symOffMat, neg_add, mul_add, Matrix.mul_one, singleMat_neg, singleMat_mul_chain,
          singleMat_mul_eq_zero h10, add_zero]
        ext r c
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.zero_apply,
          singleMat_apply]
        split_ifs <;> ring
  · -- Nontriviality of `spOctGen hn N 0`.
    have h1 := spOctGen_inf_order hn hN 0 1 one_ne_zero
    simpa using h1

private lemma spOctGen_mem_spGamma {n N : ℕ} (hn : 2 ≤ n) (i : ZMod 8) :
    spOctGen hn (N : ℤ) i ∈ SpGamma n N := by
  let f0 : Fin n := ⟨0, by omega⟩
  let f1 : Fin n := ⟨1, by omega⟩
  have h01 : f0 ≠ f1 := by simp [f0, f1, Fin.ext_iff]
  have hmap_one : (1 : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom (ZMod N)) = 1 := by
    ext r s; by_cases h : r = s <;> simp [Matrix.one_apply, h]
  have hmap_zero : (0 : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom (ZMod N)) = 0 := by
    ext r s; simp
  have hpos : ∀ a b : Fin n,
      (singleMat a b (N : ℤ)).map (Int.castRingHom (ZMod N)) = 0 := fun a b => by
    simpa using singleMat_map_modN (N := N) a b 1
  have hneg : ∀ a b : Fin n,
      (singleMat a b (-(N : ℤ))).map (Int.castRingHom (ZMod N)) = 0 := fun a b => by
    simpa using singleMat_map_modN (N := N) a b (-1)
  have hoff_pos : (symOffMat f0 f1 (N : ℤ)).map (Int.castRingHom (ZMod N)) = 0 := by
    ext r s
    change ((symOffMat f0 f1 (N : ℤ) r s : ℤ) : ZMod N) = 0
    simp only [symOffMat, Matrix.add_apply, singleMat_apply]
    split_ifs <;> simp
  have hoff_neg : (symOffMat f0 f1 (-(N : ℤ))).map (Int.castRingHom (ZMod N)) = 0 := by
    ext r s
    change ((symOffMat f0 f1 (-(N : ℤ)) r s : ℤ) : ZMod N) = 0
    simp only [symOffMat, Matrix.add_apply, singleMat_apply]
    split_ifs <;> simp
  have h1add : ∀ (a b : Fin n) (c : ℤ),
      (singleMat a b c).map (Int.castRingHom (ZMod N)) = 0 →
      (1 + singleMat a b c).map (Int.castRingHom (ZMod N)) = 1 := fun a b c hc => by
    rw [Matrix.map_add _ (map_add _), hmap_one, hc, add_zero]
  have h1sub : ∀ (a b : Fin n) (c : ℤ),
      (singleMat a b c).map (Int.castRingHom (ZMod N)) = 0 →
      (1 - singleMat a b c).map (Int.castRingHom (ZMod N)) = 1 := fun a b c hc => by
    rw [Matrix.map_sub _ (map_sub _), hmap_one, hc, sub_zero]
  fin_cases i
  · exact mem_spGamma_of_fromBlocks _ hmap_one (hpos f0 f0) hmap_zero hmap_one
  · exact mem_spGamma_of_fromBlocks _ hmap_one hoff_pos hmap_zero hmap_one
  · exact mem_spGamma_of_fromBlocks _ hmap_one (hpos f1 f1) hmap_zero hmap_one
  · exact mem_spGamma_of_fromBlocks _
      (h1add f1 f0 _ (hpos f1 f0)) hmap_zero hmap_zero (h1sub f0 f1 _ (hpos f0 f1))
  · exact mem_spGamma_of_fromBlocks _ hmap_one hmap_zero (hneg f0 f0) hmap_one
  · exact mem_spGamma_of_fromBlocks _ hmap_one hmap_zero hoff_neg hmap_one
  · exact mem_spGamma_of_fromBlocks _ hmap_one hmap_zero (hneg f1 f1) hmap_one
  · exact mem_spGamma_of_fromBlocks _
      (h1add f0 f1 _ (hneg f0 f1)) hmap_zero hmap_zero (h1sub f1 f0 _ (hneg f1 f0))

/-! ### Corollaries for `OctagonGroup`, `Sp4OctagonGroup`, `SpGamma`, and finite-index subgroups -/

private lemma presentedGroup_mk_eq_one {α : Type*} {rels : Set (FreeGroup α)}
    {r : FreeGroup α} (hr : r ∈ rels) :
    PresentedGroup.mk rels r = 1 :=
  (QuotientGroup.eq_one_iff r).mpr (Subgroup.subset_normalClosure hr)

/-- Any group receiving a homomorphism from `OctagonGroup α β γ` (with nonzero `α, γ` and
`2 * β = α * γ`) that is nontrivial on at least one generator is not diffuse. -/
theorem octagonGroup_hom_not_diffuse {H : Type*} [Group H]
    {α β γ : ZMod 4 → ℤ} (hzd : ∀ j : ZMod 4, 2 * β j = α j * γ j)
    (hα : ∀ j : ZMod 4, α j ≠ 0) (hγ : ∀ j : ZMod 4, γ j ≠ 0)
    (φ : OctagonGroup α β γ →* H) (hφ : ∃ i : ZMod 8, φ (PresentedGroup.of i) ≠ 1) :
    ¬ Collision.Diffuse H := by
  let s : ZMod 8 → H := fun i => φ (PresentedGroup.of i)
  have hoct : IsB2Octagon s α β γ := by
    refine ⟨?_, ?_, ?_, ?_, hzd, hα, hγ, hφ⟩
    · intro i
      have hrel : FreeGroup.of i * FreeGroup.of (i + 1) * (FreeGroup.of i)⁻¹ *
          (FreeGroup.of (i + 1))⁻¹ ∈ octagonRelators α β γ :=
        Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))
      have h1 := congrArg φ (presentedGroup_mk_eq_one hrel)
      have hcomm : s i * s (i + 1) * (s i)⁻¹ * (s (i + 1))⁻¹ = 1 := by
        simpa only [s, PresentedGroup.of, map_mul, map_inv, map_one] using h1
      change s i * s (i + 1) = s (i + 1) * s i
      calc
        s i * s (i + 1) = (s i * s (i + 1) * (s i)⁻¹ * (s (i + 1))⁻¹) * s (i + 1) * s i := by
          simp [mul_assoc]
        _ = s (i + 1) * s i := by rw [hcomm, one_mul]
    · intro j
      have hrel : FreeGroup.of (longIdx j) * FreeGroup.of (longIdx j + 2) *
          (FreeGroup.of (longIdx j))⁻¹ * (FreeGroup.of (longIdx j + 2))⁻¹ ∈
          octagonRelators α β γ :=
        Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))
      have h1 := congrArg φ (presentedGroup_mk_eq_one hrel)
      have hcomm : s (longIdx j) * s (longIdx j + 2) * (s (longIdx j))⁻¹ *
          (s (longIdx j + 2))⁻¹ = 1 := by
        simpa only [s, PresentedGroup.of, map_mul, map_inv, map_one] using h1
      change s (longIdx j) * s (longIdx j + 2) = s (longIdx j + 2) * s (longIdx j)
      calc
        s (longIdx j) * s (longIdx j + 2)
            = (s (longIdx j) * s (longIdx j + 2) * (s (longIdx j))⁻¹ *
                (s (longIdx j + 2))⁻¹) * s (longIdx j + 2) * s (longIdx j) := by
              simp [mul_assoc]
        _ = s (longIdx j + 2) * s (longIdx j) := by rw [hcomm, one_mul]
    · intro j
      have hrel : FreeGroup.of (longIdx j + 3) * FreeGroup.of (longIdx j + 1) *
          (FreeGroup.of (longIdx j + 3))⁻¹ * (FreeGroup.of (longIdx j + 2)) ^ (-γ j) *
          (FreeGroup.of (longIdx j + 1))⁻¹ ∈ octagonRelators α β γ :=
        Or.inl (Or.inr ⟨j, rfl⟩)
      have h1 := congrArg φ (presentedGroup_mk_eq_one hrel)
      have hprod : s (longIdx j + 3) * s (longIdx j + 1) * (s (longIdx j + 3))⁻¹ *
          s (longIdx j + 2) ^ (-γ j) * (s (longIdx j + 1))⁻¹ = 1 := by
        simpa only [s, PresentedGroup.of, map_mul, map_inv, map_zpow, map_one] using h1
      have hstep : s (longIdx j + 3) * s (longIdx j + 1) * (s (longIdx j + 3))⁻¹ *
          s (longIdx j + 2) ^ (-γ j) = s (longIdx j + 1) :=
        mul_inv_eq_one.mp hprod
      calc
        s (longIdx j + 3) * s (longIdx j + 1) * (s (longIdx j + 3))⁻¹
            = (s (longIdx j + 3) * s (longIdx j + 1) * (s (longIdx j + 3))⁻¹) *
                (s (longIdx j + 2) ^ (-γ j) * s (longIdx j + 2) ^ γ j) := by
              rw [← zpow_add, neg_add_cancel, zpow_zero, mul_one]
        _ = (s (longIdx j + 3) * s (longIdx j + 1) * (s (longIdx j + 3))⁻¹ *
                s (longIdx j + 2) ^ (-γ j)) * s (longIdx j + 2) ^ γ j := by rw [← mul_assoc]
        _ = s (longIdx j + 1) * s (longIdx j + 2) ^ γ j := by rw [hstep]
    · intro j
      have hrel : FreeGroup.of (longIdx j + 3) * FreeGroup.of (longIdx j) *
          (FreeGroup.of (longIdx j + 3))⁻¹ * (FreeGroup.of (longIdx j + 2)) ^ (-β j) *
          (FreeGroup.of (longIdx j + 1)) ^ (-α j) * (FreeGroup.of (longIdx j))⁻¹ ∈
          octagonRelators α β γ :=
        Or.inr ⟨j, rfl⟩
      have h1 := congrArg φ (presentedGroup_mk_eq_one hrel)
      have hprod : s (longIdx j + 3) * s (longIdx j) * (s (longIdx j + 3))⁻¹ *
          s (longIdx j + 2) ^ (-β j) * s (longIdx j + 1) ^ (-α j) * (s (longIdx j))⁻¹ = 1 := by
        simpa only [s, PresentedGroup.of, map_mul, map_inv, map_zpow, map_one] using h1
      have hstep1 : s (longIdx j + 3) * s (longIdx j) * (s (longIdx j + 3))⁻¹ *
          s (longIdx j + 2) ^ (-β j) * s (longIdx j + 1) ^ (-α j) = s (longIdx j) :=
        mul_inv_eq_one.mp hprod
      have hstep2 : s (longIdx j + 3) * s (longIdx j) * (s (longIdx j + 3))⁻¹ *
          s (longIdx j + 2) ^ (-β j) = s (longIdx j) * s (longIdx j + 1) ^ α j := by
        calc
          s (longIdx j + 3) * s (longIdx j) * (s (longIdx j + 3))⁻¹ *
              s (longIdx j + 2) ^ (-β j)
              = (s (longIdx j + 3) * s (longIdx j) * (s (longIdx j + 3))⁻¹ *
                  s (longIdx j + 2) ^ (-β j)) *
                  (s (longIdx j + 1) ^ (-α j) * s (longIdx j + 1) ^ α j) := by
                rw [← zpow_add, neg_add_cancel, zpow_zero, mul_one]
          _ = (s (longIdx j + 3) * s (longIdx j) * (s (longIdx j + 3))⁻¹ *
                  s (longIdx j + 2) ^ (-β j) * s (longIdx j + 1) ^ (-α j)) *
                  s (longIdx j + 1) ^ α j := by rw [← mul_assoc]
          _ = s (longIdx j) * s (longIdx j + 1) ^ α j := by rw [hstep1]
      calc
        s (longIdx j + 3) * s (longIdx j) * (s (longIdx j + 3))⁻¹
            = (s (longIdx j + 3) * s (longIdx j) * (s (longIdx j + 3))⁻¹) *
                (s (longIdx j + 2) ^ (-β j) * s (longIdx j + 2) ^ β j) := by
              rw [← zpow_add, neg_add_cancel, zpow_zero, mul_one]
        _ = (s (longIdx j + 3) * s (longIdx j) * (s (longIdx j + 3))⁻¹ *
                s (longIdx j + 2) ^ (-β j)) * s (longIdx j + 2) ^ β j := by rw [← mul_assoc]
        _ = s (longIdx j) * s (longIdx j + 1) ^ α j * s (longIdx j + 2) ^ β j := by rw [hstep2]
  exact b2Octagon_not_diffuse hoct

/-- Any group containing a copy of the finitely presented twenty-relator group `Sp4OctagonGroup N`
(for any nonzero integer `N`) is not diffuse. -/
theorem sp4OctagonGroup_embed_not_diffuse {H : Type*} [Group H]
    {N : ℤ} (hN : N ≠ 0) (φ : Sp4OctagonGroup N →* H) (hφ : Function.Injective φ) :
    ¬ Collision.Diffuse H := by
  have hoct := spOctGen_isB2Octagon (n := 2) le_rfl hN
  have hof : ∀ x : ZMod 8, FreeGroup.lift (spOctGen (n := 2) le_rfl N) (FreeGroup.of x) =
      spOctGen (n := 2) le_rfl N x := fun x => by simp
  have hrels : ∀ r ∈ octagonRelators (fun _ => N) (fun _ => N ^ 2) (fun _ => 2 * N),
      FreeGroup.lift (spOctGen (n := 2) le_rfl N) r = 1 := by
    intro r hr
    rcases hr with ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · simp only [map_mul, map_inv, hof]
      rw [(hoct.comm_adj i).eq]; simp [mul_assoc]
    · simp only [map_mul, map_inv, hof]
      rw [(hoct.comm_long j).eq]; simp [mul_assoc]
    · simp only [map_mul, map_inv, map_zpow, hof]
      rw [hoct.conj_short j, mul_assoc (spOctGen _ N (longIdx j + 1)), ← zpow_add,
        add_neg_cancel, zpow_zero, mul_one, mul_inv_cancel]
    · simp only [map_mul, map_inv, map_zpow, hof]
      rw [hoct.conj_long j, mul_assoc (spOctGen _ N (longIdx j) * spOctGen _ N (longIdx j + 1) ^ N),
        ← zpow_add, add_neg_cancel, zpow_zero, mul_one,
        mul_assoc (spOctGen _ N (longIdx j)), ← zpow_add, add_neg_cancel, zpow_zero, mul_one,
        mul_inv_cancel]
  let ψ : Sp4OctagonGroup N →* Matrix.symplecticGroup (Fin 2) ℤ :=
    PresentedGroup.toGroup hrels
  have hgen0 : PresentedGroup.of (0 : ZMod 8) ≠ (1 : Sp4OctagonGroup N) := by
    intro h0
    have hψ := congrArg ψ h0
    have hne := spOctGen_inf_order (n := 2) le_rfl hN 0 1 one_ne_zero
    rw [zpow_one] at hne
    apply hne
    simpa [ψ, PresentedGroup.toGroup.of] using hψ
  have hφ0 : φ (PresentedGroup.of (0 : ZMod 8)) ≠ 1 := fun heq =>
    hgen0 (hφ (heq.trans (map_one φ).symm))
  exact octagonGroup_hom_not_diffuse (fun _ => by ring) (fun _ => hN)
    (fun _ => mul_ne_zero (by norm_num) hN) φ ⟨0, hφ0⟩

/-- Lift a `B₂` octagon in `Sp_{2n}(ℤ)` whose generators lie in a subgroup `H` into `H`. -/
private lemma subgroup_exists_ravel_of_spOct {n : ℕ} (hn : 2 ≤ n)
    (H : Subgroup (Matrix.symplecticGroup (Fin n) ℤ)) {N : ℕ} (hN : 1 ≤ N)
    (hmem : ∀ i : ZMod 8, spOctGen hn (N : ℤ) i ∈ H) :
    ∃ A : Finset H, Collision.IsRavel A ∧ A.card ≤ 1152 * Nat.log 2 N + 4896 := by
  have hNZ : (N : ℤ) ≠ 0 := by omega
  have hoctSp := spOctGen_isB2Octagon hn hNZ
  have hinfSp := spOctGen_inf_order hn hNZ
  let s : ZMod 8 → H := fun i => ⟨spOctGen hn (N : ℤ) i, hmem i⟩
  have hoct : IsB2Octagon s (fun _ => (N : ℤ)) (fun _ => (N : ℤ) ^ 2) (fun _ => 2 * (N : ℤ)) := by
    refine ⟨?_, ?_, ?_, ?_, fun _ => by ring, fun _ => hNZ,
      fun _ => mul_ne_zero (by norm_num) hNZ, ?_⟩
    · intro i
      change s i * s (i + 1) = s (i + 1) * s i
      apply Subtype.ext; exact (hoctSp.comm_adj i).eq
    · intro j
      change s (longIdx j) * s (longIdx j + 2) = s (longIdx j + 2) * s (longIdx j)
      apply Subtype.ext; exact (hoctSp.comm_long j).eq
    · intro j
      apply Subtype.ext; simpa [s] using hoctSp.conj_short j
    · intro j
      apply Subtype.ext; simpa [s] using hoctSp.conj_long j
    · rcases hoctSp.nontrivial with ⟨i, hi⟩
      exact ⟨i, fun h1 => hi (congrArg Subtype.val h1)⟩
  have hinf : ∀ i : ZMod 8, ∀ m : ℤ, m ≠ 0 → s i ^ m ≠ 1 := by
    intro i m hm h1
    exact hinfSp i m hm (by simpa [s] using congrArg Subtype.val h1)
  rcases b2Octagon_exists_ravel hoct hinf with ⟨A, hA, hcard⟩
  have hsup : (Finset.univ.sup fun _ : ZMod 4 =>
      max ((N : ℤ)).natAbs (2 * (N : ℤ)).natAbs) = 2 * N := by
    have hmax : max ((N : ℤ)).natAbs (2 * (N : ℤ)).natAbs = 2 * N := by
      have h1 : ((N : ℤ)).natAbs = N := Int.natAbs_natCast N
      have h2 : (2 * (N : ℤ)).natAbs = 2 * N := by
        rw [Int.natAbs_mul]; simp
      rw [h1, h2]; omega
    apply le_antisymm
    · exact Finset.sup_le fun _ _ => by rw [hmax]
    · exact (hmax ▸ Finset.le_sup
        (f := fun _ : ZMod 4 => max ((N : ℤ)).natAbs (2 * (N : ℤ)).natAbs) (Finset.mem_univ 0))
  rw [hsup] at hcard
  have hlog : Nat.log 2 (2 * N) = Nat.log 2 N + 1 := by
    rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
  rw [hlog] at hcard
  exact ⟨A, hA, by omega⟩

/-- For every `n ≥ 2` and `N ≥ 1`, the principal congruence subgroup `SpGamma n N ≤ Sp_{2n}(ℤ)`
contains a ravel of cardinality at most `1152 * Nat.log 2 N + 4896`. -/
theorem spGamma_exists_ravel {n N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N) :
    ∃ A : Finset (SpGamma n N), Collision.IsRavel A ∧
      A.card ≤ 1152 * Nat.log 2 N + 4896 :=
  subgroup_exists_ravel_of_spOct hn (SpGamma n N) hN (spOctGen_mem_spGamma hn)

/-- Pigeonhole power lemma: in any finite-index subgroup `H ≤ G`, every element `g : G` has a
positive power `g ^ d ∈ H` with `1 ≤ d ≤ H.index`. -/
private lemma exists_pow_mem_of_finiteIndex {G : Type*} [Group G] (H : Subgroup G)
    [H.FiniteIndex] (g : G) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ H.index ∧ g ^ d ∈ H := by
  have hne : H.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hfin : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero (by simpa [Subgroup.index] using hne)
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  have hlt : Fintype.card (G ⧸ H) < Fintype.card (Fin (H.index + 1)) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    change H.index < H.index + 1
    omega
  obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (H.index + 1) => ((g ^ (k : ℕ) : G) : G ⧸ H)) hlt
  have hstep : ∀ u v : Fin (H.index + 1), u.val < v.val →
      ((g ^ (u : ℕ) : G) : G ⧸ H) = ((g ^ (v : ℕ) : G) : G ⧸ H) →
      ∃ d : ℕ, 1 ≤ d ∧ d ≤ H.index ∧ g ^ d ∈ H := by
    intro u v huv heq'
    refine ⟨v.val - u.val, by omega, by omega, ?_⟩
    have hmem : (g ^ u.val)⁻¹ * g ^ v.val ∈ H := QuotientGroup.eq.mp heq'
    have hpow : (g ^ u.val)⁻¹ * g ^ v.val = g ^ (v.val - u.val) := by
      have hadd : u.val + (v.val - u.val) = v.val := by omega
      calc
        (g ^ u.val)⁻¹ * g ^ v.val = (g ^ u.val)⁻¹ * (g ^ u.val * g ^ (v.val - u.val)) := by
          rw [← pow_add, hadd]
        _ = g ^ (v.val - u.val) := by simp
    rwa [← hpow]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
  · exact hstep a b h heq
  · exact hstep b a h heq.symm

/-- For every `n ≥ 2`, every finite-index subgroup `H ≤ Sp_{2n}(ℤ)` contains a ravel of
cardinality at most `1152 * Nat.log 2 (H.index ^ 8) + 4896`. -/
theorem sp_finiteIndex_exists_ravel {n : ℕ} (hn : 2 ≤ n)
    (H : Subgroup (Matrix.symplecticGroup (Fin n) ℤ)) [H.FiniteIndex] :
    ∃ A : Finset H, Collision.IsRavel A ∧
      A.card ≤ 1152 * Nat.log 2 (H.index ^ 8) + 4896 := by
  obtain ⟨d0, hd0_pos, hd0_le, hd0_mem⟩ := exists_pow_mem_of_finiteIndex H (spOctGen hn 1 0)
  obtain ⟨d1, hd1_pos, hd1_le, hd1_mem⟩ := exists_pow_mem_of_finiteIndex H (spOctGen hn 1 1)
  obtain ⟨d2, hd2_pos, hd2_le, hd2_mem⟩ := exists_pow_mem_of_finiteIndex H (spOctGen hn 1 2)
  obtain ⟨d3, hd3_pos, hd3_le, hd3_mem⟩ := exists_pow_mem_of_finiteIndex H (spOctGen hn 1 3)
  obtain ⟨d4, hd4_pos, hd4_le, hd4_mem⟩ := exists_pow_mem_of_finiteIndex H (spOctGen hn 1 4)
  obtain ⟨d5, hd5_pos, hd5_le, hd5_mem⟩ := exists_pow_mem_of_finiteIndex H (spOctGen hn 1 5)
  obtain ⟨d6, hd6_pos, hd6_le, hd6_mem⟩ := exists_pow_mem_of_finiteIndex H (spOctGen hn 1 6)
  obtain ⟨d7, hd7_pos, hd7_le, hd7_mem⟩ := exists_pow_mem_of_finiteIndex H (spOctGen hn 1 7)
  let N : ℕ := d0 * d1 * d2 * d3 * d4 * d5 * d6 * d7
  have hN_pos : 1 ≤ N := by
    have : 0 < N := by positivity
    omega
  have hN_le : N ≤ H.index ^ 8 := by
    calc
      N = d0 * d1 * d2 * d3 * d4 * d5 * d6 * d7 := rfl
      _ ≤ H.index * H.index * H.index * H.index * H.index * H.index * H.index * H.index := by
          gcongr
      _ = H.index ^ 8 := by ring
  have mem_of_dvd : ∀ (i : ZMod 8) {d : ℕ}, (spOctGen hn 1 i) ^ d ∈ H → d ∣ N →
      spOctGen hn (N : ℤ) i ∈ H := by
    intro i d hd ⟨q, hq⟩
    have hpow : spOctGen hn (N : ℤ) i = ((spOctGen hn 1 i) ^ d) ^ q := by
      rw [← pow_mul, spOctGen_pow, mul_one, hq]
    rw [hpow]
    exact H.pow_mem hd q
  have hmem : ∀ i : ZMod 8, spOctGen hn (N : ℤ) i ∈ H := by
    intro i
    fin_cases i
    · exact mem_of_dvd 0 hd0_mem ⟨d1 * d2 * d3 * d4 * d5 * d6 * d7, by simp only [N]; ring⟩
    · exact mem_of_dvd 1 hd1_mem ⟨d0 * d2 * d3 * d4 * d5 * d6 * d7, by simp only [N]; ring⟩
    · exact mem_of_dvd 2 hd2_mem ⟨d0 * d1 * d3 * d4 * d5 * d6 * d7, by simp only [N]; ring⟩
    · exact mem_of_dvd 3 hd3_mem ⟨d0 * d1 * d2 * d4 * d5 * d6 * d7, by simp only [N]; ring⟩
    · exact mem_of_dvd 4 hd4_mem ⟨d0 * d1 * d2 * d3 * d5 * d6 * d7, by simp only [N]; ring⟩
    · exact mem_of_dvd 5 hd5_mem ⟨d0 * d1 * d2 * d3 * d4 * d6 * d7, by simp only [N]; ring⟩
    · exact mem_of_dvd 6 hd6_mem ⟨d0 * d1 * d2 * d3 * d4 * d5 * d7, by simp only [N]; ring⟩
    · exact mem_of_dvd 7 hd7_mem ⟨d0 * d1 * d2 * d3 * d4 * d5 * d6, by simp only [N]; ring⟩
  obtain ⟨A, hA, hcard⟩ := subgroup_exists_ravel_of_spOct hn H hN_pos hmem
  have hlog : Nat.log 2 N ≤ Nat.log 2 (H.index ^ 8) := Nat.log_mono_right hN_le
  exact ⟨A, hA, by omega⟩

/-- For every `n ≥ 2`, no finite-index subgroup of `Sp_{2n}(ℤ)` is diffuse; in particular,
`Sp_{2n}(ℤ)` is not virtually diffuse. -/
theorem sp_finiteIndex_not_diffuse {n : ℕ} (hn : 2 ≤ n)
    (H : Subgroup (Matrix.symplecticGroup (Fin n) ℤ)) [H.FiniteIndex] :
    ¬ Collision.Diffuse H := by
  obtain ⟨A, hA, _⟩ := sp_finiteIndex_exists_ravel hn H
  exact not_diffuse_of_isRavel hA

end Collision.HexGen.Proof
