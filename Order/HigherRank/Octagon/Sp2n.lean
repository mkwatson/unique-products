module

public import Order.HigherRank.Octagon.Octagon
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Tactic.FinCases

/-!
# Applications of the `B₂` octagon criterion to `Sp_{2n}(ℤ)`

Proves `octagonGroup_hom_not_diffuse`, `sp4OctagonGroup_embed_not_diffuse`,
`spGamma_exists_ravel`, `sp_finiteIndex_exists_ravel`, and `sp_finiteIndex_not_diffuse`
(Theorem 8(c) and Corollary 10). Constructs the eight signed symplectic root transvections in
`Matrix.symplecticGroup (Fin n) ℤ` (`n ≥ 2`) in Mathlib's `fromBlocks` convention
`J = fromBlocks 0 (-1) 1 0`, verifies their twenty `B₂` octagon relations with parameters
`(N, N², 2N)` via block-matrix conjugation lemmas, and embeds them into `SpGamma n N` and into
every finite-index subgroup of `Sp_{2n}(ℤ)` by taking a common multiple of the eight return times.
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
  refine Finset.sum_eq_zero fun t _ => ?_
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

private lemma one_add_singleMat_mul {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a b : ℤ) :
    (1 + singleMat i j a) * (1 + singleMat i j b) = 1 + singleMat i j (a + b) := by
  simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one,
    singleMat_mul_eq_zero hij.symm, add_zero]
  ext r c; simp only [Matrix.add_apply, Matrix.one_apply, singleMat_apply]; split_ifs <;> ring

private lemma one_sub_singleMat_mul {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a b : ℤ) :
    (1 - singleMat i j a) * (1 - singleMat i j b) = 1 - singleMat i j (a + b) := by
  simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one,
    singleMat_mul_eq_zero hij.symm, sub_zero]
  ext r c; simp only [Matrix.sub_apply, Matrix.one_apply, singleMat_apply]; split_ifs <;> ring

private lemma one_add_singleMat_mul_sub {n : ℕ} {i j : Fin n} (hij : i ≠ j) (c : ℤ) :
    (1 + singleMat i j c) * (1 - singleMat i j c) = 1 := by
  simp only [add_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, singleMat_mul_eq_zero hij.symm]
  ext r c'; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.zero_apply,
    singleMat_apply]; split_ifs <;> ring

private lemma one_sub_singleMat_mul_add {n : ℕ} {i j : Fin n} (hij : i ≠ j) (c : ℤ) :
    (1 - singleMat i j c) * (1 + singleMat i j c) = 1 := by
  simp only [sub_mul, mul_add, Matrix.one_mul, Matrix.mul_one, singleMat_mul_eq_zero hij.symm]
  ext r c'; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.zero_apply,
    singleMat_apply]; split_ifs <;> ring

/-- Block-diagonal symplectic transvection `fromBlocks (1 + c E_{i,j}) 0 0 (1 - c E_{j,i})`
for `i ≠ j`. -/
def diagTransSp {n : ℕ} {i j : Fin n} (hij : i ≠ j) (c : ℤ) :
    Matrix.symplecticGroup (Fin n) ℤ :=
  ⟨Matrix.fromBlocks (1 + singleMat i j c) 0 0 (1 - singleMat j i c), by
    rw [SymplecticGroup.mem_iff, Matrix.J, Matrix.fromBlocks_transpose,
      Matrix.transpose_zero, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one,
      singleMat_transpose, singleMat_transpose,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    have h1 : (-singleMat i j c + -1) * (1 - singleMat i j c) = -1 := by
      rw [← neg_add, add_comm, Matrix.neg_mul, one_add_singleMat_mul_sub hij c]
    simp [h1, one_sub_singleMat_mul_add hij.symm c]⟩

private lemma upperSymSp_mul {n : ℕ} {S₁ S₂ : Matrix (Fin n) (Fin n) ℤ}
    (h₁ : S₁ᵀ = S₁) (h₂ : S₂ᵀ = S₂) :
    upperSymSp h₁ * upperSymSp h₂ =
      upperSymSp (S := S₁ + S₂) (by rw [Matrix.transpose_add, h₁, h₂]) :=
  Subtype.ext (by simp [upperSymSp, Matrix.fromBlocks_multiply, add_comm])

private lemma upperSymSp_inv {n : ℕ} {S : Matrix (Fin n) (Fin n) ℤ} (hS : Sᵀ = S) :
    (upperSymSp hS)⁻¹ = upperSymSp (S := -S) (by rw [Matrix.transpose_neg, hS]) :=
  inv_eq_of_mul_eq_one_right <| by
    rw [upperSymSp_mul]; exact Subtype.ext (by simp [upperSymSp, Matrix.fromBlocks_one])

private lemma upperSymSp_zpow {n : ℕ} {S : Matrix (Fin n) (Fin n) ℤ} (hS : Sᵀ = S) (m : ℤ) :
    (upperSymSp hS) ^ m = upperSymSp (S := m • S) (by rw [Matrix.transpose_smul, hS]) := by
  induction m using Int.induction_on with
  | zero => exact Subtype.ext (by simp [upperSymSp, Matrix.fromBlocks_one])
  | succ k ih =>
    rw [zpow_add, zpow_one, ih, upperSymSp_mul]
    exact Subtype.ext (by simp [upperSymSp, add_smul])
  | pred k ih =>
    rw [zpow_sub, zpow_one, ih, upperSymSp_inv, upperSymSp_mul]
    exact Subtype.ext (by dsimp only [upperSymSp]; rw [sub_smul, one_smul, sub_eq_add_neg])

private lemma upperSymSp_commute {n : ℕ} {S₁ S₂ : Matrix (Fin n) (Fin n) ℤ}
    (h₁ : S₁ᵀ = S₁) (h₂ : S₂ᵀ = S₂) : Commute (upperSymSp h₁) (upperSymSp h₂) := by
  show upperSymSp h₁ * upperSymSp h₂ = upperSymSp h₂ * upperSymSp h₁
  rw [upperSymSp_mul, upperSymSp_mul]; exact Subtype.ext (by simp [upperSymSp, add_comm])

private lemma lowerSymSp_mul {n : ℕ} {S₁ S₂ : Matrix (Fin n) (Fin n) ℤ}
    (h₁ : S₁ᵀ = S₁) (h₂ : S₂ᵀ = S₂) :
    lowerSymSp h₁ * lowerSymSp h₂ =
      lowerSymSp (S := S₁ + S₂) (by rw [Matrix.transpose_add, h₁, h₂]) :=
  Subtype.ext (by simp [lowerSymSp, Matrix.fromBlocks_multiply, add_comm])

private lemma lowerSymSp_inv {n : ℕ} {S : Matrix (Fin n) (Fin n) ℤ} (hS : Sᵀ = S) :
    (lowerSymSp hS)⁻¹ = lowerSymSp (S := -S) (by rw [Matrix.transpose_neg, hS]) :=
  inv_eq_of_mul_eq_one_right <| by
    rw [lowerSymSp_mul]; exact Subtype.ext (by simp [lowerSymSp, Matrix.fromBlocks_one])

private lemma lowerSymSp_zpow {n : ℕ} {S : Matrix (Fin n) (Fin n) ℤ} (hS : Sᵀ = S) (m : ℤ) :
    (lowerSymSp hS) ^ m = lowerSymSp (S := m • S) (by rw [Matrix.transpose_smul, hS]) := by
  induction m using Int.induction_on with
  | zero => exact Subtype.ext (by simp [lowerSymSp, Matrix.fromBlocks_one])
  | succ k ih =>
    rw [zpow_add, zpow_one, ih, lowerSymSp_mul]
    exact Subtype.ext (by simp [lowerSymSp, add_smul])
  | pred k ih =>
    rw [zpow_sub, zpow_one, ih, lowerSymSp_inv, lowerSymSp_mul]
    exact Subtype.ext (by dsimp only [lowerSymSp]; rw [sub_smul, one_smul, sub_eq_add_neg])

private lemma lowerSymSp_commute {n : ℕ} {S₁ S₂ : Matrix (Fin n) (Fin n) ℤ}
    (h₁ : S₁ᵀ = S₁) (h₂ : S₂ᵀ = S₂) : Commute (lowerSymSp h₁) (lowerSymSp h₂) := by
  show lowerSymSp h₁ * lowerSymSp h₂ = lowerSymSp h₂ * lowerSymSp h₁
  rw [lowerSymSp_mul, lowerSymSp_mul]; exact Subtype.ext (by simp [lowerSymSp, add_comm])

private lemma diagTransSp_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    diagTransSp hij 0 = 1 :=
  Subtype.ext (by simp [diagTransSp, singleMat_zero, Matrix.fromBlocks_one])

private lemma diagTransSp_mul {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a b : ℤ) :
    diagTransSp hij a * diagTransSp hij b = diagTransSp hij (a + b) :=
  Subtype.ext (by simp [diagTransSp, Matrix.fromBlocks_multiply,
    one_add_singleMat_mul hij, one_sub_singleMat_mul hij.symm])

private lemma diagTransSp_inv {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a : ℤ) :
    (diagTransSp hij a)⁻¹ = diagTransSp hij (-a) :=
  inv_eq_of_mul_eq_one_right (by rw [diagTransSp_mul, add_neg_cancel, diagTransSp_zero])

private lemma diagTransSp_zpow {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a m : ℤ) :
    (diagTransSp hij a) ^ m = diagTransSp hij (m * a) := by
  induction m using Int.induction_on with
  | zero => simp [diagTransSp_zero]
  | succ k ih => rw [zpow_add, zpow_one, ih, diagTransSp_mul]; congr 1; ring
  | pred k ih => rw [zpow_sub, zpow_one, ih, diagTransSp_inv, diagTransSp_mul]; congr 1; ring

/-! ### Block-matrix commutation and conjugation helpers -/

private lemma upperSymSp_commute_diag {n : ℕ} {i j : Fin n} {S : Matrix (Fin n) (Fin n) ℤ}
    (hS : Sᵀ = S) (hij : i ≠ j) (c : ℤ)
    (h : S * (1 - singleMat j i c) = (1 + singleMat i j c) * S) :
    Commute (upperSymSp hS) (diagTransSp hij c) :=
  Subtype.ext (by simp [upperSymSp, diagTransSp, Matrix.fromBlocks_multiply, h])

private lemma lowerSymSp_commute_diag {n : ℕ} {i j : Fin n} {S : Matrix (Fin n) (Fin n) ℤ}
    (hS : Sᵀ = S) (hij : i ≠ j) (c : ℤ)
    (h : S * (1 + singleMat i j c) = (1 - singleMat j i c) * S) :
    Commute (lowerSymSp hS) (diagTransSp hij c) :=
  Subtype.ext (by simp [lowerSymSp, diagTransSp, Matrix.fromBlocks_multiply, h])

private lemma upperSymSp_commute_lowerSymSp {n : ℕ} {S₁ S₂ : Matrix (Fin n) (Fin n) ℤ}
    (h₁ : S₁ᵀ = S₁) (h₂ : S₂ᵀ = S₂) (h12 : S₁ * S₂ = 0) (h21 : S₂ * S₁ = 0) :
    Commute (upperSymSp h₁) (lowerSymSp h₂) :=
  Subtype.ext (by simp [upperSymSp, lowerSymSp, Matrix.fromBlocks_multiply, h12, h21])

private lemma diag_conj_upperSymSp {n : ℕ} {i j : Fin n} {S S' : Matrix (Fin n) (Fin n) ℤ}
    (hij : i ≠ j) (c : ℤ) (hS : Sᵀ = S) (hS' : S'ᵀ = S')
    (heq : (1 + singleMat i j c) * S * (1 - singleMat j i (-c)) = S') :
    diagTransSp hij c * upperSymSp hS * (diagTransSp hij c)⁻¹ = upperSymSp hS' := by
  rw [diagTransSp_inv]
  apply Subtype.ext
  change Matrix.fromBlocks (1 + singleMat i j c) 0 0 (1 - singleMat j i c) *
      Matrix.fromBlocks 1 S 0 1 *
      Matrix.fromBlocks (1 + singleMat i j (-c)) 0 0 (1 - singleMat j i (-c)) =
    Matrix.fromBlocks 1 S' 0 1
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.mul_one, one_add_singleMat_mul hij, one_sub_singleMat_mul hij.symm,
    add_neg_cancel, singleMat_zero, sub_zero, heq]

private lemma diag_conj_lowerSymSp {n : ℕ} {i j : Fin n} {S S' : Matrix (Fin n) (Fin n) ℤ}
    (hij : i ≠ j) (c : ℤ) (hS : Sᵀ = S) (hS' : S'ᵀ = S')
    (heq : (1 - singleMat j i c) * S * (1 + singleMat i j (-c)) = S') :
    diagTransSp hij c * lowerSymSp hS * (diagTransSp hij c)⁻¹ = lowerSymSp hS' := by
  rw [diagTransSp_inv]
  apply Subtype.ext
  change Matrix.fromBlocks (1 + singleMat i j c) 0 0 (1 - singleMat j i c) *
      Matrix.fromBlocks 1 0 S 1 *
      Matrix.fromBlocks (1 + singleMat i j (-c)) 0 0 (1 - singleMat j i (-c)) =
    Matrix.fromBlocks 1 0 S' 1
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.mul_one, one_add_singleMat_mul hij, one_sub_singleMat_mul hij.symm,
    add_neg_cancel, singleMat_zero, sub_zero, heq]

private lemma mem_spGamma_of_fromBlocks {n N : ℕ} {A B C D : Matrix (Fin n) (Fin n) ℤ}
    (hM : Matrix.fromBlocks A B C D ∈ Matrix.symplecticGroup (Fin n) ℤ)
    (hA : A.map (Int.castRingHom (ZMod N)) = 1) (hB : B.map (Int.castRingHom (ZMod N)) = 0)
    (hC : C.map (Int.castRingHom (ZMod N)) = 0) (hD : D.map (Int.castRingHom (ZMod N)) = 1) :
    (⟨Matrix.fromBlocks A B C D, hM⟩ : Matrix.symplecticGroup (Fin n) ℤ) ∈ SpGamma n N :=
  Subtype.ext (by
    change (Matrix.fromBlocks A B C D).map (Int.castRingHom (ZMod N)) = 1
    rw [Matrix.fromBlocks_map, hA, hB, hC, hD, Matrix.fromBlocks_one])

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
    rw [upperSymSp_zpow]; exact Subtype.ext (by simp only [upperSymSp, singleMat_smul])
  · change (upperSymSp (symOffMat_transpose f0 f1 N)) ^ m =
      upperSymSp (symOffMat_transpose f0 f1 (m * N))
    rw [upperSymSp_zpow]; exact Subtype.ext (by simp only [upperSymSp, symOffMat_smul])
  · change (upperSymSp (singleMat_transpose f1 f1 N)) ^ m =
      upperSymSp (singleMat_transpose f1 f1 (m * N))
    rw [upperSymSp_zpow]; exact Subtype.ext (by simp only [upperSymSp, singleMat_smul])
  · exact diagTransSp_zpow h01.symm N m
  · change (lowerSymSp (singleMat_transpose f0 f0 (-N))) ^ m =
      lowerSymSp (singleMat_transpose f0 f0 (-(m * N)))
    rw [lowerSymSp_zpow]; exact Subtype.ext (by simp only [lowerSymSp, singleMat_smul, mul_neg])
  · change (lowerSymSp (symOffMat_transpose f0 f1 (-N))) ^ m =
      lowerSymSp (symOffMat_transpose f0 f1 (-(m * N)))
    rw [lowerSymSp_zpow]; exact Subtype.ext (by simp only [lowerSymSp, symOffMat_smul, mul_neg])
  · change (lowerSymSp (singleMat_transpose f1 f1 (-N))) ^ m =
      lowerSymSp (singleMat_transpose f1 f1 (-(m * N)))
    rw [lowerSymSp_zpow]; exact Subtype.ext (by simp only [lowerSymSp, singleMat_smul, mul_neg])
  · change (diagTransSp h01 (-N)) ^ m = diagTransSp h01 (-(m * N))
    rw [diagTransSp_zpow, mul_neg]

/-- Every generator `spOctGen hn N i` has infinite order whenever `N ≠ 0`. -/
lemma spOctGen_inf_order {n : ℕ} (hn : 2 ≤ n) {N : ℤ} (hN : N ≠ 0) :
    ∀ i : ZMod 8, ∀ m : ℤ, m ≠ 0 → (spOctGen hn N i) ^ m ≠ 1 := by
  let f0 : Fin n := ⟨0, by omega⟩
  let f1 : Fin n := ⟨1, by omega⟩
  intro i m hm heq
  rw [spOctGen_zpow] at heq
  have hmN : m * N ≠ 0 := mul_ne_zero hm hN
  have hval := congrArg Subtype.val heq
  fin_cases i
  · have h := congrFun (congrFun hval (Sum.inl f0)) (Sum.inr f0)
    exact hmN (by simpa [f0, spOctGen, upperSymSp, singleMat_apply] using h)
  · have h := congrFun (congrFun hval (Sum.inl f0)) (Sum.inr f1)
    exact hmN (by simpa [f0, f1, spOctGen, upperSymSp, symOffMat, singleMat_apply] using h)
  · have h := congrFun (congrFun hval (Sum.inl f1)) (Sum.inr f1)
    exact hmN (by simpa [f1, spOctGen, upperSymSp, singleMat_apply] using h)
  · have h := congrFun (congrFun hval (Sum.inl f1)) (Sum.inl f0)
    exact hmN (by simpa [f0, f1, spOctGen, diagTransSp, singleMat_apply] using h)
  · have h := congrFun (congrFun hval (Sum.inr f0)) (Sum.inl f0)
    exact hmN (neg_eq_zero.mp (by simpa [f0, spOctGen, lowerSymSp, singleMat_apply] using h))
  · have h := congrFun (congrFun hval (Sum.inr f0)) (Sum.inl f1)
    exact hmN (neg_eq_zero.mp
      (by simpa [f0, f1, spOctGen, lowerSymSp, symOffMat, singleMat_apply] using h))
  · have h := congrFun (congrFun hval (Sum.inr f1)) (Sum.inl f1)
    exact hmN (neg_eq_zero.mp (by simpa [f1, spOctGen, lowerSymSp, singleMat_apply] using h))
  · have h := congrFun (congrFun hval (Sum.inl f0)) (Sum.inl f1)
    exact hmN (neg_eq_zero.mp (by simpa [f0, f1, spOctGen, diagTransSp, singleMat_apply] using h))

/-- The eight symplectic root transvections `spOctGen hn N` satisfy all twenty `B₂` octagon
relations with uniform parameters `α = N`, `β = N²`, and `γ = 2N` (for any `N ≠ 0`). -/
lemma spOctGen_isB2Octagon {n : ℕ} (hn : 2 ≤ n) {N : ℤ} (hN : N ≠ 0) :
    IsB2Octagon (spOctGen hn N) (fun _ => N) (fun _ => N ^ 2) (fun _ => 2 * N) := by
  let f0 : Fin n := ⟨0, by omega⟩
  let f1 : Fin n := ⟨1, by omega⟩
  have h01 : f0 ≠ f1 := by simp [f0, f1, Fin.ext_iff]
  have h10 : f1 ≠ f0 := h01.symm
  refine ⟨?_, ?_, ?_, ?_, fun _ => by ring, fun _ => hN,
    fun _ => mul_ne_zero (by norm_num) hN,
    ⟨0, by simpa using spOctGen_inf_order hn hN 0 1 one_ne_zero⟩⟩
  · -- Adjacent commutations `comm_adj`.
    intro i; fin_cases i
    · exact upperSymSp_commute (singleMat_transpose f0 f0 N) (symOffMat_transpose f0 f1 N)
    · exact upperSymSp_commute (symOffMat_transpose f0 f1 N) (singleMat_transpose f1 f1 N)
    · exact upperSymSp_commute_diag (singleMat_transpose f1 f1 N) h10 N (by
        rw [mul_sub, add_mul, Matrix.mul_one, Matrix.one_mul,
          singleMat_mul_eq_zero h10, singleMat_mul_eq_zero h01, sub_zero, add_zero])
    · exact (lowerSymSp_commute_diag (singleMat_transpose f0 f0 (-N)) h10 N (by
        rw [mul_add, sub_mul, Matrix.mul_one, Matrix.one_mul,
          singleMat_mul_eq_zero h01, singleMat_mul_eq_zero h10, add_zero, sub_zero])).symm
    · exact lowerSymSp_commute (singleMat_transpose f0 f0 (-N)) (symOffMat_transpose f0 f1 (-N))
    · exact lowerSymSp_commute (symOffMat_transpose f0 f1 (-N)) (singleMat_transpose f1 f1 (-N))
    · exact lowerSymSp_commute_diag (singleMat_transpose f1 f1 (-N)) h01 (-N) (by
        rw [mul_add, sub_mul, Matrix.mul_one, Matrix.one_mul,
          singleMat_mul_eq_zero h10, singleMat_mul_eq_zero h01, add_zero, sub_zero])
    · exact (upperSymSp_commute_diag (singleMat_transpose f0 f0 N) h01 (-N) (by
        rw [mul_sub, add_mul, Matrix.mul_one, Matrix.one_mul,
          singleMat_mul_eq_zero h01, singleMat_mul_eq_zero h10, sub_zero, add_zero])).symm
  · -- Orthogonal long-root commutations `comm_long`.
    intro j; fin_cases j
    · exact upperSymSp_commute (singleMat_transpose f0 f0 N) (singleMat_transpose f1 f1 N)
    · exact upperSymSp_commute_lowerSymSp (singleMat_transpose f1 f1 N)
        (singleMat_transpose f0 f0 (-N)) (singleMat_mul_eq_zero h10 _ _)
        (singleMat_mul_eq_zero h01 _ _)
    · exact lowerSymSp_commute (singleMat_transpose f0 f0 (-N)) (singleMat_transpose f1 f1 (-N))
    · exact (upperSymSp_commute_lowerSymSp (singleMat_transpose f0 f0 N)
        (singleMat_transpose f1 f1 (-N)) (singleMat_mul_eq_zero h01 _ _)
        (singleMat_mul_eq_zero h10 _ _)).symm
  · -- Step-2 Heisenberg conjugations `conj_short`.
    intro j; fin_cases j
    · change diagTransSp h10 N * upperSymSp (symOffMat_transpose f0 f1 N) *
          (diagTransSp h10 N)⁻¹ =
        upperSymSp (symOffMat_transpose f0 f1 N) *
          (upperSymSp (singleMat_transpose f1 f1 N)) ^ (2 * N)
      rw [upperSymSp_zpow, upperSymSp_mul]
      refine diag_conj_upperSymSp h10 N _ _ ?_
      simp only [symOffMat, add_mul, mul_add, mul_sub, Matrix.one_mul, Matrix.mul_one,
        singleMat_smul, singleMat_mul_chain, singleMat_mul_eq_zero h01, singleMat_mul_eq_zero h10,
        Matrix.zero_mul]
      ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, singleMat_apply]
      split_ifs <;> ring
    · change lowerSymSp (symOffMat_transpose f0 f1 (-N)) * diagTransSp h10 N *
          (lowerSymSp (symOffMat_transpose f0 f1 (-N)))⁻¹ =
        diagTransSp h10 N * (lowerSymSp (singleMat_transpose f0 f0 (-N))) ^ (2 * N)
      rw [lowerSymSp_inv, lowerSymSp_zpow]
      apply Subtype.ext
      change Matrix.fromBlocks 1 0 (symOffMat f0 f1 (-N)) 1 *
          Matrix.fromBlocks (1 + singleMat f1 f0 N) 0 0 (1 - singleMat f0 f1 N) *
          Matrix.fromBlocks 1 0 (-symOffMat f0 f1 (-N)) 1 =
        Matrix.fromBlocks (1 + singleMat f1 f0 N) 0 0 (1 - singleMat f0 f1 N) *
          Matrix.fromBlocks 1 0 ((2 * N) • singleMat f0 f0 (-N)) 1
      simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
        Matrix.one_mul, Matrix.mul_one, singleMat_smul]
      congr 1
      simp only [symOffMat, neg_add, add_mul, mul_add, sub_mul, Matrix.one_mul, Matrix.mul_one,
        singleMat_neg, singleMat_mul_chain, singleMat_mul_eq_zero h01, singleMat_mul_eq_zero h10]
      ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, singleMat_apply]
      split_ifs <;> ring
    · change diagTransSp h01 (-N) * lowerSymSp (symOffMat_transpose f0 f1 (-N)) *
          (diagTransSp h01 (-N))⁻¹ =
        lowerSymSp (symOffMat_transpose f0 f1 (-N)) *
          (lowerSymSp (singleMat_transpose f1 f1 (-N))) ^ (2 * N)
      rw [lowerSymSp_zpow, lowerSymSp_mul]
      refine diag_conj_lowerSymSp h01 (-N) _ _ ?_
      simp only [symOffMat, add_mul, mul_add, sub_mul, Matrix.one_mul, Matrix.mul_one,
        singleMat_smul, singleMat_mul_chain, singleMat_mul_eq_zero h01, singleMat_mul_eq_zero h10,
        Matrix.zero_mul, neg_neg]
      ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, singleMat_apply]
      split_ifs <;> ring
    · change upperSymSp (symOffMat_transpose f0 f1 N) * diagTransSp h01 (-N) *
          (upperSymSp (symOffMat_transpose f0 f1 N))⁻¹ =
        diagTransSp h01 (-N) * (upperSymSp (singleMat_transpose f0 f0 N)) ^ (2 * N)
      rw [upperSymSp_inv, upperSymSp_zpow]
      apply Subtype.ext
      change Matrix.fromBlocks 1 (symOffMat f0 f1 N) 0 1 *
          Matrix.fromBlocks (1 + singleMat f0 f1 (-N)) 0 0 (1 - singleMat f1 f0 (-N)) *
          Matrix.fromBlocks 1 (-symOffMat f0 f1 N) 0 1 =
        Matrix.fromBlocks (1 + singleMat f0 f1 (-N)) 0 0 (1 - singleMat f1 f0 (-N)) *
          Matrix.fromBlocks 1 ((2 * N) • singleMat f0 f0 N) 0 1
      simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
        Matrix.one_mul, Matrix.mul_one, singleMat_smul]
      congr 1
      simp only [symOffMat, neg_add, add_mul, mul_add, mul_sub, Matrix.one_mul, Matrix.mul_one,
        singleMat_neg, singleMat_mul_chain, singleMat_mul_eq_zero h01, singleMat_mul_eq_zero h10]
      ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, singleMat_apply]
      split_ifs <;> ring
  · -- Step-3 Borel conjugations `conj_long`.
    intro j; fin_cases j
    · change diagTransSp h10 N * upperSymSp (singleMat_transpose f0 f0 N) *
          (diagTransSp h10 N)⁻¹ =
        upperSymSp (singleMat_transpose f0 f0 N) *
          (upperSymSp (symOffMat_transpose f0 f1 N)) ^ N *
          (upperSymSp (singleMat_transpose f1 f1 N)) ^ (N ^ 2)
      rw [upperSymSp_zpow, upperSymSp_zpow, upperSymSp_mul, upperSymSp_mul]
      refine diag_conj_upperSymSp h10 N _ _ ?_
      rw [symOffMat_smul]
      simp only [singleMat_smul, symOffMat, add_mul, mul_sub, Matrix.one_mul,
        Matrix.mul_one, singleMat_mul_chain]
      ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, singleMat_apply]; split_ifs <;> ring
    · change lowerSymSp (symOffMat_transpose f0 f1 (-N)) *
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
      simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
        Matrix.one_mul, Matrix.mul_one, singleMat_smul]
      congr 1
      · simp only [symOffMat, neg_add, mul_add, mul_sub, Matrix.mul_one, singleMat_neg,
          singleMat_mul_chain, singleMat_mul_eq_zero h10, sub_zero]
        ext r c; simp only [Matrix.add_apply, Matrix.one_apply, Matrix.zero_apply, singleMat_apply]
        split_ifs <;> ring
      · simp only [mul_sub, Matrix.mul_one, singleMat_mul_eq_zero h10, sub_zero]
      · simp only [symOffMat, neg_add, mul_add, add_mul, sub_mul, Matrix.one_mul, singleMat_neg,
          singleMat_mul_chain, singleMat_mul_eq_zero h01, singleMat_mul_eq_zero h10, Matrix.zero_mul]
        ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, singleMat_apply]
        split_ifs <;> ring
      · simp only [symOffMat, add_mul, singleMat_mul_chain, singleMat_mul_eq_zero h01]
        ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.zero_apply,
          singleMat_apply]; split_ifs <;> ring
    · change diagTransSp h01 (-N) * lowerSymSp (singleMat_transpose f0 f0 (-N)) *
          (diagTransSp h01 (-N))⁻¹ =
        lowerSymSp (singleMat_transpose f0 f0 (-N)) *
          (lowerSymSp (symOffMat_transpose f0 f1 (-N))) ^ N *
          (lowerSymSp (singleMat_transpose f1 f1 (-N))) ^ (N ^ 2)
      rw [lowerSymSp_zpow, lowerSymSp_zpow, lowerSymSp_mul, lowerSymSp_mul]
      refine diag_conj_lowerSymSp h01 (-N) _ _ ?_
      rw [symOffMat_smul]
      simp only [singleMat_smul, symOffMat, mul_add, sub_mul, Matrix.one_mul,
        Matrix.mul_one, singleMat_mul_chain, neg_neg]
      ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, singleMat_apply]; split_ifs <;> ring
    · change upperSymSp (symOffMat_transpose f0 f1 N) *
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
      simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
        Matrix.one_mul, Matrix.mul_one, singleMat_smul]
      congr 1
      · simp only [symOffMat, add_mul, singleMat_mul_chain, singleMat_mul_eq_zero h01, add_zero]
      · simp only [symOffMat, neg_add, mul_add, add_mul, Matrix.one_mul, singleMat_neg,
          singleMat_mul_chain, singleMat_mul_eq_zero h01, singleMat_mul_eq_zero h10, Matrix.zero_mul]
        ext r c; simp only [Matrix.add_apply, Matrix.zero_apply, singleMat_apply]; split_ifs <;> ring
      · simp only [mul_add, Matrix.mul_one, singleMat_mul_eq_zero h10, add_zero]
      · simp only [symOffMat, neg_add, mul_add, Matrix.mul_one, singleMat_neg, singleMat_mul_chain,
          singleMat_mul_eq_zero h10, add_zero]
        ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.zero_apply,
          singleMat_apply]; split_ifs <;> ring

private lemma spOctGen_mem_spGamma {n N : ℕ} (hn : 2 ≤ n) (i : ZMod 8) :
    spOctGen hn (N : ℤ) i ∈ SpGamma n N := by
  let f0 : Fin n := ⟨0, by omega⟩; let f1 : Fin n := ⟨1, by omega⟩
  have hmap1 : (1 : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom (ZMod N)) = 1 := by
    ext r s; by_cases h : r = s <;> simp [Matrix.one_apply, h]
  have hmap0 : (0 : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom (ZMod N)) = 0 := by ext r s; simp
  have hpos : ∀ a b : Fin n, (singleMat a b (N : ℤ)).map (Int.castRingHom (ZMod N)) = 0 := fun a b =>
    by simpa using singleMat_map_modN (N := N) a b 1
  have hneg : ∀ a b : Fin n, (singleMat a b (-(N : ℤ))).map (Int.castRingHom (ZMod N)) = 0 := fun a b =>
    by simpa using singleMat_map_modN (N := N) a b (-1)
  have hoff : ∀ c : ℤ, (symOffMat f0 f1 (c * (N : ℤ))).map (Int.castRingHom (ZMod N)) = 0 := fun c => by
    rw [symOffMat, Matrix.map_add _ (map_add _), singleMat_map_modN, singleMat_map_modN, add_zero]
  have h1a : ∀ (a b : Fin n) (c : ℤ), (singleMat a b c).map (Int.castRingHom (ZMod N)) = 0 →
      (1 + singleMat a b c).map (Int.castRingHom (ZMod N)) = 1 := fun _ _ _ hc => by
    rw [Matrix.map_add _ (map_add _), hmap1, hc, add_zero]
  have h1s : ∀ (a b : Fin n) (c : ℤ), (singleMat a b c).map (Int.castRingHom (ZMod N)) = 0 →
      (1 - singleMat a b c).map (Int.castRingHom (ZMod N)) = 1 := fun _ _ _ hc => by
    rw [Matrix.map_sub _ (map_sub _), hmap1, hc, sub_zero]
  fin_cases i
  · exact mem_spGamma_of_fromBlocks _ hmap1 (hpos f0 f0) hmap0 hmap1
  · exact mem_spGamma_of_fromBlocks _ hmap1 (by simpa using hoff 1) hmap0 hmap1
  · exact mem_spGamma_of_fromBlocks _ hmap1 (hpos f1 f1) hmap0 hmap1
  · exact mem_spGamma_of_fromBlocks _ (h1a f1 f0 _ (hpos f1 f0)) hmap0 hmap0 (h1s f0 f1 _ (hpos f0 f1))
  · exact mem_spGamma_of_fromBlocks _ hmap1 hmap0 (hneg f0 f0) hmap1
  · exact mem_spGamma_of_fromBlocks _ hmap1 hmap0 (by simpa using hoff (-1)) hmap1
  · exact mem_spGamma_of_fromBlocks _ hmap1 hmap0 (hneg f1 f1) hmap1
  · exact mem_spGamma_of_fromBlocks _ (h1a f0 f1 _ (hneg f0 f1)) hmap0 hmap0 (h1s f1 f0 _ (hneg f1 f0))

/-! ### Corollaries for `OctagonGroup`, `Sp4OctagonGroup`, `SpGamma`, and finite-index subgroups -/

private lemma presentedGroup_mk_eq_one {α : Type*} {rels : Set (FreeGroup α)}
    {r : FreeGroup α} (hr : r ∈ rels) : PresentedGroup.mk rels r = 1 :=
  (QuotientGroup.eq_one_iff r).mpr (Subgroup.subset_normalClosure hr)

/-- Any group receiving a homomorphism from `OctagonGroup α β γ` (with nonzero `α, γ` and
`2 * β = α * γ`) that is nontrivial on at least one generator is not diffuse. -/
theorem octagonGroup_hom_not_diffuse {H : Type*} [Group H]
    {α β γ : ZMod 4 → ℤ} (hzd : ∀ j : ZMod 4, 2 * β j = α j * γ j)
    (hα : ∀ j : ZMod 4, α j ≠ 0) (hγ : ∀ j : ZMod 4, γ j ≠ 0)
    (φ : OctagonGroup α β γ →* H) (hφ : ∃ i : ZMod 8, φ (PresentedGroup.of i) ≠ 1) :
    ¬ Collision.Diffuse H := by
  let s : ZMod 8 → H := fun i => φ (PresentedGroup.of i)
  have hcomm_of : ∀ x y : H, x * y * x⁻¹ * y⁻¹ = 1 → Commute x y := fun x y h => by
    show x * y = y * x
    calc x * y = (x * y * x⁻¹ * y⁻¹) * y * x := by simp [mul_assoc]
      _ = y * x := by rw [h, one_mul]
  refine b2Octagon_not_diffuse (s := s) (α := α) (β := β) (γ := γ) ⟨?_, ?_, ?_, ?_, hzd, hα, hγ, hφ⟩
  · intro i
    have h1 := congrArg φ (presentedGroup_mk_eq_one
      (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)) : _ ∈ octagonRelators α β γ))
    exact hcomm_of _ _ (by simpa only [s, PresentedGroup.of, map_mul, map_inv, map_one] using h1)
  · intro j
    have h1 := congrArg φ (presentedGroup_mk_eq_one
      (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)) : _ ∈ octagonRelators α β γ))
    exact hcomm_of _ _ (by simpa only [s, PresentedGroup.of, map_mul, map_inv, map_one] using h1)
  · intro j
    have h1 := congrArg φ (presentedGroup_mk_eq_one
      (Or.inl (Or.inr ⟨j, rfl⟩) : _ ∈ octagonRelators α β γ))
    have hstep : s (longIdx j + 3) * s (longIdx j + 1) * (s (longIdx j + 3))⁻¹ *
        s (longIdx j + 2) ^ (-γ j) = s (longIdx j + 1) :=
      mul_inv_eq_one.mp (by simpa only [s, PresentedGroup.of, map_mul, map_inv, map_zpow, map_one] using h1)
    simpa [mul_assoc, ← zpow_add] using congrArg (· * s (longIdx j + 2) ^ γ j) hstep
  · intro j
    have h1 := congrArg φ (presentedGroup_mk_eq_one
      (Or.inr ⟨j, rfl⟩ : _ ∈ octagonRelators α β γ))
    have hstep1 : s (longIdx j + 3) * s (longIdx j) * (s (longIdx j + 3))⁻¹ *
        s (longIdx j + 2) ^ (-β j) * s (longIdx j + 1) ^ (-α j) = s (longIdx j) :=
      mul_inv_eq_one.mp (by simpa only [s, PresentedGroup.of, map_mul, map_inv, map_zpow, map_one] using h1)
    have hstep2 : s (longIdx j + 3) * s (longIdx j) * (s (longIdx j + 3))⁻¹ *
        s (longIdx j + 2) ^ (-β j) = s (longIdx j) * s (longIdx j + 1) ^ α j := by
      simpa [mul_assoc, ← zpow_add] using congrArg (· * s (longIdx j + 1) ^ α j) hstep1
    simpa [mul_assoc, ← zpow_add] using congrArg (· * s (longIdx j + 2) ^ β j) hstep2

/-- Any group containing a copy of the finitely presented twenty-relator group `Sp4OctagonGroup N`
(for any nonzero integer `N`) is not diffuse. -/
theorem sp4OctagonGroup_embed_not_diffuse {H : Type*} [Group H]
    {N : ℤ} (hN : N ≠ 0) (φ : Sp4OctagonGroup N →* H) (hφ : Function.Injective φ) :
    ¬ Collision.Diffuse H := by
  have hoct := spOctGen_isB2Octagon (n := 2) le_rfl hN
  have hrels : ∀ r ∈ octagonRelators (fun _ => N) (fun _ => N ^ 2) (fun _ => 2 * N),
      FreeGroup.lift (spOctGen (n := 2) le_rfl N) r = 1 := by
    have hof : ∀ x : ZMod 8,
        FreeGroup.lift (spOctGen (n := 2) le_rfl N) (FreeGroup.of x) =
          spOctGen (n := 2) le_rfl N x := fun x => by simp
    rintro r (((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · simp only [map_mul, map_inv, hof]; rw [(hoct.comm_adj i).eq]; simp [mul_assoc]
    · simp only [map_mul, map_inv, hof]; rw [(hoct.comm_long j).eq]; simp [mul_assoc]
    · simp only [map_mul, map_inv, map_zpow, hof]
      rw [hoct.conj_short j, mul_assoc (spOctGen _ N (longIdx j + 1)), ← zpow_add,
        add_neg_cancel, zpow_zero, mul_one, mul_inv_cancel]
    · simp only [map_mul, map_inv, map_zpow, hof]
      rw [hoct.conj_long j, mul_assoc (spOctGen _ N (longIdx j) * spOctGen _ N (longIdx j + 1) ^ N),
        ← zpow_add, add_neg_cancel, zpow_zero, mul_one,
        mul_assoc (spOctGen _ N (longIdx j)), ← zpow_add, add_neg_cancel, zpow_zero, mul_one,
        mul_inv_cancel]
  let ψ : Sp4OctagonGroup N →* Matrix.symplecticGroup (Fin 2) ℤ := PresentedGroup.toGroup hrels
  refine octagonGroup_hom_not_diffuse (fun _ => by ring) (fun _ => hN)
    (fun _ => mul_ne_zero (by norm_num) hN) φ ⟨0, fun heq => ?_⟩
  have h0 : PresentedGroup.of (0 : ZMod 8) = (1 : Sp4OctagonGroup N) :=
    hφ (heq.trans (map_one φ).symm)
  have hne := spOctGen_inf_order (n := 2) le_rfl hN 0 1 one_ne_zero
  rw [zpow_one] at hne
  exact hne (by simpa [ψ, PresentedGroup.toGroup.of] using congrArg ψ h0)

/-- Lift a `B₂` octagon in `Sp_{2n}(ℤ)` whose generators lie in a subgroup `H` into `H`. -/
private lemma subgroup_exists_ravel_of_spOct {n : ℕ} (hn : 2 ≤ n)
    (H : Subgroup (Matrix.symplecticGroup (Fin n) ℤ)) {N : ℕ} (hN : 1 ≤ N)
    (hmem : ∀ i : ZMod 8, spOctGen hn (N : ℤ) i ∈ H) :
    ∃ A : Finset H, Collision.IsRavel A ∧ A.card ≤ 1152 * Nat.log 2 N + 4896 := by
  have hNZ : (N : ℤ) ≠ 0 := by omega
  have hoctSp := spOctGen_isB2Octagon hn hNZ
  have hinfSp := spOctGen_inf_order hn hNZ
  let s : ZMod 8 → H := fun i => ⟨spOctGen hn (N : ℤ) i, hmem i⟩
  have hoct : IsB2Octagon s (fun _ => (N : ℤ)) (fun _ => (N : ℤ) ^ 2) (fun _ => 2 * (N : ℤ)) :=
    ⟨fun i => Subtype.ext (hoctSp.comm_adj i).eq,
     fun j => Subtype.ext (hoctSp.comm_long j).eq,
     fun j => Subtype.ext (hoctSp.conj_short j),
     fun j => Subtype.ext (hoctSp.conj_long j),
     fun _ => by ring, fun _ => hNZ, fun _ => mul_ne_zero (by norm_num) hNZ,
     let ⟨i, hi⟩ := hoctSp.nontrivial; ⟨i, fun h1 => hi (congrArg Subtype.val h1)⟩⟩
  have hinf : ∀ i : ZMod 8, ∀ m : ℤ, m ≠ 0 → s i ^ m ≠ 1 := fun i m hm h1 =>
    hinfSp i m hm (by simpa [s] using congrArg Subtype.val h1)
  rcases b2Octagon_exists_ravel hoct hinf with ⟨A, hA, hcard⟩
  have hmax : max ((N : ℤ)).natAbs (2 * (N : ℤ)).natAbs = 2 * N := by
    rw [Int.natAbs_natCast, Int.natAbs_mul]; simp; omega
  have hsup : (Finset.univ.sup fun _ : ZMod 4 =>
      max ((N : ℤ)).natAbs (2 * (N : ℤ)).natAbs) = 2 * N :=
    le_antisymm (Finset.sup_le fun _ _ => hmax.le)
      (hmax ▸ Finset.le_sup (f := fun _ : ZMod 4 =>
        max ((N : ℤ)).natAbs (2 * (N : ℤ)).natAbs) (Finset.mem_univ 0))
  rw [hsup, mul_comm 2 N, Nat.log_mul_base (by norm_num) (by omega)] at hcard
  exact ⟨A, hA, by omega⟩

/-- For every `n ≥ 2` and `N ≥ 1`, the principal congruence subgroup `SpGamma n N ≤ Sp_{2n}(ℤ)`
contains a ravel of cardinality at most `1152 * Nat.log 2 N + 4896`. -/
theorem spGamma_exists_ravel {n N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N) :
    ∃ A : Finset (SpGamma n N), Collision.IsRavel A ∧
      A.card ≤ 1152 * Nat.log 2 N + 4896 :=
  subgroup_exists_ravel_of_spOct hn (SpGamma n N) hN (spOctGen_mem_spGamma hn)

private lemma exists_pow_mem_of_finiteIndex {G : Type*} [Group G] (H : Subgroup G)
    [H.FiniteIndex] (g : G) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ H.index ∧ g ^ d ∈ H := by
  have hfin : Finite (G ⧸ H) :=
    Nat.finite_of_card_ne_zero (by simpa [Subgroup.index] using Subgroup.index_ne_zero_of_finite (H := H))
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  have hlt : Fintype.card (G ⧸ H) < Fintype.card (Fin (H.index + 1)) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; change H.index < H.index + 1; omega
  obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (H.index + 1) => ((g ^ (k : ℕ) : G) : G ⧸ H)) hlt
  have hstep : ∀ u v : Fin (H.index + 1), u.val < v.val →
      ((g ^ (u : ℕ) : G) : G ⧸ H) = ((g ^ (v : ℕ) : G) : G ⧸ H) →
      ∃ d : ℕ, 1 ≤ d ∧ d ≤ H.index ∧ g ^ d ∈ H := fun u v huv heq' => by
    refine ⟨v.val - u.val, by omega, by omega, ?_⟩
    have hmem : (g ^ u.val)⁻¹ * g ^ v.val ∈ H := QuotientGroup.eq.mp heq'
    have hpow : (g ^ u.val)⁻¹ * g ^ v.val = g ^ (v.val - u.val) := by
      have hv : v.val = u.val + (v.val - u.val) := (Nat.add_sub_of_le huv.le).symm
      conv_lhs => rw [hv]
      rw [pow_add, inv_mul_cancel_left]
    rwa [hpow] at hmem
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
  · exact hstep a b h heq
  · exact hstep b a h heq.symm

/-- For every `n ≥ 2`, every finite-index subgroup `H ≤ Sp_{2n}(ℤ)` contains a ravel of
cardinality at most `1152 * Nat.log 2 (H.index ^ 8) + 4896`. -/
theorem sp_finiteIndex_exists_ravel {n : ℕ} (hn : 2 ≤ n)
    (H : Subgroup (Matrix.symplecticGroup (Fin n) ℤ)) [H.FiniteIndex] :
    ∃ A : Finset H, Collision.IsRavel A ∧
      A.card ≤ 1152 * Nat.log 2 (H.index ^ 8) + 4896 := by
  choose d hd_pos hd_le hd_mem using fun i : ZMod 8 =>
    exists_pow_mem_of_finiteIndex H (spOctGen hn 1 i)
  let N : ℕ := ∏ i : ZMod 8, d i
  have hN_pos : 1 ≤ N := Finset.one_le_prod fun i _ => hd_pos i
  have hN_le : N ≤ H.index ^ 8 :=
    (Finset.prod_le_prod fun i _ => hd_le i).trans (by simp)
  have hmem : ∀ i : ZMod 8, spOctGen hn (N : ℤ) i ∈ H := fun i => by
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
    have hpow : spOctGen hn (N : ℤ) i = ((spOctGen hn 1 i) ^ d i) ^ q := by
      rw [← pow_mul, ← zpow_natCast, spOctGen_zpow, mul_one]; dsimp only [N]; rw [hq]
    exact hpow ▸ H.pow_mem (hd_mem i) q
  obtain ⟨A, hA, hcard⟩ := subgroup_exists_ravel_of_spOct hn H hN_pos hmem
  exact ⟨A, hA, hcard.trans (by gcongr)⟩

/-- For every `n ≥ 2`, no finite-index subgroup of `Sp_{2n}(ℤ)` is diffuse; in particular,
`Sp_{2n}(ℤ)` is not virtually diffuse. -/
theorem sp_finiteIndex_not_diffuse {n : ℕ} (hn : 2 ≤ n)
    (H : Subgroup (Matrix.symplecticGroup (Fin n) ℤ)) [H.FiniteIndex] :
    ¬ Collision.Diffuse H :=
  let ⟨_, hA, _⟩ := sp_finiteIndex_exists_ravel hn H
  not_diffuse_of_isRavel hA

end Collision.HexGen.Proof