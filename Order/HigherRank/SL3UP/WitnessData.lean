module

public import Order.HigherRank.SL3UP.SubgroupH

/-!
# Symmetric 12-element non-UP witness in `H₀`

Proves `SL3UP.h0_not_uniqueProds`: the torsion-free finite-index subgroup `H₀ ≤ SL₃(ℤ)` fails
Mathlib's `UniqueProds`. A compact integer `3 × 3` matrix record carries the 12-element witness
`A ⊆ H₀` and an explicit `12 × 12` partner table assigning every pair `(i, j)` a distinct pair
`(i', j')` with `A[i'] * A[j'] = A[i] * A[j]`, verified by kernel reduction.
-/

@[expose] public section

namespace SL3UP

/-- Compact integer `3 × 3` matrix representation for fast kernel reduction. -/
private structure Mat3Z where
  (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℤ)
  deriving DecidableEq

private def Mat3Z.mul (x y : Mat3Z) : Mat3Z where
  a00 := x.a00 * y.a00 + x.a01 * y.a10 + x.a02 * y.a20
  a01 := x.a00 * y.a01 + x.a01 * y.a11 + x.a02 * y.a21
  a02 := x.a00 * y.a02 + x.a01 * y.a12 + x.a02 * y.a22
  a10 := x.a10 * y.a00 + x.a11 * y.a10 + x.a12 * y.a20
  a11 := x.a10 * y.a01 + x.a11 * y.a11 + x.a12 * y.a21
  a12 := x.a10 * y.a02 + x.a11 * y.a12 + x.a12 * y.a22
  a20 := x.a20 * y.a00 + x.a21 * y.a10 + x.a22 * y.a20
  a21 := x.a20 * y.a01 + x.a21 * y.a11 + x.a22 * y.a21
  a22 := x.a20 * y.a02 + x.a21 * y.a12 + x.a22 * y.a22

private def Mat3Z.det (x : Mat3Z) : ℤ :=
  x.a00 * (x.a11 * x.a22 - x.a12 * x.a21) -
  x.a01 * (x.a10 * x.a22 - x.a12 * x.a20) +
  x.a02 * (x.a10 * x.a21 - x.a11 * x.a20)

private def Mat3Z.toMatrix (x : Mat3Z) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![x.a00, x.a01, x.a02; x.a10, x.a11, x.a12; x.a20, x.a21, x.a22]

private lemma Mat3Z.toMatrix_injective : Function.Injective Mat3Z.toMatrix := by
  rintro ⟨_, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _, _⟩ h
  have h' : ∀ i j : Fin 3, _ = _ := fun i j => congrFun (congrFun h i) j
  congr
  · exact h' 0 0
  · exact h' 0 1
  · exact h' 0 2
  · exact h' 1 0
  · exact h' 1 1
  · exact h' 1 2
  · exact h' 2 0
  · exact h' 2 1
  · exact h' 2 2

private lemma Mat3Z.toMatrix_mul (x y : Mat3Z) :
    (x.mul y).toMatrix = x.toMatrix * y.toMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Mat3Z.mul, Mat3Z.toMatrix, Matrix.mul_apply, Fin.sum_univ_three]

private lemma Mat3Z.det_toMatrix (x : Mat3Z) : x.toMatrix.det = x.det := by
  rw [Matrix.det_fin_three]; simp [Mat3Z.toMatrix, Mat3Z.det]; ring

/-- The 12 symmetric witness matrices in `H₀`. -/
private def witnessArr : Fin 12 → Mat3Z
  | 0  => ⟨-3, -4, 0, -2, -3, 0, -4, -4,  1⟩
  | 1  => ⟨-3,  4, 0,  2, -3, 0,  4, -4,  1⟩
  | 2  => ⟨-1,  0, 0,  0,  1, 0, -2, -4, -1⟩
  | 3  => ⟨-1,  0, 0,  0,  1, 0, -2,  4, -1⟩
  | 4  => ⟨-1,  0, 0,  0,  1, 0,  2, -4, -1⟩
  | 5  => ⟨-1,  0, 0,  0,  1, 0,  2,  4, -1⟩
  | 6  => ⟨ 1,  0, 0,  0,  1, 0, -4, -4,  1⟩
  | 7  => ⟨ 1,  0, 0,  0,  1, 0,  0, -4,  1⟩
  | 8  => ⟨ 1,  0, 0,  0,  1, 0,  0,  4,  1⟩
  | 9  => ⟨ 1,  0, 0,  0,  1, 0,  4, -4,  1⟩
  | 10 => ⟨ 3, -4, 0,  2, -3, 0,  2, -4, -1⟩
  | 11 => ⟨ 3,  4, 0, -2, -3, 0, -2, -4, -1⟩

/-- Explicit collision partner `(i', j') ≠ (i, j)` with `A[i] * A[j] = A[i'] * A[j']`. -/
private def partner : Fin 12 → Fin 12 → Fin 12 × Fin 12
  | 0,  0  => (10, 11) | 0,  1  => ( 9,  9) | 0,  2  => (10,  8) | 0,  3  => (10,  7)
  | 0,  4  => ( 9, 10) | 0,  5  => (10,  6) | 0,  6  => ( 9,  0) | 0,  7  => (10,  5)
  | 0,  8  => (10,  4) | 0,  9  => (10,  3) | 0,  10 => (10,  1) | 0,  11 => ( 9,  2)
  | 1,  0  => ( 6,  6) | 1,  1  => (11, 10) | 1,  2  => ( 6, 11) | 1,  3  => (11,  9)
  | 1,  4  => (11,  8) | 1,  5  => (11,  7) | 1,  6  => (11,  5) | 1,  7  => (11,  3)
  | 1,  8  => (11,  2) | 1,  9  => ( 6,  1) | 1,  10 => ( 6,  4) | 1,  11 => (11,  0)
  | 2,  0  => ( 9, 11) | 2,  1  => ( 7, 10) | 2,  2  => ( 3,  3) | 2,  3  => ( 7,  9)
  | 2,  4  => ( 3,  5) | 2,  5  => ( 4,  3) | 2,  6  => ( 4,  7) | 2,  7  => ( 3,  8)
  | 2,  8  => ( 7,  2) | 2,  9  => ( 9,  3) | 2,  10 => ( 9,  1) | 2,  11 => ( 7,  0)
  | 3,  0  => (11,  6) | 3,  1  => ( 8, 10) | 3,  2  => (11, 11) | 3,  3  => ( 8,  9)
  | 3,  4  => ( 5,  2) | 3,  5  => ( 4,  2) | 3,  6  => ( 5,  7) | 3,  7  => ( 5,  9)
  | 3,  8  => ( 4,  9) | 3,  9  => (11,  1) | 3,  10 => (11,  4) | 3,  11 => ( 8,  0)
  | 4,  0  => ( 7, 11) | 4,  1  => ( 6, 10) | 4,  2  => ( 5,  3) | 4,  3  => ( 6,  9)
  | 4,  4  => ( 5,  5) | 4,  5  => ( 6,  7) | 4,  6  => ( 6,  5) | 4,  7  => ( 5,  8)
  | 4,  8  => ( 6,  2) | 4,  9  => ( 7,  3) | 4,  10 => ( 7,  1) | 4,  11 => ( 6,  0)
  | 5,  0  => ( 8, 11) | 5,  1  => (10,  9) | 5,  2  => ( 8,  8) | 5,  3  => ( 7,  8)
  | 5,  4  => (10, 10) | 5,  5  => ( 6,  8) | 5,  6  => (10,  0) | 5,  7  => ( 8,  5)
  | 5,  8  => ( 6,  3) | 5,  9  => ( 8,  3) | 5,  10 => ( 8,  1) | 5,  11 => (10,  2)
  | 6,  0  => ( 4, 11) | 6,  1  => ( 1,  9) | 6,  2  => ( 7,  4) | 6,  3  => ( 7,  5)
  | 6,  4  => ( 1, 10) | 6,  5  => ( 4,  6) | 6,  6  => ( 1,  0) | 6,  7  => ( 7,  6)
  | 6,  8  => ( 8,  6) | 6,  9  => ( 7,  7) | 6,  10 => ( 4,  1) | 6,  11 => ( 1,  2)
  | 7,  0  => ( 2, 11) | 7,  1  => ( 4, 10) | 7,  2  => ( 9,  4) | 7,  3  => ( 8,  2)
  | 7,  4  => ( 4,  8) | 7,  5  => ( 8,  4) | 7,  6  => ( 4,  5) | 7,  7  => ( 9,  6)
  | 7,  8  => ( 8,  7) | 7,  9  => ( 9,  7) | 7,  10 => ( 2,  1) | 7,  11 => ( 4,  0)
  | 8,  0  => ( 3, 11) | 8,  1  => ( 5, 10) | 8,  2  => ( 9,  5) | 8,  3  => ( 3,  7)
  | 8,  4  => ( 2,  6) | 8,  5  => ( 3,  6) | 8,  6  => ( 4,  4) | 8,  7  => ( 2,  4)
  | 8,  8  => ( 3,  4) | 8,  9  => ( 9,  8) | 8,  10 => ( 3,  1) | 8,  11 => ( 5,  0)
  | 9,  0  => ( 0,  6) | 9,  1  => ( 2, 10) | 9,  2  => ( 0, 11) | 9,  3  => ( 2,  9)
  | 9,  4  => ( 2,  8) | 9,  5  => ( 2,  7) | 9,  6  => ( 2,  5) | 9,  7  => ( 2,  3)
  | 9,  8  => ( 2,  2) | 9,  9  => ( 0,  1) | 9,  10 => ( 0,  4) | 9,  11 => ( 2,  0)
  | 10, 0  => ( 5,  6) | 10, 1  => ( 0, 10) | 10, 2  => ( 5, 11) | 10, 3  => ( 0,  9)
  | 10, 4  => ( 0,  8) | 10, 5  => ( 0,  7) | 10, 6  => ( 0,  5) | 10, 7  => ( 0,  3)
  | 10, 8  => ( 0,  2) | 10, 9  => ( 5,  1) | 10, 10 => ( 5,  4) | 10, 11 => ( 0,  0)
  | 11, 0  => ( 1, 11) | 11, 1  => ( 3,  9) | 11, 2  => ( 1,  8) | 11, 3  => ( 1,  7)
  | 11, 4  => ( 3, 10) | 11, 5  => ( 1,  6) | 11, 6  => ( 3,  0) | 11, 7  => ( 1,  5)
  | 11, 8  => ( 1,  4) | 11, 9  => ( 1,  3) | 11, 10 => ( 1,  1) | 11, 11 => ( 3,  2)

private lemma witness_det : ∀ i : Fin 12, (witnessArr i).det = 1 := by decide
private lemma witness_inj : ∀ i j : Fin 12, witnessArr i = witnessArr j → i = j := by decide
private lemma witness_partner :
    ∀ i j : Fin 12,
      partner i j ≠ (i, j) ∧
      (witnessArr (partner i j).1).mul (witnessArr (partner i j).2) =
        (witnessArr i).mul (witnessArr j) := by
  decide

private def witnessSL3 (i : Fin 12) : SL3Z :=
  ⟨(witnessArr i).toMatrix, by rw [(witnessArr i).det_toMatrix, witness_det i]⟩

private lemma witnessSL3_mem_h0 (i : Fin 12) : witnessSL3 i ∈ H0 := by
  change (mod4Hom (witnessSL3 i)).1 = v0Mat ∨ (mod4Hom (witnessSL3 i)).1 = v1Mat ∨
    (mod4Hom (witnessSL3 i)).1 = v2Mat ∨ (mod4Hom (witnessSL3 i)).1 = v3Mat
  fin_cases i <;> decide

private def witnessH0 (i : Fin 12) : H0 :=
  ⟨witnessSL3 i, witnessSL3_mem_h0 i⟩

private lemma witnessH0_injective : Function.Injective witnessH0 := fun i j h =>
  witness_inj i j (Mat3Z.toMatrix_injective (congrArg (fun x : H0 => x.1.1) h))

/-- `H₀` fails the unique product property, witnessed by a symmetric 12-element subset. -/
theorem h0_not_uniqueProds : ¬ UniqueProds H0 := by
  intro hup
  let A : Finset H0 := Finset.univ.image witnessH0
  have hAne : A.Nonempty := ⟨witnessH0 0, Finset.mem_image_of_mem witnessH0 (Finset.mem_univ 0)⟩
  obtain ⟨_, ha₀, _, hb₀, huniq⟩ := hup.uniqueMul_of_nonempty hAne hAne
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha₀
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb₀
  have hp := witness_partner i j
  have hmul : witnessH0 (partner i j).1 * witnessH0 (partner i j).2 = witnessH0 i * witnessH0 j := by
    apply Subtype.ext; apply Subtype.ext
    change (witnessArr (partner i j).1).toMatrix * (witnessArr (partner i j).2).toMatrix =
      (witnessArr i).toMatrix * (witnessArr j).toMatrix
    rw [← Mat3Z.toMatrix_mul, ← Mat3Z.toMatrix_mul, hp.2]
  obtain ⟨h1, h2⟩ := huniq (Finset.mem_image_of_mem witnessH0 (Finset.mem_univ _))
    (Finset.mem_image_of_mem witnessH0 (Finset.mem_univ _)) hmul
  exact hp.1 (Prod.ext (witnessH0_injective h1) (witnessH0_injective h2))

end SL3UP