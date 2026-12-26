module

public import Order.HigherRank.H0Units.Basic
public import Order.HigherRank.SL3UP.WitnessData

/-!
# Non-UP witness for the parabolic subgroup `witnessSubgroup ≤ H₀`

Certifies `¬ UniqueProds witnessSubgroup` using the explicit `12`-element symmetric witness
`witnessElem` defined in `Order.HigherRank.H0Units.Basic` and its `144`-entry collision-partner
table, and re-exports `¬ UniqueProds H0` from `SL3UP.h0_not_uniqueProds`.
-/

@[expose] public section

namespace H0Units

/-- Compact integer `3 × 3` matrix representation for fast kernel reduction. -/
private structure Mat3Z where
  a00 : ℤ
  a01 : ℤ
  a02 : ℤ
  a10 : ℤ
  a11 : ℤ
  a12 : ℤ
  a20 : ℤ
  a21 : ℤ
  a22 : ℤ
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

private def Mat3Z.toMatrix (x : Mat3Z) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![x.a00, x.a01, x.a02; x.a10, x.a11, x.a12; x.a20, x.a21, x.a22]

private lemma Mat3Z.toMatrix_injective : Function.Injective Mat3Z.toMatrix := by
  intro x y h
  cases x; cases y
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h02 := congrFun (congrFun h 0) 2
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  have h12 := congrFun (congrFun h 1) 2
  have h20 := congrFun (congrFun h 2) 0
  have h21 := congrFun (congrFun h 2) 1
  have h22 := congrFun (congrFun h 2) 2
  simp only [Mat3Z.toMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00 h01 h02 h10 h11 h12 h20 h21 h22
  congr

private lemma Mat3Z.toMatrix_mul (x y : Mat3Z) :
    (x.mul y).toMatrix = x.toMatrix * y.toMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Mat3Z.mul, Mat3Z.toMatrix, Matrix.mul_apply, Fin.sum_univ_three]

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

private lemma witnessArr_toMatrix (i : Fin 12) :
    (witnessArr i).toMatrix = (witnessElem i).1.1 := by
  fin_cases i <;> rfl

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

private lemma witness_inj : ∀ i j : Fin 12, witnessArr i = witnessArr j → i = j := by decide

private lemma witness_partner :
    ∀ i j : Fin 12,
      partner i j ≠ (i, j) ∧
      (witnessArr (partner i j).1).mul (witnessArr (partner i j).2) =
        (witnessArr i).mul (witnessArr j) := by
  decide

private lemma witnessElem_injective : Function.Injective witnessElem := by
  intro i j h
  have hm : (witnessArr i).toMatrix = (witnessArr j).toMatrix := by
    rw [witnessArr_toMatrix, witnessArr_toMatrix]
    exact congrArg (fun x : H0 => x.1.1) h
  exact witness_inj i j (Mat3Z.toMatrix_injective hm)

/-- The parabolic witness subgroup `witnessSubgroup ≤ H₀` fails the unique product property. -/
theorem witnessSubgroup_not_uniqueProds_proved : ¬ UniqueProds witnessSubgroup := by
  intro hup
  let w : Fin 12 → witnessSubgroup := fun i => ⟨witnessElem i, Subgroup.subset_closure ⟨i, rfl⟩⟩
  have hw_inj : Function.Injective w := fun i j h =>
    witnessElem_injective (congrArg Subtype.val h)
  let A : Finset witnessSubgroup := Finset.univ.image w
  have hAne : A.Nonempty := ⟨w 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  obtain ⟨a₀, ha₀, b₀, hb₀, huniq⟩ := hup.uniqueMul_of_nonempty hAne hAne
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha₀
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb₀
  let p := partner i j
  have hp := witness_partner i j
  have ha' : w p.1 ∈ A := Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _, rfl⟩
  have hb' : w p.2 ∈ A := Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _, rfl⟩
  have hmul : w p.1 * w p.2 = w i * w j := by
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    change (witnessElem p.1).1.1 * (witnessElem p.2).1.1 =
      (witnessElem i).1.1 * (witnessElem j).1.1
    rw [← witnessArr_toMatrix, ← witnessArr_toMatrix, ← witnessArr_toMatrix, ← witnessArr_toMatrix,
      ← Mat3Z.toMatrix_mul, ← Mat3Z.toMatrix_mul, hp.2]
  obtain ⟨h1, h2⟩ := huniq ha' hb' hmul
  exact hp.1 (Prod.ext (hw_inj h1) (hw_inj h2))

/-- `H₀` fails the unique product property, reusing `SL3UP.h0_not_uniqueProds`. -/
theorem h0_not_uniqueProds_proved : ¬ UniqueProds H0 :=
  SL3UP.h0_not_uniqueProds

end H0Units
