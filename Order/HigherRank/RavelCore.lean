module
public import Order.HigherRank.Congruence
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

/-!
# Core ravel checker for `Γ(3) ≤ SL₃(ℤ)`

Defines a compact `Int`-entry `3 × 3` matrix representation `Mat3` with explicit
determinant, multiplication, and adjugate, bridges `Mat3` to `HigherRank.Gamma3`,
and proves that any nonempty binary tree of `Mat3` witnesses passing `checkTree`
refutes `HigherRank.Diffuse HigherRank.Gamma3`.
-/

@[expose] public section
namespace HigherRank.Ravel

/-- Explicit 3×3 integer matrix for fast kernel-checked arithmetic. -/
@[ext]
structure Mat3 where
  a00 : Int
  a01 : Int
  a02 : Int
  a10 : Int
  a11 : Int
  a12 : Int
  a20 : Int
  a21 : Int
  a22 : Int
  deriving DecidableEq, Repr

/-- Structural equality test on `Mat3`. -/
def Mat3.beq (x y : Mat3) : Bool :=
  (x.a00 == y.a00) && (x.a01 == y.a01) && (x.a02 == y.a02) &&
  (x.a10 == y.a10) && (x.a11 == y.a11) && (x.a12 == y.a12) &&
  (x.a20 == y.a20) && (x.a21 == y.a21) && (x.a22 == y.a22)

lemma Mat3.beq_eq_true_iff (x y : Mat3) : x.beq y = true ↔ x = y := by
  cases x; cases y
  simp [Mat3.beq, Mat3.mk.injEq, and_assoc]

/-- Identity `3 × 3` integer matrix. -/
def Mat3.one : Mat3 :=
  ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩

/-- Determinant of a `Mat3`. -/
def Mat3.det (m : Mat3) : Int :=
  m.a00 * (m.a11 * m.a22 - m.a12 * m.a21) -
  m.a01 * (m.a10 * m.a22 - m.a12 * m.a20) +
  m.a02 * (m.a10 * m.a21 - m.a11 * m.a20)

/-- Product of two `Mat3` matrices. -/
def Mat3.mul (x y : Mat3) : Mat3 :=
  { a00 := x.a00 * y.a00 + x.a01 * y.a10 + x.a02 * y.a20
    a01 := x.a00 * y.a01 + x.a01 * y.a11 + x.a02 * y.a21
    a02 := x.a00 * y.a02 + x.a01 * y.a12 + x.a02 * y.a22
    a10 := x.a10 * y.a00 + x.a11 * y.a10 + x.a12 * y.a20
    a11 := x.a10 * y.a01 + x.a11 * y.a11 + x.a12 * y.a21
    a12 := x.a10 * y.a02 + x.a11 * y.a12 + x.a12 * y.a22
    a20 := x.a20 * y.a00 + x.a21 * y.a10 + x.a22 * y.a20
    a21 := x.a20 * y.a01 + x.a21 * y.a11 + x.a22 * y.a21
    a22 := x.a20 * y.a02 + x.a21 * y.a12 + x.a22 * y.a22 }

/-- Classical adjugate of a `Mat3` (equals the inverse when `det = 1`). -/
def Mat3.adj (m : Mat3) : Mat3 :=
  { a00 := m.a11 * m.a22 - m.a12 * m.a21
    a01 := -(m.a01 * m.a22 - m.a02 * m.a21)
    a02 := m.a01 * m.a12 - m.a02 * m.a11
    a10 := -(m.a10 * m.a22 - m.a12 * m.a20)
    a11 := m.a00 * m.a22 - m.a02 * m.a20
    a12 := -(m.a00 * m.a12 - m.a02 * m.a10)
    a20 := m.a10 * m.a21 - m.a11 * m.a20
    a21 := -(m.a00 * m.a21 - m.a01 * m.a20)
    a22 := m.a00 * m.a11 - m.a01 * m.a10 }

/-- Boolean membership test for `Γ(3)`: `det = 1` and `m ≡ I (mod 3)`. -/
def Mat3.isGamma3 (m : Mat3) : Bool :=
  (m.det == 1) &&
  ((m.a00 - 1) % 3 == 0) && (m.a01 % 3 == 0) && (m.a02 % 3 == 0) &&
  (m.a10 % 3 == 0) && ((m.a11 - 1) % 3 == 0) && (m.a12 % 3 == 0) &&
  (m.a20 % 3 == 0) && (m.a21 % 3 == 0) && ((m.a22 - 1) % 3 == 0)

lemma Mat3.det_of_isGamma3 {m : Mat3} (hm : m.isGamma3 = true) : m.det = 1 := by
  simp only [Mat3.isGamma3, Bool.and_eq_true, beq_iff_eq] at hm
  exact hm.1.1.1.1.1.1.1.1.1

lemma Mat3.mul_adj (m : Mat3) (h : m.det = 1) : m.mul m.adj = Mat3.one := by
  cases m
  simp only [Mat3.mul, Mat3.adj, Mat3.one, Mat3.det] at h ⊢
  congr 1 <;> (try rw [← h]) <;> ring

/-- Conversion from `Mat3` to Mathlib's `Matrix (Fin 3) (Fin 3) ℤ`. -/
def Mat3.toMatrix (m : Mat3) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j =>
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => m.a00
    | ⟨0, _⟩, ⟨1, _⟩ => m.a01
    | ⟨0, _⟩, ⟨2, _⟩ => m.a02
    | ⟨1, _⟩, ⟨0, _⟩ => m.a10
    | ⟨1, _⟩, ⟨1, _⟩ => m.a11
    | ⟨1, _⟩, ⟨2, _⟩ => m.a12
    | ⟨2, _⟩, ⟨0, _⟩ => m.a20
    | ⟨2, _⟩, ⟨1, _⟩ => m.a21
    | ⟨2, _⟩, ⟨2, _⟩ => m.a22

lemma Mat3.toMatrix_injective : Function.Injective Mat3.toMatrix := by
  intro x y h
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h02 := congrFun (congrFun h 0) 2
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  have h12 := congrFun (congrFun h 1) 2
  have h20 := congrFun (congrFun h 2) 0
  have h21 := congrFun (congrFun h 2) 1
  have h22 := congrFun (congrFun h 2) 2
  cases x; cases y
  simp only [Mat3.toMatrix] at h00 h01 h02 h10 h11 h12 h20 h21 h22
  congr

lemma Mat3.toMatrix_one : Mat3.one.toMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma Mat3.toMatrix_mul (x y : Mat3) :
    (x.mul y).toMatrix = x.toMatrix * y.toMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Mat3.mul, Mat3.toMatrix, Matrix.mul_apply, Fin.sum_univ_three]

lemma Mat3.toMatrix_det (m : Mat3) : m.toMatrix.det = m.det := by
  rw [Matrix.det_fin_three]
  simp only [Mat3.toMatrix, Mat3.det]
  ring

private lemma intCast_zmod3_eq_zero {a : Int} (h : a % 3 = 0) : (a : ZMod 3) = 0 := by
  have h1 : a = 3 * (a / 3) := by omega
  rw [h1]
  push_cast
  have h3 : (3 : ZMod 3) = 0 := by decide
  rw [h3, zero_mul]

private lemma intCast_zmod3_eq_one {a : Int} (h : (a - 1) % 3 = 0) : (a : ZMod 3) = 1 := by
  have h1 : a = 1 + 3 * ((a - 1) / 3) := by omega
  rw [h1]
  push_cast
  have h3 : (3 : ZMod 3) = 0 := by decide
  rw [h3, zero_mul, add_zero]

/-- Lift a determinant-1 `Mat3` to `SL₃(ℤ)`. -/
def Mat3.toSL3Z (m : Mat3) (hdet : m.det = 1) : HigherRank.SL3Z :=
  ⟨m.toMatrix, by rw [Mat3.toMatrix_det, hdet]⟩

lemma Mat3.toSL3Z_mem_gamma3 (m : Mat3) (hm : m.isGamma3 = true) :
    m.toSL3Z (Mat3.det_of_isGamma3 hm) ∈ HigherRank.Gamma3 := by
  rw [HigherRank.Gamma3, MonoidHom.mem_ker]
  apply Subtype.ext
  ext i j
  change (m.toMatrix i j : ZMod 3) = (1 : Matrix (Fin 3) (Fin 3) (ZMod 3)) i j
  simp only [Mat3.isGamma3, Bool.and_eq_true, beq_iff_eq] at hm
  rcases hm with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, h00⟩, h01⟩, h02⟩, h10⟩, h11⟩, h12⟩, h20⟩, h21⟩, h22⟩
  fin_cases i <;> fin_cases j <;> simp only [Mat3.toMatrix, Matrix.one_apply]
  · simpa using intCast_zmod3_eq_one h00
  · simpa using intCast_zmod3_eq_zero h01
  · simpa using intCast_zmod3_eq_zero h02
  · simpa using intCast_zmod3_eq_zero h10
  · simpa using intCast_zmod3_eq_one h11
  · simpa using intCast_zmod3_eq_zero h12
  · simpa using intCast_zmod3_eq_zero h20
  · simpa using intCast_zmod3_eq_zero h21
  · simpa using intCast_zmod3_eq_one h22

/-- Lift a `Mat3` satisfying `isGamma3` into `HigherRank.Gamma3`. -/
def Mat3.toGamma3 (m : Mat3) (hm : m.isGamma3 = true) : HigherRank.Gamma3 :=
  ⟨m.toSL3Z (Mat3.det_of_isGamma3 hm), m.toSL3Z_mem_gamma3 hm⟩

lemma Mat3.toGamma3_injective {x y : Mat3} {hx : x.isGamma3 = true} {hy : y.isGamma3 = true}
    (h : x.toGamma3 hx = y.toGamma3 hy) : x = y := by
  apply Mat3.toMatrix_injective
  have h1 : (x.toGamma3 hx).1.1 = (y.toGamma3 hy).1.1 :=
    congrArg (fun g : HigherRank.Gamma3 => g.1.1) h
  simpa [Mat3.toGamma3, Mat3.toSL3Z] using h1

lemma Mat3.adj_det_one {m : Mat3} (h : m.det = 1) : m.adj.det = 1 := by
  have h1 : (m.mul m.adj).toMatrix.det = 1 := by
    rw [Mat3.mul_adj m h, Mat3.toMatrix_one, Matrix.det_one]
  rw [Mat3.toMatrix_mul, Matrix.det_mul, Mat3.toMatrix_det, Mat3.toMatrix_det, h, one_mul] at h1
  exact h1

lemma Mat3.toGamma3_midpoint {x y z : Mat3}
    (hx : x.isGamma3 = true) (hy : y.isGamma3 = true) (hz : z.isGamma3 = true)
    (hmid : (x.mul y.adj).mul x = z) :
    x.toGamma3 hx * (y.toGamma3 hy)⁻¹ * x.toGamma3 hx = z.toGamma3 hz := by
  have hydet : y.det = 1 := Mat3.det_of_isGamma3 hy
  let yInvSL : HigherRank.SL3Z := y.adj.toSL3Z (Mat3.adj_det_one hydet)
  have hy_mul : (y.toGamma3 hy).1 * yInvSL = 1 := by
    apply Subtype.ext
    change y.toMatrix * y.adj.toMatrix = 1
    rw [← Mat3.toMatrix_mul, Mat3.mul_adj y hydet, Mat3.toMatrix_one]
  have hy_inv : ((y.toGamma3 hy)⁻¹).1 = yInvSL := by
    change ((y.toGamma3 hy).1)⁻¹ = yInvSL
    exact inv_eq_of_mul_eq_one_right hy_mul
  apply Subtype.ext
  apply Subtype.ext
  change (x.toGamma3 hx).1.1 * ((y.toGamma3 hy)⁻¹).1.1 * (x.toGamma3 hx).1.1 = z.toMatrix
  rw [hy_inv]
  change x.toMatrix * y.adj.toMatrix * x.toMatrix = z.toMatrix
  rw [← Mat3.toMatrix_mul, ← Mat3.toMatrix_mul, hmid]

/-- Witness entry: matrix `x` with binary tree paths to partner `y` and midpoint `z = x y⁻¹ x`. -/
abbrev Entry := Mat3 × List Bool × List Bool

/-- Binary tree for O(log N) kernel lookups without `Nat` recursion. -/
inductive BTree (α : Type) where
  | empty : BTree α
  | leaf : α → BTree α
  | node : BTree α → BTree α → BTree α

def BTree.toList {α : Type} : BTree α → List α
  | .empty => []
  | .leaf x => [x]
  | .node l r => l.toList ++ r.toList

def BTree.getMat : BTree Entry → List Bool → Option Mat3
  | .leaf (x, _, _), [] => some x
  | .node l _, false :: bs => l.getMat bs
  | .node _ r, true :: bs => r.getMat bs
  | _, _ => none

def BTree.isNonempty {α : Type} : BTree α → Bool
  | .empty => false
  | .leaf _ => true
  | .node l r => l.isNonempty || r.isNonempty

lemma BTree.mem_toList_of_getMat {t : BTree Entry} {bs : List Bool} {y : Mat3}
    (h : t.getMat bs = some y) : y ∈ t.toList.map Prod.fst := by
  induction t generalizing bs with
  | empty => simp [BTree.getMat] at h
  | leaf e =>
    rcases e with ⟨x, py, pz⟩
    cases bs with
    | nil =>
      simp [BTree.getMat] at h
      simp [BTree.toList, h]
    | cons b bs => simp [BTree.getMat] at h
  | node l r ihl ihr =>
    cases bs with
    | nil => simp [BTree.getMat] at h
    | cons b bs =>
      cases b
      · simp only [BTree.getMat] at h
        simp only [BTree.toList, List.map_append, List.mem_append]
        exact Or.inl (ihl h)
      · simp only [BTree.getMat] at h
        simp only [BTree.toList, List.map_append, List.mem_append]
        exact Or.inr (ihr h)

lemma BTree.nonempty_toList_of_isNonempty {α : Type} {t : BTree α}
    (h : t.isNonempty = true) : ∃ e, e ∈ t.toList := by
  induction t with
  | empty => simp [BTree.isNonempty] at h
  | leaf e => exact ⟨e, by simp [BTree.toList]⟩
  | node l r ihl ihr =>
    simp only [BTree.isNonempty, Bool.or_eq_true] at h
    rcases h with hl | hr
    · obtain ⟨e, he⟩ := ihl hl
      exact ⟨e, by simp [BTree.toList, he]⟩
    · obtain ⟨e, he⟩ := ihr hr
      exact ⟨e, by simp [BTree.toList, he]⟩

/-- Check every leaf `(x, py, pz)` of `t` against the root tree `root`:
`x ∈ Γ(3)`, `root[py] = some y`, `root[pz] = some z`, `x ≠ y`, and `x * y⁻¹ * x = z`. -/
def checkTree (root : BTree Entry) : BTree Entry → Bool
  | .empty => true
  | .leaf (x, py, pz) =>
    x.isGamma3 &&
    match root.getMat py, root.getMat pz with
    | some y, some z => (!(x.beq y)) && ((x.mul y.adj).mul x).beq z
    | _, _ => false
  | .node l r => checkTree root l && checkTree root r

lemma checkTree_sound {root t : BTree Entry} (h : checkTree root t = true) :
    ∀ x ∈ t.toList.map Prod.fst,
      x.isGamma3 = true ∧
      ∃ y z,
        y ∈ root.toList.map Prod.fst ∧
        z ∈ root.toList.map Prod.fst ∧
        x ≠ y ∧
        (x.mul y.adj).mul x = z := by
  induction t with
  | empty =>
    intro x hx
    simp [BTree.toList] at hx
  | leaf e =>
    rcases e with ⟨x₀, py, pz⟩
    intro x hx
    simp only [BTree.toList, List.map_cons, List.map_nil, List.mem_singleton] at hx
    subst hx
    simp only [checkTree, Bool.and_eq_true] at h
    rcases h with ⟨hgam, hmatch⟩
    refine ⟨hgam, ?_⟩
    cases hy : root.getMat py with
    | none => simp [hy] at hmatch
    | some y =>
      cases hz : root.getMat pz with
      | none => simp [hy, hz] at hmatch
      | some z =>
        simp only [hy, hz, Bool.and_eq_true, Bool.not_eq_true'] at hmatch
        refine ⟨y, z, BTree.mem_toList_of_getMat hy, BTree.mem_toList_of_getMat hz, ?_, ?_⟩
        · intro heq
          have hbeq : x.beq y = true := (Mat3.beq_eq_true_iff x y).mpr heq
          rw [hbeq] at hmatch
          exact Bool.false_ne_true hmatch.1.symm
        · exact (Mat3.beq_eq_true_iff _ _).mp hmatch.2
  | node l r ihl ihr =>
    simp only [checkTree, Bool.and_eq_true] at h
    intro x hx
    simp only [BTree.toList, List.map_append, List.mem_append] at hx
    rcases hx with hl | hr
    · exact ihl h.1 x hl
    · exact ihr h.2 x hr

/-- Any nonempty witness tree passing `checkTree` proves `¬ Diffuse Gamma3`. -/
theorem not_diffuse_of_checkTree (root : BTree Entry)
    (hcheck : checkTree root root = true)
    (hne : root.isNonempty = true) :
    ¬ HigherRank.Diffuse HigherRank.Gamma3 := by
  intro hdiff
  have hsound := checkTree_sound hcheck
  let L : List Mat3 := root.toList.map Prod.fst
  have hall : ∀ m ∈ L, m.isGamma3 = true := fun m hm => (hsound m hm).1
  let A : Finset HigherRank.Gamma3 :=
    (L.attach.map (fun ⟨m, hm⟩ => m.toGamma3 (hall m hm))).toFinset
  have hA_mem : ∀ (m : Mat3) (hm : m ∈ L), m.toGamma3 (hall m hm) ∈ A := by
    intro m hm
    rw [List.mem_toFinset, List.mem_map]
    exact ⟨⟨m, hm⟩, List.mem_attach _ _, rfl⟩
  have hA_ne : A.Nonempty := by
    obtain ⟨e, he⟩ := BTree.nonempty_toList_of_isNonempty hne
    have hm : e.1 ∈ L := List.mem_map_of_mem he
    exact ⟨e.1.toGamma3 (hall e.1 hm), hA_mem e.1 hm⟩
  obtain ⟨a, haA, haExt⟩ := hdiff A hA_ne
  rw [List.mem_toFinset, List.mem_map] at haA
  obtain ⟨⟨x, hxL⟩, _, rfl⟩ := haA
  obtain ⟨_, y, z, hyL, hzL, hxy, hmid⟩ := hsound x hxL
  let X := x.toGamma3 (hall x hxL)
  let Y := y.toGamma3 (hall y hyL)
  let Z := z.toGamma3 (hall z hzL)
  let g : HigherRank.Gamma3 := Y * X⁻¹
  have hg_ne : g ≠ 1 := by
    intro hg1
    have hYX : Y = X := mul_inv_eq_one.mp hg1
    exact hxy (Mat3.toGamma3_injective hYX.symm)
  have hga : g * X ∈ A := by
    have : g * X = Y := by simp [g]
    rw [this]
    exact hA_mem y hyL
  have hgia : g⁻¹ * X ∈ A := by
    have h1 : g⁻¹ * X = X * Y⁻¹ * X := by
      simp [g, mul_inv_rev, mul_assoc]
    rw [h1, Mat3.toGamma3_midpoint (hall x hxL) (hall y hyL) (hall z hzL) hmid]
    exact hA_mem z hzL
  rcases haExt g hg_ne with h1 | h2
  · exact h1 hga
  · exact h2 hgia

end HigherRank.Ravel
end
