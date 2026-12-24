module

public import Mathlib

@[expose] public section

/- Standalone statements for comparison. The proof library is imported only by Solution. -/
namespace Fibres
open Finset
noncomputable section

variable {G : Type} [Group G]

/-- A strict total order invariant under left translation exists. -/
def Left (G : Type) [Group G] : Prop :=
  ∃ r : G → G → Prop, IsStrictTotalOrder G r ∧ ∀ a x y, r (a * x) (a * y) ↔ r x y

/-- Every nontrivial finitely generated subgroup has infinite abelianization. -/
def Local (G : Type) [Group G] : Prop :=
  ∀ K : Subgroup G, Group.FG K → Nontrivial K → Infinite (Abelianization K)

/-- Both neighbours of `x` along a group element lie in `A` only for the identity. -/
def Extreme (A : Finset G) (x : G) : Prop :=
  ∀ g : G, x * g ∈ A → x * g⁻¹ ∈ A → g = 1

/-- Right neighbours. Inverting the whole set exchanges the conventions. -/
def Diffuse (G : Type) [Group G] : Prop :=
  ∀ A : Finset G, A.Nonempty → ∃ x ∈ A, ∃ y ∈ A, Extreme A x ∧ Extreme A y ∧
    (1 < A.card → x ≠ y)

/-- The inverse image of the torsion subgroup of the abelianization. -/
def radical (G : Type) [Group G] : Subgroup G :=
  (CommGroup.torsion (Abelianization G)).comap Abelianization.of

/-- The group becomes trivial after `k` iterations of `radical`. -/
def Ends : (k : ℕ) → (G : Type) → [Group G] → Prop
  | 0, G, _ => Subsingleton G
  | k + 1, G, _ => Ends k (radical G)

end

end Fibres

/-! CARAT min.88.1.1.15 in quarter-lattice units. The linear part
is r^i a^j with a the first generator and r = a b. -/
namespace Carat
noncomputable section

/-- The dihedral group of order eight, in the normal form `r ^ i * a ^ j`. -/
structure H where
  /-- Rotation exponent modulo four. -/
  i : Fin 4
  /-- Whether the normal form ends in a reflection. -/
  j : Bool
  deriving DecidableEq, Fintype, Inhabited

instance : Group H where
  one := ⟨0, false⟩
  mul h k := ⟨h.i + (if h.j then -k.i else k.i), h.j ^^ k.j⟩
  inv h := ⟨if h.j then h.i else -h.i, h.j⟩
  one_mul := by decide +kernel
  mul_one := by decide +kernel
  mul_assoc := by decide +kernel
  inv_mul_cancel := by decide +kernel

/-- Coordinate indices for the five-dimensional lattice. -/
abbrev P := Fin 5

/-- Integer vectors in quarter-lattice units. -/
abbrev V := P → ℤ

/-- The first reflecting generator of the point group. -/
def a : H := ⟨0, true⟩

/-- The second reflection, chosen so that `a * b = r`. -/
def b : H := ⟨3, true⟩

/-- The rotation of order four. -/
def r : H := ⟨1, false⟩

/-- Source coordinate of the signed permutation attached to `h`. -/
def src (h : H) (j : P) : P :=
  if j.val < 2 ∧ (decide (h.i.val % 2 = 1) ^^ h.j) then 1 - j else j

/-- Sign of the output coordinate `j` under the action of `h`. -/
def sign (h : H) (j : P) : ℤ :=
  match j with
  | 0 => if h.i = 1 ∨ h.i = 2 then -1 else 1
  | 1 => if h.i = 2 ∨ h.i = 3 then -1 else 1
  | 2 => if h.i.val % 2 = 1 then -1 else 1
  | 3 => if h.j then -1 else 1
  | 4 => if (decide (h.i.val % 2 = 1) ^^ h.j) then -1 else 1

/-- A representative of the translation part modulo four. -/
def shift (h : H) : V :=
  let m := h.i.val
  let t := h.j.toNat
  ![(2 * (m / 2) : ℕ), (2 * (((m + 1) / 2)%2) : ℕ), (2 * ((m + t)%2) : ℕ),
    ((m + t)%4 : ℕ), (2 * (m % 2) : ℕ)]

/-- The linear action of the point group by signed permutations. -/
def R (h : H) : V →+ V where
  toFun x j := sign h j * x (src h j)
  map_zero' := by funext; simp
  map_add' := by intros; funext; simp [mul_add]

set_option maxHeartbeats 2000000 in
theorem table : ∀ h k : H, ∀ j : P,
    src (h * k) j = src k (src h j) ∧
    sign (h * k) j = sign h j * sign k (src h j) ∧
    (shift (h * k) j) % 4 = (sign h j * shift k (src h j) + shift h j) % 4 := by
  decide +kernel

theorem idR (x : V) : R 1 x = x := by
  funext i
  change sign 1 i * x (src 1 i) = _
  obtain ⟨p, q⟩ := (by decide +kernel : ∀ j, sign 1 j = 1 ∧ src 1 j = j) i
  rw [p, q, one_mul]

theorem rot (h k : H) (x : V) : R (h * k) x = R h (R k x) := by
  funext i
  change sign (h * k) i * x (src (h * k) i) = sign h i * (sign k (src h i) * x (src k (src h i)))
  rw [(table h k i).1, (table h k i).2.1, mul_assoc]

/-- The translation part has the residue prescribed by `h`. -/
def Ok (h : H) (x : V) : Prop := ∀ i, x i % 4 = shift h i % 4

theorem ok_mul {h k : H} {x y : V} (p : Ok h x) (q : Ok k y) :
    Ok (h * k) (R h y + x) := by
  intro i
  change (sign h i * y (src h i) + x i) % 4 = _
  rw [(table h k i).2.2, Int.add_emod, Int.mul_emod, p, q, ← Int.mul_emod, ← Int.add_emod]

theorem zshift (i) : shift 1 i = 0 := (by decide +kernel : ∀ j, shift 1 j = 0) i

theorem ok_inv {h : H} {x : V} (p : Ok h x) : Ok h⁻¹ (-R h⁻¹ x) := by
  have t := ok_mul (h := h⁻¹) (x := shift h⁻¹) (fun _ => rfl) p
  rw [inv_mul_cancel] at t
  intro i
  have e := t i
  rw [zshift, Pi.add_apply] at e
  rw [Pi.neg_apply]
  omega

/-- The crystallographic group CARAT min.88.1.1.15 in affine coordinates. -/
structure Gamma where
  /-- Linear part. -/
  h : H
  /-- Translation vector in quarter units. -/
  z : V
  ok : Ok h z

@[ext] theorem ext {x y : Gamma} (h : x.h = y.h) (z : x.z = y.z) : x = y := by
  cases x; cases y; congr

instance : Group Gamma where
  one := ⟨1, 0, by intro i; rw [zshift]; rfl⟩
  mul x y := ⟨x.h * y.h, R x.h y.z + x.z, ok_mul x.ok y.ok⟩
  inv x := ⟨x.h⁻¹, -R x.h⁻¹ x.z, ok_inv x.ok⟩
  one_mul x := by apply ext (one_mul _); exact (congrArg (· + 0) (idR x.z)).trans (add_zero x.z)
  mul_one x := by apply ext (mul_one _); exact (congrArg (· + x.z)
      (map_zero (R x.h))).trans (zero_add _)
  inv_mul_cancel x := by apply ext (inv_mul_cancel _); exact add_neg_cancel _
  mul_assoc x y z := by
    apply ext (mul_assoc ..)
    change R (x.h * y.h) z.z + (R x.h y.z + x.z) = R x.h (R y.h z.z + y.z) + x.z
    rw [rot, map_add, add_assoc]

@[simp] theorem mh (x y : Gamma) : (x * y).h = x.h * y.h := rfl
@[simp] theorem mz (x y : Gamma) : (x * y).z = R x.h y.z + x.z := rfl
@[simp] theorem oh : (1 : Gamma).h = 1 := rfl
@[simp] theorem oz : (1 : Gamma).z = 0 := rfl

/-- Projection onto the linear part of an affine transformation. -/
def π : Gamma →* H := MonoidHom.mk' Gamma.h (by intros; rfl)

/-- Lift a point group element using its chosen translation part. -/
def sectionOf (h : H) : Gamma := ⟨h, shift h, fun _ => rfl⟩

/-- Translation by a lattice vector, expressed in quarter units. -/
def tr (v : V) : Gamma :=
  ⟨1, fun i => 4 * v i, by intro i; rw [zshift]; simp⟩

/-- The two lifted reflections together with the full translation lattice. -/
def gen : Set Gamma := insert (sectionOf a) (insert (sectionOf b) (Set.range tr))

end

end Carat

namespace GroupProducts
open Fibres
variable {G : Type} [Group G]

theorem virtually_abelian (A : Subgroup G) [A.FiniteIndex] [IsMulCommutative A] :
    (UniqueProds G ↔ Diffuse G) ∧ (UniqueProds G ↔ Left G) ∧ (UniqueProds G ↔ Local G) := by
  sorry

theorem metabelian [IsMulCommutative (commutator G)] :
    (UniqueProds G ↔ Diffuse G) ∧ (UniqueProds G ↔ Left G) ∧ (UniqueProds G ↔ Local G) := by
  sorry

theorem finite_test {H : Type} [Group H] [Finite H] (π : G →* H) [IsMulCommutative π.ker] :
    UniqueProds G ↔ Ends (Nat.log 2 (Nat.card H) + 1) G := by
  sorry

theorem two_generators [Nontrivial G] [IsMulTorsionFree G]
    [IsMulCommutative (commutator G)] [Finite (Abelianization G)]
    (a b : G) (gen : Subgroup.closure ({a, b} : Set G) = ⊤)
    (n : ℕ) (pos : 0 < n) (kill : ∀ t : Abelianization G, t ^ n = 1) :
    ∃ A B : Finset G, A.Nonempty ∧ B.Nonempty ∧
      A.card ≤ Nat.card (Abelianization G) * n ^ 2 ∧
      ∀ x ∈ A, ∀ y ∈ B, ¬UniqueMul A B x y := by
  sorry

theorem min88 :
    Subgroup.closure Carat.gen = ⊤ ∧
    (∀ x : Carat.Gamma, ∀ m : ℕ, 0 < m → x ^ m = 1 → x = 1) ∧
    ¬UniqueProds Carat.Gamma ∧
    ∃ X Y : Finset Carat.Gamma, X.Nonempty ∧ Y.Nonempty ∧ X.card ≤ 32 ∧
      ∀ x ∈ X, ∀ y ∈ Y, ¬UniqueMul X Y x y := by
  sorry

end GroupProducts
