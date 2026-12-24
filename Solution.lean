module

public import Order

@[expose] public section

namespace GroupProducts
open Fibres
variable {G : Type} [Group G]

theorem virtually_abelian (A : Subgroup G) [A.FiniteIndex] [IsMulCommutative A] :
    (UniqueProds G ↔ Diffuse G) ∧ (UniqueProds G ↔ Left G) ∧ (UniqueProds G ↔ Local G) := by
  have h := Fibres.virtually_abelian A
  exact ⟨(diffuse_iff h).symm, (left_iff h).symm, h⟩

theorem metabelian [IsMulCommutative (commutator G)] :
    (UniqueProds G ↔ Diffuse G) ∧ (UniqueProds G ↔ Left G) ∧ (UniqueProds G ↔ Local G) := by
  have h := Fibres.metabelian (G := G)
  exact ⟨(diffuse_iff h).symm, (left_iff h).symm, h⟩

theorem finite_test {H : Type} [Group H] [Finite H] (π : G →* H) [IsMulCommutative π.ker] :
    UniqueProds G ↔ Ends (Nat.log 2 (Nat.card H) + 1) G :=
  Fibres.logarithmic π

theorem two_generators [Nontrivial G] [IsMulTorsionFree G]
    [IsMulCommutative (commutator G)] [Finite (Abelianization G)]
    (a b : G) (gen : Subgroup.closure ({a, b} : Set G) = ⊤)
    (n : ℕ) (pos : 0 < n) (kill : ∀ t : Abelianization G, t ^ n = 1) :
    ∃ A B : Finset G, A.Nonempty ∧ B.Nonempty ∧
      A.card ≤ Nat.card (Abelianization G) * n ^ 2 ∧
      ∀ x ∈ A, ∀ y ∈ B, ¬UniqueMul A B x y :=
  Odd.Affine.metabelian a b gen n pos kill

theorem min88 :
    Subgroup.closure Carat.gen = ⊤ ∧
    (∀ x : Carat.Gamma, ∀ m : ℕ, 0 < m → x ^ m = 1 → x = 1) ∧
    ¬UniqueProds Carat.Gamma ∧
    ∃ X Y : Finset Carat.Gamma, X.Nonempty ∧ Y.Nonempty ∧ X.card ≤ 32 ∧
      ∀ x ∈ X, ∀ y ∈ Y, ¬UniqueMul X Y x y :=
  ⟨Carat.generated, fun x _ => Carat.torsion_free x, Carat.no_unique, Carat.witness⟩

end GroupProducts
