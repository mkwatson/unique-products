module

public import Mathlib.Algebra.Group.UniqueProds.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Tactic.Group

/-! A partial replacement lemma for an index two subgroup. -/

@[expose] public section

namespace Retreat
open scoped Pointwise
open Finset
variable {G : Type*} [Group G]

/-- The factor two form of the Følner condition. -/
def Small (G : Type*) [Group G] : Prop := by
  classical
  exact ∀ T : Finset G, ∃ F : Finset G, (T * F).card < 2 * F.card

structure Half (G : Type*) [Group G] where
  H : Subgroup G
  other : ∃ r, r ∉ H
  twice : ∀ {x y}, x ∉ H → y ∉ H → x * y ∈ H

namespace Half
variable (D : Half G)

open Classical in
theorem few (am : Small G) (S : Finset G) :
    ∃ F : Finset G, ((S * F).filter (· ∉ D.H)).card < F.card := by
  obtain ⟨r, hr⟩ := D.other
  obtain ⟨F, hF⟩ := am (S ∪ S.image (r * ·))
  let O := (S * F).filter (· ∉ D.H)
  have dis : Disjoint O (O.image (r * ·)) := by
    rw [disjoint_left]
    intro x hx he
    obtain ⟨y, hy, rfl⟩ := mem_image.mp he
    exact (mem_filter.mp hx).2 (D.twice hr (mem_filter.mp hy).2)
  have sub : O ∪ O.image (r * ·) ⊆ (S ∪ S.image (r * ·)) * F := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨s, hs, y, hy, rfl⟩ := mem_mul.mp (mem_filter.mp hx).1
      exact mul_mem_mul (mem_union_left _ hs) hy
    · obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
      obtain ⟨s, hs, y, hy, rfl⟩ := mem_mul.mp (mem_filter.mp hz).1
      rw [← mul_assoc]
      exact mul_mem_mul (mem_union_right _ (mem_image_of_mem _ hs)) hy
  have lt := (card_le_card sub).trans_lt hF
  rw [card_union_of_disjoint dis, card_image_of_injective _ (mul_right_injective r)] at lt
  refine ⟨F, ?_⟩
  change O.card < F.card
  omega

open Classical in
theorem peel (S F : Finset G) (small : ((S * F).filter (· ∉ D.H)).card < F.card) :
    ∃ C : Finset G, C.Nonempty ∧
      ∀ s ∈ S, ∀ c ∈ C, s * c ∉ D.H → ∃ a ∈ S, ∃ b ∈ C, a ≠ s ∧ a * b = s * c := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    have pos := (Nat.zero_le _).trans_lt small
    by_cases good : ∀ s ∈ S, ∀ c ∈ F, s * c ∉ D.H →
        ∃ a ∈ S, ∃ b ∈ F, a ≠ s ∧ a * b = s * c
    · exact ⟨F, card_pos.mp pos, good⟩
    push Not at good
    obtain ⟨s, hs, c, hc, out, only⟩ := good
    apply ih (F.erase c) (erase_ssubset hc)
    let O := (S * F).filter (· ∉ D.H)
    have mem : s * c ∈ O := mem_filter.mpr ⟨mul_mem_mul hs hc, out⟩
    have sub : ((S * F.erase c).filter (· ∉ D.H)) ⊆ O.erase (s * c) := by
      intro x hx
      obtain ⟨m, ho⟩ := mem_filter.mp hx
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp m
      obtain ⟨ne, bf⟩ := mem_erase.mp hb
      refine mem_erase.mpr ⟨fun eq => ?_, mem_filter.mpr ⟨mul_mem_mul ha bf, ho⟩⟩
      exact only a ha b bf (fun e => ne (mul_left_cancel (e ▸ eq : s * b = s * c))) eq
    apply (card_le_card sub).trans_lt
    rw [card_erase_of_mem mem, card_erase_of_mem hc]
    have := card_pos.mpr (show O.Nonempty from ⟨_, mem⟩)
    change O.card < F.card at small
    omega

/-- If only the odd coset survived, UP on the even rows would remove another column. -/
theorem patch (am : Small G) (up : UniqueProds G) {S : Set G}
    (fin : S.Finite) (one : 1 ∈ S) :
    ∃ C : Set G, C.Finite ∧ 1 ∈ C ∧
      ∀ s ∈ S, ∀ c ∈ C, s * c ∉ D.H → ∃ a ∈ S, ∃ b ∈ C, a ≠ s ∧ a * b = s * c := by
  classical
  obtain ⟨F, hF⟩ := D.few am fin.toFinset
  obtain ⟨A, non, hA⟩ := D.peel _ F hF
  have meet : ∃ z ∈ A, z ∈ D.H := by
    by_contra! none
    obtain ⟨s, hs, y, hy, un⟩ := up.uniqueMul_of_nonempty
      (show (fin.toFinset.filter (· ∈ D.H)).Nonempty from
        ⟨1, mem_filter.mpr ⟨fin.mem_toFinset.mpr one, D.H.one_mem⟩⟩) non
    obtain ⟨sm, se⟩ := mem_filter.mp hs
    have out : s * y ∉ D.H := fun sy => none y hy (by simpa using D.H.mul_mem (D.H.inv_mem se) sy)
    obtain ⟨a, ha, b, hb, ne, eq⟩ := hA s sm y hy out
    have ae : a ∈ D.H := by
      by_contra h
      exact out (eq ▸ D.twice h (none b hb))
    exact ne (un (mem_filter.mpr ⟨ha, ae⟩) hb eq).1
  obtain ⟨z, hz, ze⟩ := meet
  refine ⟨(· * z⁻¹) '' (A : Set G), A.finite_toSet.image _, ⟨z, hz, mul_inv_cancel z⟩, ?_⟩
  rintro s hs _ ⟨c, hc, rfl⟩ bad
  obtain ⟨a, ha, b, hb, ne, eq⟩ := hA s (fin.mem_toFinset.mpr hs) c hc
    (fun h => bad (by rw [← mul_assoc]; exact D.H.mul_mem h (D.H.inv_mem ze)))
  exact ⟨a, fin.mem_toFinset.mp ha, _, ⟨b, hb, rfl⟩, ne, by simp only [← mul_assoc, eq]⟩

end Half
end Retreat
