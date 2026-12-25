module

public import Order.Sol.Peel
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! The finite-set bound for solvable groups, without an invariant mean. -/

@[expose] public section

namespace Retreat
open scoped Pointwise Topology
open Finset Filter
variable {G Q : Type*} [Group G] [Group Q]

open Classical in
def Fol (G : Type*) [Group G] : Prop :=
  ∀ (S : Finset G) (r : ℝ), 1 < r →
    ∃ F : Finset G, ((S * F).card : ℝ) < r * F.card

theorem root (k : ℕ) (r : ℝ) (hr : 1 < r) : ∃ a : ℝ, 1 < a ∧ a ^ k < r := by
  have t : Tendsto (fun x : ℝ => x ^ k) (𝓝[>] 1) (𝓝 1) :=
    ((continuous_id.pow k).tendsto' (1 : ℝ) 1 (one_pow _)).mono_left inf_le_left
  obtain ⟨a, lt, gt⟩ := ((t.eventually (gt_mem_nhds hr)).and self_mem_nhdsWithin).exists
  exact ⟨a, gt, lt⟩

open Classical in
theorem pair (g : G) (n : ℕ) : (({1, g} : Finset G) ^ n).card ≤ n + 1 := by
  have sub : ({1, g} : Finset G) ^ n ⊆ (range (n + 1)).image (g^·) := by
    induction n with
    | zero => simp [show (1 : Finset G) = {1} from rfl]
    | succ n ih =>
      intro x hx
      rw [pow_succ] at hx
      obtain ⟨y, hy, z, hz, rfl⟩ := mem_mul.mp hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp (ih hy)
      have := mem_range.mp hi
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_image.mpr ⟨i, mem_range.mpr (by omega), by simp⟩
      · rw [mem_singleton.mp hz]
        exact mem_image.mpr ⟨i + 1, mem_range.mpr (by omega), pow_succ _ _⟩
  exact (card_le_card sub).trans (card_image_le.trans (le_of_eq (card_range _)))

open Classical in
theorem polynomial {U : Type*} [CommGroup U] (S : Finset U) (n : ℕ) :
    ((insert 1 S) ^ n).card ≤ (n + 1) ^ S.card := by
  induction S using Finset.induction with
  | empty => rw [show insert 1 (∅ : Finset U) = 1 by rfl, one_pow, card_one, card_empty, pow_zero]
  | @insert g S ng ih =>
    let T := ({1, g} : Finset U) * insert 1 S
    have sub : insert 1 (insert g S) ⊆ T := by
      intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · exact one_mul (1 : U) ▸ mul_mem_mul (by simp : (1 : U) ∈ ({1, g} : Finset U))
          (by simp : (1 : U) ∈ insert 1 S)
      rcases mem_insert.mp hy with rfl|hy
      · simpa using mul_mem_mul (by simp : y ∈ ({1, y} : Finset U)) (by simp : (1 : U) ∈ insert 1 S)
      · simpa using mul_mem_mul (by simp : (1 : U) ∈ ({1, g} : Finset U))
          (mem_insert_of_mem hy : y ∈ insert 1 S)
    apply (card_le_card (pow_subset_pow sub (sub (mem_insert_self _ _)) (le_refl n))).trans
    unfold T
    rw [mul_pow, card_insert_of_notMem ng, pow_succ']
    exact card_mul_le.trans (Nat.mul_le_mul (pair g n) ih)

theorem abelian_fol {U : Type*} [CommGroup U] : Fol U := by
  classical
  intro S r hr
  let B := insert 1 S
  by_contra! bad
  have rp : 0 < r := zero_lt_one.trans hr
  have lower (n : ℕ) : r ^ n ≤ ((B ^ n).card : ℝ) := by
    induction n with
    | zero => simp [show (1 : Finset G) = {1} from rfl]
    | succ n ih =>
      rw [pow_succ', pow_succ']
      apply (mul_le_mul_of_nonneg_left ih rp.le).trans
      apply (bad (B ^ n)).trans
      exact_mod_cast card_le_card (mul_subset_mul (subset_insert 1 S) (Subset.refl (B ^ n)))
  obtain ⟨a, ha, p⟩ := root (S.card + 1) r hr
  obtain ⟨n, hn⟩ := Real.exists_natCast_add_one_lt_pow_of_one_lt ha
  have low : ((n : ℝ) + 1) ^ (S.card + 1) < r ^ n := by
    apply lt_of_lt_of_le (pow_lt_pow_left₀ hn (by positivity) (Nat.succ_ne_zero _))
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) p.le _
  have upper : ((B ^ n).card : ℝ) ≤ ((n : ℝ) + 1) ^ S.card := by exact_mod_cast polynomial S n
  exact low.not_ge ((lower n).trans (upper.trans (pow_le_pow_right₀ (by simp) (by omega))))

theorem extend (π : G →* Q) (onto : Function.Surjective π)
    (kernel : Fol π.ker) (base : Fol Q) : Fol G := by
  classical
  let _ : DecidableEq π.ker := fun a b => Classical.propDecidable (a = b)
  choose f sec using onto
  let d (g : G) (q : Q) : π.ker :=
    ⟨(f (π g * q))⁻¹ * g * f q, by simp [MonoidHom.mem_ker, sec]⟩
  let pack (p : Q × π.ker) := f p.1 * (p.2 : G)
  have inj : Function.Injective pack := by
    rintro ⟨q, a⟩ ⟨r, b⟩ eq
    change f q * (a : G) = f r * (b : G) at eq
    have t := congrArg π eq
    simp only [map_mul, sec, show π a = 1 from a.property,
      show π b = 1 from b.property, mul_one] at t
    subst r
    have : a = b := Subtype.ext (mul_left_cancel eq)
    rw [this]
  intro S r hr
  obtain ⟨a, ha, ar⟩ := root 2 r hr
  have ap := zero_lt_one.trans ha
  obtain ⟨B, hB⟩ := base (S.image π) a ha
  let T := (S ×ˢ B).image (fun p => d p.1 p.2)
  obtain ⟨C, hC⟩ := kernel T a ha
  let F := (B ×ˢ C).image pack
  have sub : S * F ⊆ (((S.image π * B) ×ˢ (T * C)).image pack) := by
    intro x hx
    obtain ⟨s, hs, z, hz, rfl⟩ := mem_mul.mp hx
    obtain ⟨⟨q, c⟩, h, rfl⟩ := mem_image.mp hz
    obtain ⟨hq, hc⟩ := mem_product.mp h
    have hd : d s q ∈ T := mem_image.mpr ⟨(s, q), mem_product.mpr ⟨hs, hq⟩, rfl⟩
    refine mem_image.mpr ⟨(π s * q, d s q * c), mem_product.mpr
      ⟨mul_mem_mul (mem_image_of_mem _ hs) hq, mul_mem_mul hd hc⟩, ?_⟩
    simp [pack, d, mul_assoc]
  refine ⟨F, ?_⟩
  apply lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card sub))
  rw [card_image_of_injective _ inj, card_product, show F.card = B.card * C.card by
    rw [show F = _ from rfl, card_image_of_injective _ inj, card_product],
      Nat.cast_mul, Nat.cast_mul]
  calc
    _ ≤ (a * B.card) * ((T * C).card : ℝ) := mul_le_mul_of_nonneg_right hB.le (by positivity)
    _ < (a * B.card) * (a * C.card) :=
        mul_lt_mul_of_pos_left hC (lt_of_le_of_lt (by positivity) hB)
    _ = a ^ 2 * ((B.card : ℝ) * C.card) := by ring
    _ ≤ r * ((B.card : ℝ) * C.card) := mul_le_mul_of_nonneg_right ar.le (by positivity)

theorem fol_derived (n : ℕ) (h : derivedSeries G n = ⊥) : Fol G := by
  induction n generalizing G with
  | zero =>
    have sub : Subsingleton G := ⟨fun a b => by
      have eq (x : G) : x = 1 :=
        (Subgroup.mem_bot).mp (h ▸ (show x ∈ derivedSeries G 0 from trivial))
      rw [eq a, eq b]⟩
    let _ : CommGroup G :=
      { (inferInstance : Group G) with mul_comm := fun _ _ => Subsingleton.elim _ _ }
    exact abelian_fol
  | succ n ih =>
    let N := derivedSeries G n
    let π := QuotientGroup.mk' N
    have q : derivedSeries (G ⧸ N) n = ⊥ := by
      rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective N), Subgroup.map_eq_bot_iff,
        QuotientGroup.ker_mk']
    apply extend π (QuotientGroup.mk'_surjective N) _ (ih q)
    unfold π
    rw [QuotientGroup.ker_mk']
    have cen : N ≤ Subgroup.centralizer (N : Set G) :=
      Subgroup.commutator_eq_bot_iff_le_centralizer.mp h
    let _ : CommGroup N := { (inferInstance : Group N) with
      mul_comm := fun x y =>
        Subtype.ext ((Subgroup.mem_centralizer_iff.mp (cen y.property)) x x.property) }
    exact abelian_fol

theorem solvable_small [Group.IsSolvable G] : Small G := by
  classical
  obtain ⟨n, h⟩ := Group.IsSolvable.solvable (G := G)
  intro S
  obtain ⟨F, lt⟩ := fol_derived n h S 2 (by norm_num)
  exact ⟨F, by exact_mod_cast lt⟩
end Retreat
