module
public import Collision.Diffuse
public import Mathlib.Algebra.Group.UniqueProds.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Push

/-! The order and product implications. No assumptions on the ambient group. -/
@[expose] public section
namespace Extreme
open Classical
variable {G : Type*} [Group G]

def LO (G : Type*) [Group G] : Prop :=
  ∃ _ : LinearOrder G, ∀ g x y : G, x < y → g*x < g*y

abbrev Ravel (S : Finset G) : Prop :=
  Collision.IsRavel S

def Diffuse (G : Type*) [Group G] : Prop := ∀ S : Finset G, ¬ Ravel S

theorem lo_diffuse : LO G → Diffuse G := by
  rintro ⟨ord, H⟩ S ⟨hs, h⟩
  let _ : LinearOrder G := ord
  obtain ⟨x,hx,top⟩ := Finset.exists_max_image S id hs
  obtain ⟨g,ne,hg,hi⟩ := h x hx
  have e : g⁻¹*x ≠ x := fun he => ne (inv_eq_one.mp (mul_right_cancel (he.trans (one_mul x).symm)))
  have lt : g*(g⁻¹*x) < g*x := H g _ _ (lt_of_le_of_ne (top _ hi) e)
  rw [mul_inv_cancel_left] at lt
  exact (not_lt_of_ge (top _ hg)) lt

/-- The two cross products of any two representations are opposite
neighbours of their common product. -/
theorem diffuse_up (h : Diffuse G) : UniqueProds G := by
  constructor
  intro A B ha hb
  by_contra bad
  let P := (A ×ˢ B).image (fun t => t.1*t.2)
  apply h P
  refine ⟨(ha.product hb).image _, ?_⟩
  intro p hp
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨aa,bb⟩ := Finset.mem_product.mp hab
  have hu : ¬ UniqueMul A B a b := fun u => bad ⟨a,aa,b,bb,u⟩
  unfold UniqueMul at hu
  push Not at hu
  obtain ⟨x,y,hx,hy,e,n⟩ := hu
  have ne : x ≠ a := by
    intro eq
    exact n eq (mul_left_cancel (by rwa [eq] at e : a*y = a*b))
  have mem (s : G) (hs : s ∈ A) (t : G) (ht : t ∈ B) : s*t ∈ P :=
    Finset.mem_image.mpr ⟨(s,t),Finset.mem_product.mpr ⟨hs,ht⟩,rfl⟩
  change ∃ g : G, g ≠ 1 ∧ g*(a*b) ∈ P ∧ g⁻¹*(a*b) ∈ P
  refine ⟨x*a⁻¹, fun H => ne (mul_inv_eq_one.mp H), ?_, ?_⟩
  · rw [mul_assoc, inv_mul_cancel_left]
    exact mem x hx b bb
  · rw [← e, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
    exact mem a aa y hy

theorem noOrder (h : ¬ Diffuse G) : ¬ LO G := fun ho => h (lo_diffuse ho)
theorem excluded (h : ¬ UniqueProds G) : ¬ Diffuse G ∧ ¬ LO G :=
  ⟨mt diffuse_up h, noOrder (mt diffuse_up h)⟩
end Extreme
