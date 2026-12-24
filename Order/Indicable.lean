module

public import Order.Fibres

/-! A direct finite-cone proof of the Burns–Hale implication. -/

@[expose] public section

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

theorem character [Group.FG G] (h : Infinite (Abelianization G)) :
    ∃ f : G → ℤ, (∀ a b, f (a * b) = f a + f b) ∧ ∃ g, f g ≠ 0 := by
  let A := Additive (Abelianization G)
  let T := AddCommGroup.torsion A
  let Q := A ⧸ T
  let π := QuotientAddGroup.mk' T
  let _ : Group.FG (Abelianization G) := QuotientGroup.fg _
  let _ : AddGroup.FG A := inferInstanceAs (AddGroup.FG (Additive (Abelianization G)))
  have nz : Nontrivial Q := by
    by_contra! sub
    have tor : IsAddTorsion A := by
      apply AddCommGroup.torsion_eq_top_iff.mp
      exact top_unique fun x _ => (QuotientAddGroup.eq_zero_iff (N := T) x).mp
        (Subsingleton.elim (π x) 0)
    have fi := AddCommGroup.finite_of_fg_isAddTorsion A tor
    let _ : Finite (Abelianization G) := Finite.of_injective Additive.ofMul Additive.ofMul.injective
    exact h.false
  obtain ⟨P, _, np, ⟨e⟩⟩ := Odd.Affine.basis_exists Q
  obtain ⟨i⟩ := np
  refine ⟨fun g => e (π (Odd.Affine.tag g)) i, fun a b => ?_, ?_⟩
  · dsimp only
    rw [Odd.Affine.tag_mul, map_add, map_add]; rfl
  obtain ⟨v, hv⟩ := QuotientAddGroup.mk'_surjective T (e.symm (fun _ => 1))
  obtain ⟨g, hg⟩ := Odd.Affine.onto (G := G) v
  exact ⟨g, by dsimp only; rw [hg, show π v = _ from hv,
      AddEquiv.apply_symm_apply]; exact one_ne_zero⟩

theorem char_zero {f : G → ℤ} (mul : ∀ a b, f (a * b) = f a + f b) : f 1 = 0 := by
  have h := mul 1 1
  rw [one_mul] at h
  omega

theorem char_inv {f : G → ℤ} (mul : ∀ a b, f (a * b) = f a + f b) (x) : f x⁻¹ = -f x :=
  eq_neg_of_add_eq_zero_left (by rw [← mul, inv_mul_cancel, char_zero mul])

theorem closure_fg {S : Set G} (s : S.Finite) : Group.FG (Subgroup.closure S) :=
  Group.fg_iff.mpr ⟨_, Subgroup.closure_closure_coe_preimage,
      s.preimage Subtype.val_injective.injOn⟩

open scoped Classical in
theorem cone (loc : Local G) (S : Finset G) :
    ∃ P : G → Prop, ¬P 1 ∧ (∀ x y, P x → P y → P (x * y)) ∧
      ∀ x ∈ S, x ≠ 1 → P x ∨ P x⁻¹ := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases small : ∀ x ∈ S, x = 1
    · exact ⟨fun _ => False, id, fun _ _ a _ => a, fun x hx n => (n (small x hx)).elim⟩
    push Not at small
    obtain ⟨a, ha, na⟩ := small
    let K := Subgroup.closure (S : Set G)
    have mem (x) (h : x ∈ S) : x ∈ K := Subgroup.subset_closure h
    let _ : Group.FG K := closure_fg S.finite_toSet
    have nt : Nontrivial K := ⟨⟨⟨a, mem a ha⟩, 1, fun e => na (congrArg Subtype.val e)⟩⟩
    obtain ⟨f, mul, g, ng⟩ := character (loc K inferInstance nt)
    let F (x : G) := if h : x ∈ K then f ⟨x, h⟩ else 0
    have val (x) (hx : x ∈ K) : F x = f ⟨x, hx⟩ := dite_eq_left hx
    have z : F 1 = 0 := by rw [val 1 K.one_mem]; exact char_zero mul
    have add (x y) (hx : x ∈ K) (hy : y ∈ K) : F (x * y) = F x + F y := by
      rw [val _ (K.mul_mem hx hy), val x hx, val y hy]
      exact mul ⟨x, hx⟩ ⟨y, hy⟩
    have neg (x) (hx : x ∈ K) : F x⁻¹ = -F x := by
      rw [val _ (K.inv_mem hx), val x hx]
      exact char_inv mul ⟨x, hx⟩
    let T := S.filter fun x => F x = 0
    have lt : T ⊂ S := by
      refine ⟨filter_subset _ _, fun sub => ng ?_⟩
      have zero (x) (hx : x ∈ K) : F x = 0 := by
        induction hx using Subgroup.closure_induction with
        | mem x h => exact (mem_filter.mp (sub h)).2
        | one => exact z
        | mul x y hx hy u v => rw [add x y hx hy, u, v, add_zero]
        | inv x hx u => rw [neg x hx, u, neg_zero]
      simpa only [val g.val g.prop] using zero g.val g.prop
    obtain ⟨P, np, prod, sign⟩ := ih T lt
    refine ⟨fun x => x ∈ K ∧ (0 < F x ∨ F x = 0 ∧ P x), ?_, ?_, ?_⟩
    · rintro ⟨_, h|⟨_, p⟩⟩
      · omega
      exact np p
    · rintro x y ⟨hx, u⟩ ⟨hy, w⟩
      refine ⟨K.mul_mem hx hy, ?_⟩
      rw [add x y hx hy]
      rcases u with a|⟨a, b⟩ <;> rcases w with c|⟨c, d⟩
      · left; omega
      · left; omega
      · left; omega
      exact .inr ⟨by omega, prod _ _ b d⟩
    intro x hx nx
    have k := mem x hx
    have e := neg x k
    rcases lt_trichotomy (F x) 0 with h | h | h
    · exact .inr ⟨K.inv_mem k, .inl (by omega)⟩
    · exact (sign x (mem_filter.mpr ⟨hx, h⟩) nx).imp
        (fun a => ⟨k, .inr ⟨h, a⟩⟩) (fun a => ⟨K.inv_mem k, .inr ⟨by omega, a⟩⟩)
    exact .inl ⟨k, .inl h⟩

open Filter in
theorem Local.left (loc : Local G) : Left G := by
  choose P no prod sign using cone loc
  let U := Ultrafilter.of (atTop : Filter (Finset G))
  let Q (x : G) := ∀ᶠ S in (U : Filter (Finset G)), P S x
  have neg : ¬Q 1 := by
    intro h
    obtain ⟨S, e⟩ := Filter.Eventually.exists h
    exact no S e
  have pos (x y) (a : Q x) (b : Q y) : Q (x * y) :=
    (Filter.Eventually.and a b).mono fun S h => prod S x y h.1 h.2
  have total (x) (u : ¬Q x) (v : ¬Q x⁻¹) : x = 1 := by
    have mem : ∀ᶠ S in (U : Filter (Finset G)), x ∈ S :=
      ((eventually_ge_atTop ({x} : Finset G)).filter_mono (Ultrafilter.of_le atTop)).mono
        fun _ h => h (mem_singleton_self _)
    obtain ⟨S, a, b, c⟩ := (mem.and ((Ultrafilter.eventually_not.mpr u).and
      (Ultrafilter.eventually_not.mpr v))).exists
    exact by_contra fun n => c ((sign S x a n).resolve_left b)
  refine ⟨fun x y => Q (x⁻¹ * y), ?_, by intros; simp [mul_inv_rev, mul_assoc]⟩
  refine { irrefl := by intro x; simpa using neg
           trichotomous := ?_, trans := ?_ }
  · intro x y a b
    exact inv_mul_eq_one.mp (total (x⁻¹ * y) a (by simpa using b))
  intro x y z a b
  simpa [mul_assoc] using pos (x⁻¹ * y) (y⁻¹ * z) a b

open scoped Classical in
theorem diffuse_of_left (left : Left G) : Diffuse G := by
  obtain ⟨r, hr, inv⟩ := left
  let _ := linearOrderOfSTO r
  have act (x a b : G) (h : a < b) : x * a < x * b := (inv x a b).mpr h
  intro A ne
  obtain ⟨x, hx, lo⟩ := A.exists_min_image id ne
  obtain ⟨y, hy, hi⟩ := A.exists_max_image id ne
  refine ⟨x, hx, y, hy, ?_, ?_, ?_⟩
  · intro g p q
    apply le_antisymm
    · by_contra! gt
      have t : g⁻¹ < 1 := by simpa using act g⁻¹ 1 g gt
      exact (lo _ q).not_gt (by simpa using act x _ _ t)
    by_contra! gt
    exact (lo _ p).not_gt (by simpa using act x _ _ gt)
  · intro g p q
    apply le_antisymm
    · by_contra! gt
      exact (hi _ p).not_gt (by simpa using act y _ _ gt)
    by_contra! gt
    have t : 1 < g⁻¹ := by simpa using act g⁻¹ g 1 gt
    exact (hi _ q).not_gt (by simpa using act y _ _ t)
  · intro big eq
    subst y
    apply big.not_ge
    exact card_le_one.mpr fun a ha b hb =>
      (le_antisymm (hi a ha) (lo a ha)).trans (le_antisymm (lo b hb) (hi b hb))

open scoped Classical in
open scoped Pointwise in
theorem Diffuse.up (d : Diffuse G) : UniqueProds G := by
  constructor
  intro A B a b
  obtain ⟨x, hx, _, _, ex, _⟩ := d (A * B) (a.mul b)
  obtain ⟨s, hs, t, ht, rfl⟩ := mem_mul.mp hx
  refine ⟨s, hs, t, ht, ?_⟩
  intro u v hu hv eq
  have e : t⁻¹ * v = 1 := by
    apply ex
    · rw [← mul_assoc, mul_inv_cancel_right]
      exact mul_mem_mul hs hv
    rw [← eq, mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel_right]
    exact mul_mem_mul hu ht
  have h := inv_mul_eq_one.mp e
  subst v
  exact ⟨mul_right_cancel eq, rfl⟩

theorem Local.up (loc : Local G) : UniqueProds G :=
  (diffuse_of_left loc.left).up

end

end Fibres
