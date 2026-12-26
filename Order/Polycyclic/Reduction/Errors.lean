module
public import Order.Polycyclic.Reduction.Compression
public import Order.Polycyclic.Reduction.Nil

/-! Replace each horizontal error by a bounded representative in the full
abelianization, keeping the discrepancy in the commutator subgroup. -/
@[expose] public section
namespace Poly
open Set
open scoped Pointwise commutatorElement
variable {G P : Type} [Group G] [Fintype P]

theorem finite_torsion (A : Type) [AddCommGroup A] [AddGroup.FG A] :
    Finite (AddCommGroup.torsion A) := by
  let T := AddCommGroup.torsion A
  have := Module.Finite.iff_addGroup_fg.mpr (inferInstance : AddGroup.FG A)
  have small : AddGroup.FG T := by
    rw [AddGroup.fg_iff_addSubgroup_fg,← T.toIntSubmodule_toAddSubgroup,
      ← Submodule.fg_iff_addSubgroup_fg]
    exact IsNoetherian.noetherian _
  apply AddCommGroup.finite_of_fg_isAddTorsion T
  intro x
  obtain ⟨n,pn,hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
    ((AddCommGroup.mem_torsion _).mp x.property)
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,pn,Subtype.ext hn⟩

theorem Grid.tag_bounded [Group.FG G] (D : Grid G P) (R : ℝ) :
    (Abelianization.of '' {x | ‖D.v x‖ ≤ R}).Finite := by
  let A := Additive (Abelianization G)
  let _ : Group.FG (Abelianization G) := QuotientGroup.fg _
  let _ : AddGroup.FG A := inferInstanceAs (AddGroup.FG (Additive (Abelianization G)))
  have torsion : (CommGroup.torsion (Abelianization G) : Set (Abelianization G)).Finite := by
    let _ := finite_torsion A
    exact Set.finite_coe_iff.mp (Finite.of_injective (fun x : CommGroup.torsion (Abelianization G) =>
      (⟨Additive.ofMul x.val,x.property⟩ : AddCommGroup.torsion A))
      (fun _ _ e => Subtype.ext (Additive.ofMul.injective (congrArg Subtype.val e))))
  choose s hs using D.onto
  refine (torsion.mul ((D.bounded R).image fun z => Abelianization.of (s z))).subset ?_
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨n,pn,hn⟩ := D.ker (x * (s (D.z x))⁻¹) (by rw [D.add,D.inv,hs,add_neg_cancel])
  rw [← Abelianization.ker_of,MonoidHom.mem_ker,map_pow,map_mul,map_inv] at hn
  exact ⟨_,(CommGroup.mem_torsion _).mpr (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨n,Nat.pos_of_ne_zero pn,hn⟩),_,⟨_,⟨x,hx,rfl⟩,rfl⟩,inv_mul_cancel_right _ _⟩

theorem Grid.section_bounded [Group.FG G] (D : Grid G P) (R : ℝ) :
    ∃ r : G → G, r 1 = 1 ∧ (∀ x, Abelianization.of (r x) = Abelianization.of x) ∧
      (r '' {g | ‖D.v g‖ ≤ R}).Finite := by
  classical
  choose f hf using (show Function.Surjective (Abelianization.of : G →* Abelianization G)
    from QuotientGroup.mk'_surjective (commutator G))
  refine ⟨fun x => if x = 1 then 1 else f (Abelianization.of x),by simp,?_,?_⟩
  · intro x; dsimp only; split <;> simp_all
  refine (((D.tag_bounded R).image f).insert 1).subset ?_
  rintro _ ⟨g,hg,rfl⟩
  dsimp only; split
  · exact .inl rfl
  · exact .inr ⟨_,⟨g,hg,rfl⟩,rfl⟩

namespace Words
variable {k : ℕ} {S T : Set G} {t u : ℝ} {x : G}

theorem Atom.enlarge (h : Atom S k x) (sub : S ⊆ T) : Atom T k x := by
  induction h with
  | gen m => exact .gen (sub m)
  | neg m => exact .neg (sub m)
  | br _ _ l r => exact .br l r

theorem Cost.enlarge (h : Cost S t k univ x u) (sub : S ⊆ T) : W T t k x u := by
  induction h with
  | one => exact .one
  | letter a l m => exact .letter (a.enlarge sub) l m
  | mul _ _ l r => exact l.mul r
  | inc _ le ih => exact ih.inc le

theorem derived_cost (h : x ∈ commutator G) :
    ∃ S : Set G, S.Finite ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, W S t 2 x (C*t^2) := by
  rw [commutator_eq_closure] at h
  induction h using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a,b,rfl⟩ := mem_commutatorSet_iff.mp hx
    exact ⟨{a,b},by simp,1,zero_le_one,fun t => by
      rw [one_mul]; exact atom (.br (.gen (by simp)) (.gen (by simp)))⟩
  | one => exact ⟨∅,finite_empty,0,le_rfl,fun _ => by rw [zero_mul]; exact .one⟩
  | mul _ _ _ _ l r =>
    obtain ⟨A,fa,C,p,hc⟩ := l
    obtain ⟨B,fb,D,q,hd⟩ := r
    exact ⟨_,fa.union fb,C+D,add_nonneg p q,fun t => by
      rw [add_mul]
      exact ((hc t).enlarge subset_union_left).mul ((hd t).enlarge subset_union_right)⟩
  | inv _ _ ih =>
    obtain ⟨A,fa,C,p,hc⟩ := ih
    exact ⟨A,fa,C,p,fun t => (hc t).inv⟩

theorem finite_cost (fs : S.Finite) (h : S ⊆ commutator G) :
    ∃ T : Set G, T.Finite ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, ∀ t : ℝ, W T t 2 x (C*t^2) := by
  induction S,fs using Set.Finite.induction_on with
  | empty => exact ⟨∅,finite_empty,0,le_rfl,by simp⟩
  | @insert a S _ _ ih =>
    obtain ⟨A,fa,C,p,hc⟩ := derived_cost (h (mem_insert a S))
    obtain ⟨B,fb,D,q,hd⟩ := ih (fun _ m => h (.inr m))
    refine ⟨_,fa.union fb,C+D,add_nonneg p q,fun x m t => ?_⟩
    rcases m with rfl|m
    · exact ((hc t).enlarge subset_union_left).inc (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right q) (sq_nonneg t))
    exact ((hd x m t).enlarge subset_union_right).inc (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left p) (sq_nonneg t))

end Words
end Poly
