module
public import Order.Polycyclic.Reduction.Series
public import Order.Polycyclic.Reduction.Turns

/-! No finite generation is needed for the nilpotent abelianization lemma.
An induction modulo the centre and Schur's theorem suffice. -/
@[expose] public section
namespace Poly
open Subgroup hiding commutator
open scoped Pointwise commutatorElement
variable {G K : Type} [Group G] [Group K]

theorem finite_ab_image [Finite (Abelianization G)] (f : G →* K) (hf : Function.Surjective f) :
    Finite (Abelianization K) := by
  apply Finite.of_surjective (Abelianization.map f)
  intro x
  obtain ⟨a,rfl⟩ : ∃ a : K, Abelianization.of a = x :=
    QuotientGroup.mk'_surjective (commutator K) x
  obtain ⟨b,rfl⟩ := hf a
  exact ⟨Abelianization.of b,rfl⟩

theorem finite_brackets [Finite (G ⧸ center G)] : Finite (commutatorSet G) := by
  let φ := QuotientGroup.mk' (center G)
  choose s hs using QuotientGroup.mk'_surjective (center G)
  let z (g : G) := (s (φ g))⁻¹ * g
  have comm (g x : G) : x * z g = z g * x := by
    apply mem_center_iff.mp
    rw [← QuotientGroup.eq_one_iff,← QuotientGroup.mk'_apply]
    unfold z
    rw [map_mul,map_inv,hs]
    exact inv_mul_cancel _
  have eq (a b : G) : ⁅s (φ a),s (φ b)⁆ = ⁅a,b⁆ := by
    have e (x : G) : s (φ x) * z x = x := mul_inv_cancel_left _ _
    calc
      _ = ⁅s (φ a) * z a,s (φ b) * z b⁆ := by
        rw [commutatorElement_mul_left_eq_conj_mul,
          commutatorElement_eq_one_iff_mul_comm.mpr (comm a _).symm,
          mul_one,mul_inv_cancel,one_mul,commutatorElement_mul_right_eq_mul_conj,
          commutatorElement_eq_one_iff_mul_comm.mpr (comm b _),mul_one,mul_inv_cancel_right]
      _ = _ := by rw [e,e]
  apply Set.finite_coe_iff.mpr
  refine (Set.finite_range (fun q : (G ⧸ center G) × (G ⧸ center G) =>
    ⁅s q.1,s q.2⁆)).subset ?_
  rintro _ ⟨a,b,rfl⟩
  exact ⟨(φ a,φ b),eq a b⟩

theorem nil_finite (G : Type) [Group G] [Group.IsNilpotent G] :
    Finite (Abelianization G) → Finite G := by
  apply Group.nilpotent_center_quotient_ind
    (P := @fun K _ _ => Finite (Abelianization K) → Finite K) G
  · intros; infer_instance
  intro K _ _ ih ab
  have : Finite (K ⧸ center K) := ih
    (finite_ab_image (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _))
  have := finite_brackets (G := K)
  exact (finite_iff_finite_and_finiteIndex (commutator K)).mpr
    ⟨inferInstance,finiteIndex_iff_finite_quotient.mpr ab⟩

theorem nil_infinite_ab (G : Type) [Group G] [Group.IsNilpotent G] [Infinite G] :
    Infinite (Abelianization G) :=
  ⟨fun ab => by have := nil_finite G ab; exact (inferInstance : Infinite G).false⟩

theorem tf_infinite (G : Type) [Group G] [IsMulTorsionFree G] [Nontrivial G] : Infinite G := by
  constructor
  intro fin
  obtain ⟨x,hx⟩ := exists_ne (1 : G)
  exact hx ((pow_eq_one_iff_left Nat.card_pos.ne').mp (pow_card_eq_one' (x := x)))

theorem cover_infinite (T : Subgroup G) [T.FiniteIndex] [Infinite G] : Infinite T :=
  ⟨fun fin => by
    have := (finite_iff_finite_and_finiteIndex T).mpr ⟨fin,inferInstance⟩
    exact (inferInstance : Infinite G).false⟩

/-- UP itself excludes torsion. This is useful before calling Reduction. -/
theorem up_tf (up : UniqueProds G) : IsMulTorsionFree G := by
  classical
  refine isMulTorsionFree_iff_not_isOfFinOrder.mpr ?_
  intro x ne hx
  have f : (zpowers x : Set G).Finite := hx.powers_eq_zpowers ▸ hx.finite_powers
  have me : x ∈ zpowers x := mem_zpowers x
  have non : f.toFinset.Nonempty := ⟨x,f.mem_toFinset.mpr me⟩
  obtain ⟨a,ha,b,hb,uniq⟩ := up.uniqueMul_of_nonempty non non
  have ma := f.mem_toFinset.mp ha
  have mb := f.mem_toFinset.mp hb
  have e := (uniq (f.mem_toFinset.mpr ((zpowers x).mul_mem ma me))
    (f.mem_toFinset.mpr ((zpowers x).mul_mem ((zpowers x).inv_mem me) mb))
    (by simp [mul_assoc])).1
  exact ne (mul_left_cancel (e.trans (mul_one _).symm))

theorem nil_subgroup {H T : Subgroup G} (le : T ≤ H) [Group.IsNilpotent H] :
    Group.IsNilpotent T := by
  obtain ⟨n,hn⟩ := (isNilpotent_iff_lowerCentralSeries H).mp inferInstance
  exact isNilpotent_of_lowerCentralSeries_eq_bot (bot_unique
    (((lowerCentralSeries_mono n) le).trans hn.le))

theorem nil_pull (f : K →* G) (hf : Function.Injective f) (H : Subgroup G)
    [Group.IsNilpotent H] : Group.IsNilpotent (H.comap f) := by
  have := nil_subgroup (map_comap_le f H)
  exact Group.nilpotent_of_mulEquiv ((H.comap f).equivMapOfInjective f hf).symm

def Tracked (T : Type) [Group T] : Prop :=
  ∃ (P : Type) (_ : Fintype P) (_ : Nonempty P) (D : Grid T P) (d : WordData T), Short d D.v

/-- This estimate has no ambient extension, flag, return or product-set parameter. -/
def NilTracking : Prop :=
  ∀ (T : Type) [Group T] [Group.FG T] [Group.IsNilpotent T] [Infinite T], Tracked T

theorem abelian_tracked (T : Type) [Group T] [IsMulCommutative T] [IsMulTorsionFree T]
    [Group.FG T] [Infinite T] : Tracked T := by
  have := nil_infinite_ab T
  obtain ⟨P,fp,np,⟨D⟩⟩ := grid_exists T
  let _ := Fintype.ofFinite P
  obtain ⟨d⟩ := wordData_exists T
  exact ⟨P,inferInstance,np,D,d,short_of_proper d D.plus D.proper⟩

theorem tracked_base [Finite (Abelianization G)] (T : Subgroup G) [T.Normal] [T.FiniteIndex]
    (h : Tracked T) {π : K →* G} (onto : Function.Surjective π) : Base π := by
  obtain ⟨P,fp,np,D,d,sh⟩ := h
  exact .inr (D.finiteStage d sh onto 1 (fun _ _ => True))

theorem tracked_model [Finite (Abelianization G)] (T : Subgroup G) [T.Normal] [T.FiniteIndex]
    [Group.IsSolvable T] (h : Tracked T) : Model G := by
  obtain ⟨P,fp,np,D,d,sh⟩ := h
  refine ⟨solvable_cover T,Unit,inferInstance,1,.inl inferInstance,fun E _ _ => ?_⟩
  obtain ⟨B,_⟩ := D.finiteStage (π := MonoidHom.id G) d sh Function.surjective_id
    (1 : G →* Unit) (fun i q => (1 : G →* Unit) i * q ∈ E)
  exact ⟨B⟩

theorem virtually_nilpotent [IsMulTorsionFree G] (nil : Group.IsVirtuallyNilpotent G)
    (track : NilTracking) : Reduction G := by
  obtain ⟨T,nt,ft⟩ := nil
  intro K fg ne ab
  let H := (T.comap K.subtype).normalCore
  have := nil_pull K.subtype K.subtype_injective T
  have hn : Group.IsNilpotent H := nil_subgroup (normalCore_le _)
  have := tf_infinite K
  have := cover_infinite H
  exact tracked_model H (track H)

def VirtuallyAbelian (G : Type) [Group G] :=
  ∃ T : Subgroup G, T.FiniteIndex ∧ IsMulCommutative T

theorem virtually_abelian [IsMulTorsionFree G] (va : VirtuallyAbelian G) : Reduction G := by
  obtain ⟨T,ft,ct⟩ := va
  intro K fg ne ab
  let U := T.comap K.subtype
  let H := U.normalCore
  have cu : IsMulCommutative U := T.comap_injective_isMulCommutative K.subtype_injective
  have ch : IsMulCommutative H := by
    rw [← commutator_self_eq_bot_iff]
    exact bot_unique ((commutator_mono U.normalCore_le U.normalCore_le).trans
      (commutator_self_eq_bot_iff.mpr cu).le)
  have := tf_infinite K
  have := cover_infinite H
  exact tracked_model H (abelian_tracked H)

theorem up_local_virtually_abelian (va : VirtuallyAbelian G) (up : UniqueProds G) :
    Fibres.Local G := by
  have := up_tf up
  exact (equivalences (virtually_abelian va)).1.mp up
end Poly
