module
public import Order.Polycyclic.Reduction.Frame

/-! Transfer and the one-layer construction for the finite-index stage. -/
@[expose] public section
noncomputable section
namespace Poly
open Set Filter Topology
open scoped Pointwise RealInnerProductSpace
variable {G Q M P V : Type} [Group G] [Group M] [Group Q]
  {T : Subgroup M} [T.Normal] [T.FiniteIndex]

/-- An additive function out of a group with finite abelianization vanishes. -/
theorem kills [Finite (Abelianization M)] [AddCommGroup V] [IsAddTorsionFree V]
    (f : M → V) (add : ∀ a b, f (a*b) = f a + f b) (x : M) : f x = 0 := by
  let φ : M →* Multiplicative V := MonoidHom.mk' (fun a => Multiplicative.ofAdd (f a))
    (fun a b => congrArg Multiplicative.ofAdd (add a b))
  have e : φ x ^ Nat.card (Abelianization M) = 1 := by
    rw [← Abelianization.lift_apply_of φ,← map_pow,pow_card_eq_one',map_one]
  exact Multiplicative.ofAdd.injective ((pow_eq_one_iff_left Nat.card_pos.ne').mp e)

omit [T.FiniteIndex] in
/-- The sum over the conjugates, for any section of the quotient. -/
theorem transfer_sum [Finite (Abelianization M)] [Fintype (M ⧸ T)]
    [AddCommGroup V] [IsAddTorsionFree V] (f : T → V) (add : ∀ a b, f (a*b) = f a + f b)
    (r : M ⧸ T → M) (hr : ∀ q, QuotientGroup.mk' T (r q) = q) (a : T) :
    ∑ q, f (rotate T (r q)⁻¹ a) = 0 := by
  let φ := QuotientGroup.mk' T
  have mem (x : M) (q : M ⧸ T) : (r (φ x * q))⁻¹ * x * r q ∈ T := by
    rw [← QuotientGroup.eq_one_iff,← QuotientGroup.mk'_apply,map_mul,map_mul,map_inv,hr,hr,mul_assoc]
    exact inv_mul_cancel _
  let c (x : M) (q : M ⧸ T) : T := ⟨_,mem x q⟩
  have law (x y : M) (q : M ⧸ T) : c (x*y) q = c x (φ y*q) * c y q := by
    apply Subtype.ext
    simp only [c,Subgroup.coe_mul,map_mul,mul_assoc]
    group
  have total := kills (fun x : M => ∑ q, f (c x q)) (by
    intro x y
    simp only [law,add,Finset.sum_add_distrib]
    rw [show ∑ q, f (c x (φ y*q)) = ∑ q, f (c x q) from
      Equiv.sum_comp (Equiv.mulLeft (φ y)) (fun q => f (c x q))]) a.val
  have eq (q : M ⧸ T) : c a q = rotate T (r q)⁻¹ a := by
    have e : φ a = 1 := (QuotientGroup.eq_one_iff a.val).mpr a.property
    apply Subtype.ext
    simp only [c,e,one_mul,rotate,inv_inv]
  simpa only [eq] using total

theorem invariant_zero [Finite (Abelianization M)] [AddCommGroup V] [IsAddTorsionFree V]
    (f : T → V) (add : ∀ a b, f (a*b) = f a + f b)
    (inv : ∀ x a, f (rotate T x a) = f a) (a : T) : f a = 0 := by
  let _ := Fintype.ofFinite (M ⧸ T)
  choose r hr using QuotientGroup.mk'_surjective T
  have h := transfer_sum f add r hr a
  simp only [inv,Finset.sum_const,Finset.card_univ] at h
  exact (nsmul_eq_zero_iff_right Fintype.card_pos.ne').mp h

theorem colour_kernel {B : Type} [Group B] [Finite B] (φ : G →* B) (S : Set G) :
    Colourable S {h | φ h = 1} := by
  refine ⟨B,Fintype.ofFinite B,φ,fun s _ x y eq => ?_⟩
  change φ _ = 1
  rw [map_mul,map_mul,map_mul,map_inv,map_inv,eq,mul_inv_cancel_right,inv_mul_cancel]

variable [Fintype P] (D : Grid T P)

/-- A positive value on a lift at i forces a strictly negative value on
some other conjugate, by transfer. No invariant inner product is needed. -/
theorem Grid.opposed [Finite (Abelianization M)]
    (i : M) (u : Euclid P) (hu : u ∈ Metric.sphere (0 : Euclid P) 1) :
    ∃ (a : T) (x : M), 0 < ⟪u,D.v (rotate T i a)⟫ ∧ ⟪u,D.v (rotate T x a)⟫ < 0 := by
  obtain ⟨b,hb⟩ := D.detects u hu
  obtain ⟨b',pos⟩ : ∃ b' : T, 0 < ⟪u,D.v b'⟫ := by
    rcases lt_or_gt_of_ne hb with h|h
    · exact ⟨b⁻¹,by rw [D.neg,inner_neg_right]; exact neg_pos.mpr h⟩
    exact ⟨b,h⟩
  let a := rotate T i⁻¹ b'
  have gain : 0 < ⟪u,D.v (rotate T i a)⟫ := by
    unfold a
    rwa [← rotate_mul,mul_inv_cancel,rotate_one]
  let _ := Fintype.ofFinite (M ⧸ T)
  choose r hr using QuotientGroup.mk'_surjective T
  have sum := transfer_sum (fun t => ⟪u,D.v t⟫) (fun x y => by rw [D.plus,inner_add_right]) r hr a
  let q := QuotientGroup.mk' T i⁻¹
  have e : QuotientGroup.mk' T (r q)⁻¹ = QuotientGroup.mk' T i := by
    rw [map_inv,hr]; simp [q]
  obtain ⟨j,_,hj⟩ := Finset.exists_neg_of_sum_zero_of_exists_nonzero _ sum
    ⟨q,Finset.mem_univ _,by rw [D.coset _ _ e]; exact gain.ne'⟩
  exact ⟨a,_,gain,hj⟩

variable {π : G →* M} {β : G →* Q} {I : Set M} {back : M → Q → Prop}

/-- The closed pieces of the base sphere. -/
theorem Grid.turns [Finite (Abelianization M)] (d : WordData T) (sh : Short d D.v)
    (onto : Function.Surjective π)
    (repr : ∀ i ∈ I, ∀ g, back i (β g) → ∃ a : T, ∃ j ∈ I, i * π g = T.subtype a * j)
    (i : M) :
    Layers ((D.frame d sh onto (β := β) (back := back) repr).Sector i)
      (Metric.sphere (0 : Euclid P) 1) := by
  let φ := QuotientGroup.mk' T
  refine .next .empty (isCompact_sphere _ _) ?_
  intro K ck sk
  apply compact_pieces ck
  intro u hu
  obtain ⟨a,x,pos,neg⟩ := D.opposed i u (sk hu).1
  obtain ⟨p,hp⟩ := onto (x⁻¹ * i)
  have first : IsOpen {v | 0 < ⟪v,D.v (rotate T i a)⟫} :=
    isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have second : IsOpen {v | ⟪v,D.v (rotate T x a)⟫ < 0} :=
    isOpen_lt (continuous_id.inner continuous_const) continuous_const
  refine ⟨_,(first.inter second).mem_nhds (show _ from ⟨pos,neg⟩),fun W cw nw sw hw =>
    ⟨cw,fun _ hy => (sk (sw hy)).1,nw,{h | φ (π h) = 1},by simp,
      fun S _ => colour_kernel (φ.comp π) S,.inl ⟨p,D.v a,?_,?_⟩⟩⟩
  · intro e
    rw [← D.act_v,e,map_zero,inner_zero_right] at pos
    exact lt_irrefl _ pos
  intro h hh v hv
  change φ (π h) = 1 at hh
  have h1 : φ (i * π h) = φ i := by rw [map_mul,hh,mul_one]
  have h2 : φ (i * π h * (π p)⁻¹) = φ x := by
    rw [map_mul,h1,hp,map_inv,map_mul,map_inv]
    group
  change 0 < ⟪v,D.act _ (D.v a)⟫ ∧ 0 < ⟪v,D.act _ (-D.v a)⟫
  rw [map_neg,inner_neg_right,neg_pos,D.act_v,D.act_v,D.coset _ _ h1,D.coset _ _ h2]
  exact hw hv

/-- A finite-index stage, including the exceptional one-stage situation. -/
theorem Grid.finiteStage [Nonempty P] [Finite (Abelianization M)]
    (d : WordData T) (sh : Short d D.v) (onto : Function.Surjective π)
    (β : G →* Q) (back : M → Q → Prop) :
    ∃ B : Stage π β back, let _ := B.grp; range B.f * B.I = univ := by
  obtain ⟨I,fi,ni,split,all⟩ := reps T
  have repr : ∀ i ∈ I, ∀ g, back i (β g) → ∃ a : T, ∃ j ∈ I, i * π g = T.subtype a * j :=
    fun i _ g _ => split _
  refine ⟨{ L := T, V := Euclid P, H := d.geometry D.v sh, f := T.subtype,
            I := I, fin := fi, ne := ni, frame := D.frame d sh onto repr,
            sectors := fun i _ => D.turns d sh onto repr i },all⟩

end Poly
