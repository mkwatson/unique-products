module

public import Order.Rotation

/-! Integral affine coordinates for an extension of a finite abelian
group by a lattice. A sum over a section clears all denominators. -/

@[expose] public section

namespace Odd.Affine
noncomputable section
open Finset

variable {G : Type} [Group G]

/-- The abelianization written additively. -/
abbrev H (G : Type) [Group G] := Additive (Abelianization G)

/-- The class of a group element in the additive quotient. -/
def tag (g : G) : H G := Additive.ofMul (Abelianization.of g)

@[simp] theorem tag_mul (g h : G) : tag (g * h) = tag g + tag h :=
  congrArg Additive.ofMul (map_mul Abelianization.of g h)

@[simp] theorem tag_one : tag (1 : G) = 0 := congrArg Additive.ofMul (map_one Abelianization.of)
@[simp] theorem tag_inv (g : G) : tag g⁻¹ = -tag g :=
    congrArg Additive.ofMul (map_inv Abelianization.of g)

theorem ker (g : G) : tag g = 0 ↔ g ∈ commutator G := by
  rw [← Abelianization.ker_of]; rfl

theorem onto : Function.Surjective (tag : G → H G) :=
  fun t => (QuotientGroup.mk'_surjective (commutator G)) t.toMul

theorem basis_exists (A : Type) [AddCommGroup A] [AddGroup.FG A] [IsAddTorsionFree A]
    [Nontrivial A] : ∃ P : Type, Finite P ∧ Nonempty P ∧ Nonempty (A ≃+ (P → ℤ)) := by
  let _ : Module.IsTorsionFree ℤ A := ⟨by
    intro r hr a b e
    have ne : r ≠ 0 := hr.ne_zero
    apply sub_eq_zero.mp
    have z : r • (a - b) = 0 := by rw [smul_sub]; exact sub_eq_zero.mpr e
    cases r with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, natCast_zsmul] at z
      exact (nsmul_eq_zero_iff.mp z).resolve_right (fun hn => ne (by rw [hn]; rfl))
    | negSucc n =>
      rw [Int.negSucc_eq, neg_smul, neg_eq_zero, ← Nat.cast_succ, natCast_zsmul] at z
      exact (nsmul_eq_zero_iff.mp z).resolve_right (by omega)⟩
  let P := Module.Free.ChooseBasisIndex ℤ A
  let e := (Module.Free.chooseBasis ℤ A).equivFun.toAddEquiv
  refine ⟨P, inferInstance, ?_, ⟨e⟩⟩
  by_contra! h
  obtain ⟨x, y, n⟩ := exists_pair_ne A
  exact n (e.injective (funext fun i => isEmptyElim i))

variable {V : Type} [AddCommGroup V] (f : Additive (commutator G) ≃+ V)

/-- Read a vector in the chosen basis as an element of the group. -/
def decode (v : V) : G := (f.symm v).toMul.val

@[simp] theorem dc_tag (v : V) : tag (decode f v) = 0 := (ker _).mpr (f.symm v).toMul.prop
@[simp] theorem dc_zero : decode f 0 = 1 := by rw [decode, map_zero]; rfl
@[simp] theorem dc_add (u v : V) : decode f (u + v) = decode f u * decode f v := by
  rw [decode, map_add]; rfl

theorem dc_inj : Function.Injective (decode f) :=
  fun _ _ h => f.symm.injective (Additive.toMul.injective (Subtype.ext h))

theorem dc_onto {g : G} (hg : tag g = 0) : ∃ v, decode f v = g :=
  ⟨f (Additive.ofMul ⟨g, (ker g).mp hg⟩), by rw [decode, AddEquiv.symm_apply_apply]; rfl⟩

variable [Fintype (H G)] [IsAddTorsionFree V]

include f in
theorem coordinates :
    ∃ (C : Type) (_ : AddCommGroup C) (F : Frame (H G) V C) (e : G ≃* F.Point),
      (∀ g, (e g).h = tag g) ∧
      ∀ v : V, ∃ g ∈ commutator G, (e g).z = Fintype.card (H G) • v := by
  let q := Fintype.card (H G)
  have pos : 0 < q := Fintype.card_pos
  choose r hr using (onto (G := G))
  have act (k : H G) (v : V) : ∃ u, decode f u = (r k)⁻¹ * decode f v * r k :=
    dc_onto f (by simp)
  choose R hR using act
  let rot (k : H G) : V →+ V := AddMonoidHom.mk' (R k) (by
    intro u v
    apply dc_inj f
    rw [hR, dc_add, dc_add, hR, hR]; group)
  have conj (g : G) (v : V) : decode f (rot (tag g) v) = g⁻¹ * decode f v * g := by
    obtain ⟨w, hw⟩ := dc_onto f (g := g * (r (tag g))⁻¹) (by simp [hr])
    have com := congrArg (decode f) (add_comm w v)
    rw [dc_add, dc_add, hw] at com
    change decode f (R (tag g) v) = _
    rw [hR]
    calc
      _ = g⁻¹ * (g * (r (tag g))⁻¹ * decode f v) * r (tag g) := by group
      _ = _ := by rw [com]; group
  have id (v : V) : rot 0 v = v := dc_inj f (by simpa using conj (1 : G) v)
  have comp (k l : H G) (v : V) : rot (k + l) v = rot k (rot l v) := by
    obtain ⟨a, rfl⟩ := onto k
    obtain ⟨b, rfl⟩ := onto l
    apply dc_inj f
    rw [add_comm, ← tag_mul, conj, conj, conj]; group
  have part (k : H G) (g : G) : ∃ v, decode f v = (r (k + tag g))⁻¹ * r k * g :=
    dc_onto f (by simp [hr])
  choose p hp using part
  let z (g : G) := ∑ k, p k g
  have law (a b : G) : z (a * b) = rot (tag b) (z a) + z b := by
    have shift : ∑ k, p (k + tag a) b = ∑ k, p k b := Equiv.sum_comp (Equiv.addRight _) (p · b)
    unfold z
    rw [← shift, map_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    apply dc_inj f
    rw [add_comm (rot _ _), dc_add, conj, hp, hp, hp, tag_mul, add_assoc k]; group
  have value (v : V) : z (decode f v) = q • v := by
    have atK (k : H G) : p k (decode f v) = v := dc_inj f (by rw [hp]; simp)
    simp [z, atK, q]
  let N := (AddMonoidHom.mk' (fun v : V => q • v) (fun _ _ => smul_add ..)).range
  let π := QuotientAddGroup.mk' N
  let mark (t : H G) := π (z (r t))
  have atTag (g : G) : π (z g) = mark (tag g) := by
    obtain ⟨v, hv⟩ := dc_onto f (g := (r (tag g))⁻¹ * g) (by simp [hr])
    have e : r (tag g) * decode f v = g := by rw [hv]; group
    have a := law (r (tag g)) (decode f v)
    rw [e, dc_tag, id, value] at a
    exact QuotientAddGroup.eq_iff_sub_mem.mpr ⟨v, show q • v = z g - z (r (tag g)) by
      rw [a, add_sub_cancel_left]⟩
  have fibre (t : H G) (v : V) (hv : π v = mark t) : ∃ g, tag g = t ∧ z g = v := by
    obtain ⟨u, hu⟩ : v - z (r t) ∈ N := QuotientAddGroup.eq_iff_sub_mem.mp hv
    change q • u = v - z (r t) at hu
    exact ⟨r t * decode f u, by simp [hr], by rw [law, dc_tag, id, value, hu, add_sub_cancel]⟩
  let F : Frame (H G) V (V ⧸ N) :=
    { R := rot
      rot := comp
      id := id
      grade := π
      mark := mark
      advance := by
        intro t v hv s
        obtain ⟨g, rfl, rfl⟩ := fibre t v hv
        have a := atTag (g * r s)
        rw [law, tag_mul, hr, map_add] at a
        exact eq_sub_iff_add_eq.mpr a
      rep := fun t => z (r t)
      lift := fun _ => rfl }
  let u : G →* F.Point := MonoidHom.mk' (fun g => ⟨tag g, z g, atTag g⟩)
    (fun a b => Frame.Point.ext (tag_mul a b) (law a b))
  have inj : Function.Injective u := by
    intro a b he
    have ab : tag a = tag b := congrArg Frame.Point.h he
    have zz : z a = z b := congrArg Frame.Point.z he
    obtain ⟨v, hv⟩ := dc_onto f (g := a⁻¹ * b) (by simp [ab])
    have e := law a (decode f v)
    rw [dc_tag, id, value, hv, mul_inv_cancel_left, zz] at e
    have nz : q • v = 0 := add_left_cancel (e.symm.trans (add_zero _).symm)
    rw [(nsmul_eq_zero_iff.mp nz).resolve_right pos.ne', dc_zero] at hv
    exact (inv_mul_eq_one.mp hv.symm)
  have sur : Function.Surjective u := by
    intro a
    obtain ⟨g, hj, hk⟩ := fibre a.h a.z a.ok
    exact ⟨g, Frame.Point.ext hj hk⟩
  exact ⟨_, inferInstance, F, MulEquiv.ofBijective u ⟨inj, sur⟩, fun _ => rfl,
    fun v => ⟨decode f v, (ker _).mp (dc_tag f v), value v⟩⟩

end

end Odd.Affine
