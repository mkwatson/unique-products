module

public import Order.Combine
public import Order.Indicable

@[expose] public section

namespace Odd.Affine
noncomputable section
open Finset

variable {G B : Type} [Group G] [CommGroup B]

theorem killed (π : G →* B) {g} (hg : tag g = 0) : π g = 1 := by
  have eq : Abelianization.of g = 1 := Additive.ofMul.injective hg
  rw [← Abelianization.lift_apply_of π, eq, map_one]

theorem abelian_derived (π : G →* B) [IsMulCommutative π.ker] :
    IsMulCommutative (commutator G) := by
  have mem (g : commutator G) : g.val ∈ π.ker := killed π ((ker g.val).mpr g.prop)
  exact ⟨⟨fun g h => Subtype.ext (congrArg (fun x : π.ker => x.val)
    (mul_comm' (⟨g.val, mem g⟩ : π.ker) ⟨h.val, mem h⟩))⟩⟩

end

end Odd.Affine

namespace Fibres
open Finset
noncomputable section

variable {G H : Type} [Group G] [Group H]

open scoped Classical in
theorem torsionFree (up : UniqueProds G) : IsMulTorsionFree G := by
  have tf (x : G) (n : ℕ) (pos : n ≠ 0) (kill : x ^ n = 1) : x = 1 := by
    let A := (range n).image (fun j => x ^ j)
    have one : 1 ∈ A := mem_image.mpr ⟨0, mem_range.mpr (Nat.pos_of_ne_zero pos), pow_zero _⟩
    have step (y) (hy : y ∈ A) : x * y ∈ A := by
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
      rw [← pow_succ']
      rcases (show j + 1 ≤ n from mem_range.mp hj).eq_or_lt with h | h
      · rwa [show j + 1 = n from h, kill]
      exact mem_image.mpr ⟨_, mem_range.mpr h, rfl⟩
    obtain ⟨a, ha, b, hb, un⟩ := up.uniqueMul_of_nonempty (show ({1, x} : Finset G).Nonempty from
      insert_nonempty ..) (show A.Nonempty from ⟨_, one⟩)
    rcases mem_insert.mp ha with rfl | h
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos
      have aux (i : ℕ) : x ^ i * b ∈ A := by
        induction i with
        | zero => simpa using hb
        | succ i ih => rw [pow_succ', mul_assoc]; exact step _ ih
      exact (un (by simp : x ∈ ({1, x} : Finset G)) (aux m)
        (by rw [← mul_assoc, ← pow_succ', kill])).1
    rw [mem_singleton.mp h] at un
    exact (un (mem_insert_self ..) (step b hb) (one_mul _)).1.symm
  apply (isMulTorsionFree_iff G).mpr
  intro n hn a b com h
  exact mul_inv_eq_one.mp (tf _ _ hn (by rw [com.inv_right.mul_pow, inv_pow, h, mul_inv_cancel]))

theorem torsion_image (f : G →* H) {x : G} (h : IsOfFinOrder x) : IsOfFinOrder (f x) := by
  obtain ⟨n, p, z⟩ := h.exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, p, by rw [← map_pow, z, map_one]⟩

/-- Quotient coordinates for a finitely generated subgroup which contains
the section. Conjugate sums in it can be checked in the ambient group. -/
theorem descend [Fintype H] [IsMulTorsionFree G]
    (π : G →* H) [IsMulCommutative π.ker] (r : H → G) (sec : ∀ h, π (r h) = h)
    (K : Subgroup G) [Group.FG K] [Nontrivial K] (inc : ∀ h, r h ∈ K)
    (tor : ∀ x : K, IsOfFinOrder (Abelianization.of x.val)) : ¬UniqueProds K := by
  let _ : CommGroup π.ker := { (inferInstance : Group π.ker) with mul_comm := mul_comm' }
  let C := chart π r sec (AddEquiv.refl (Additive π.ker))
  let ρ := π.comp K.subtype
  let j : ρ.ker → π.ker := fun y => ⟨y.val.val, y.prop⟩
  have inj : Function.Injective j := fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun t : π.ker
      => t.val) e))
  let _ : CommGroup ρ.ker :=
    { (inferInstance : Group ρ.ker) with mul_comm := fun a b => inj (mul_comm (j a) (j b)) }
  let _ : ρ.ker.FiniteIndex := Subgroup.finiteIndex_ker _
  let _ : Group.FG ρ.ker := ρ.ker.fg_of_index_ne_zero
  obtain ⟨x, hx⟩ := exists_ne (1 : K)
  have mem : x ^ Nat.card H ∈ ρ.ker := by rw [MonoidHom.mem_ker, map_pow]; exact pow_card_eq_one'
  let _ : Nontrivial ρ.ker := ⟨⟨⟨_, mem⟩, 1, fun e => hx
    (IsMulTorsionFree.eq_of_pow_eq_pow_of_commute (Nat.card_pos (α := H)).ne'
      (Commute.one_right x) ((show x ^ Nat.card H = 1 from congrArg Subtype.val e).trans
        (one_pow _).symm))⟩⟩
  obtain ⟨P, fi, np, ⟨e⟩⟩ := Odd.Affine.basis_exists (Additive ρ.ker)
  let _ := Fintype.ofFinite P
  let D := chart ρ (fun h => ⟨r h, inc h⟩) sec e
  let L : Vec P →+ Additive π.ker := AddMonoidHom.mk'
    (fun v => Additive.ofMul (j (e.symm v).toMul)) (by intros; rw [map_add]; rfl)
  have l (v) : C.tr (L v) = (D.tr v).val := rfl
  have sum (v) : ∑ s, D.turn s v = 0 := by
    have hi : Function.Injective L := fun a b e' => D.inj (Subtype.ext
      ((l a).symm.trans ((congrArg C.tr e').trans (l b))))
    apply hi
    have z : ∑ s, C.turn s (L v) = 0 := by
      have ord := torsion_image (Abelianization.lift C.total) (tor (D.tr v))
      rw [Abelianization.lift_apply_of, ← l] at ord
      exact congrArg Multiplicative.toAdd ((isOfFinOrder_iff_eq_one _).mp ord)
    rw [map_zero, map_sum, ← z]
    apply sum_congr rfl
    intro s _
    apply C.inj
    rw [l, D.turn_val, C.turn_val, l]; rfl
  obtain ⟨_, _, a, b, _, bad⟩ := D.balanced sum _ Nat.card_pos (fun _ => pow_card_eq_one')
  intro up
  obtain ⟨a, ha, b, hb, u⟩ := up.uniqueMul_of_nonempty a b
  exact bad a ha b hb u

/-- No finite generation assumption on the ambient group. -/
theorem obstruction [Nontrivial G] [Finite (Abelianization G)] [Finite H]
    (π : G →* H) [IsMulCommutative π.ker] : ¬UniqueProds G := by
  intro up
  let _ := torsionFree up
  let _ := Fintype.ofFinite π.range
  let ρ := π.rangeRestrict
  let _ : IsMulCommutative ρ.ker := by rw [show ρ.ker =
      π.ker from π.ker_rangeRestrict]; infer_instance
  choose r sec using π.rangeRestrict_surjective
  obtain ⟨a, na⟩ := exists_ne (1 : G)
  let S := insert a (Set.range r)
  let K := Subgroup.closure S
  let _ : Group.FG K := closure_fg ((Set.finite_range _).insert a)
  let _ : Nontrivial K := ⟨⟨⟨a, Subgroup.subset_closure (Set.mem_insert a _)⟩, 1,
    fun e => na (congrArg Subtype.val e)⟩⟩
  exact descend ρ r sec K (fun h => Subgroup.subset_closure (Set.mem_insert_of_mem _ ⟨h, rfl⟩))
    (fun _ => isOfFinOrder_of_finite _)
    (UniqueProds.of_injective_mulHom K.subtype.toMulHom Subtype.val_injective up)

theorem metabelian_obstruction [Nontrivial G] [Finite (Abelianization G)]
    [IsMulCommutative (commutator G)] : ¬UniqueProds G := by
  let _ : IsMulCommutative (Abelianization.of (G := G)).ker := by
    rw [Abelianization.ker_of]; infer_instance
  exact obstruction Abelianization.of

theorem restrict {T : Type} [Group T] (π : G →* T) [IsMulCommutative π.ker] (K : Subgroup G) :
    IsMulCommutative (π.comp K.subtype).ker := by
  let lift (a : (π.comp K.subtype).ker) : π.ker := ⟨a.val.val, a.prop⟩
  exact ⟨⟨fun a b => Subtype.ext (Subtype.ext (congrArg (fun t : π.ker => t.val) (mul_comm' (lift a)
      (lift b))))⟩⟩

theorem metabelian [IsMulCommutative (commutator G)] : UniqueProds G ↔ Local G := by
  refine ⟨fun up K fg nt => ?_, Local.up⟩
  let π := Abelianization.of (G := G)
  let _ : IsMulCommutative π.ker := by rw [show π.ker =
      _ from Abelianization.ker_of G]; infer_instance
  let _ := restrict π K
  let _ := Odd.Affine.abelian_derived (π.comp K.subtype)
  exact ⟨fun h => metabelian_obstruction (G := K)
    (UniqueProds.of_injective_mulHom K.subtype.toMulHom Subtype.val_injective up)⟩

theorem finite_quotient [Finite H] (π : G →* H) [IsMulCommutative π.ker] :
    UniqueProds G ↔ Local G := by
  refine ⟨fun up K fg nt => ?_, Local.up⟩
  let _ := restrict π K
  exact ⟨fun h => obstruction (π.comp K.subtype)
    (UniqueProds.of_injective_mulHom K.subtype.toMulHom Subtype.val_injective up)⟩

theorem virtually_abelian (A : Subgroup G) [A.FiniteIndex] [IsMulCommutative A] :
    UniqueProds G ↔ Local G := by
  let N := A.normalCore
  let _ : IsMulCommutative N := ⟨⟨fun x y => Subtype.ext (congrArg (fun t : A => t.val)
    (mul_comm' (⟨x.val, A.normalCore_le x.prop⟩ : A) ⟨y.val, A.normalCore_le y.prop⟩))⟩⟩
  let _ : IsMulCommutative (QuotientGroup.mk' N).ker := by
      rw [QuotientGroup.ker_mk']; infer_instance
  exact finite_quotient (QuotientGroup.mk' N)

theorem left_iff (h : UniqueProds G ↔ Local G) : Left G ↔ UniqueProds G :=
  ⟨fun l => (diffuse_of_left l).up, fun u => (h.mp u).left⟩

theorem diffuse_iff (h : UniqueProds G ↔ Local G) : Diffuse G ↔ UniqueProds G :=
  ⟨fun d => d.up, fun u => diffuse_of_left (h.mp u).left⟩

theorem bieberbach (A : Subgroup G) [A.FiniteIndex] [IsMulCommutative A] :
    Diffuse G ↔ UniqueProds G := diffuse_iff (virtually_abelian A)

theorem diffuse_metabelian [IsMulCommutative (commutator G)] :
    Diffuse G ↔ UniqueProds G := diffuse_iff metabelian

end

end Fibres
