module

public import Order.Gardam.Bridge

@[expose] public section

noncomputable section
namespace Cuts.Coordinates
open Index Associates MonoidAlgebra
local notation "mk" => Associates.mk
variable {G : Type*} [Group G] (D : Coordinates G) {k : Type*} [Field k]
variable (u : (Space D k)) (r : Bool) (f g : (Poly k))

theorem zero_cuts {v : (Space D k)} {c : (Poly k)} (n : c ≠ 0) (e : u*v = D.scalar k c)
    (left : ∀ l : (Space D k) →ₗ[(Poly k)] (Poly k), c ∣ l u) : cut (D.turns k) u r = 1 := by
  have b : Bounded (D.turns k) u := D.bounded u ⟨v,c,n,e⟩
  have hc (q : Bool) (i : ℕ) : h (D.turns k) u q i = mk c := by
    apply le_antisymm
    · have z := test1.mp (le_refl (h (D.turns k) u q i)) (D.readForm v) (D.hits u q e i)
      change h (D.turns k) u q i ≤ mk (D.part 0 (u*v)) at z
      rw [e,D.part_scalar,ite_eq_left rfl] at z
      exact z
    exact test1.mpr fun l _ => mk_le_mk_iff_dvd.mpr (left l)
  exact uncoupled (D.turns k) u r b fun q i => (hc q i).trans (hc q 0).symm

theorem inv_unit (p : IsUnit u) : D.Reversible u ∧ cut (D.turns k) u r = 1 := by
  obtain ⟨x,rfl⟩ := p
  have eq : (x.val : (Space D k)) * ↑x⁻¹ = D.scalar k 1 := by simp
  exact ⟨⟨_,_,one_ne_zero,eq⟩,D.zero_cuts _ _ one_ne_zero eq (fun _ => one_dvd _)⟩

theorem single_cut (p : (D.table k).Thin u) (h : u ≠ 0) : cut (D.turns k) u r = 1 := by
  obtain ⟨i,hi⟩ := p
  have e : u = D.piece i (D.part i u) := by
    apply D.separate
    intro j
    rw [D.slice]
    by_cases q : i = j
    · rw [q,ite_eq_left rfl]
    rw [ite_eq_right q]
    by_contra n
    exact q (hi j n).symm
  have n : D.part i u ≠ 0 := by
    intro z
    rw [z,piece,map_zero,zero_mul] at e
    exact h e
  apply D.zero_cuts u r (v:=(of k G) (D.lift i)⁻¹) n
  · conv_lhs => rw [e,piece,mul_assoc,←map_mul,mul_inv_cancel,map_one,mul_one]
  intro l
  conv_rhs => rw [e]
  exact ⟨l ((of k G) (D.lift i)),l.map_smul (D.part i u) ((of k G) (D.lift i))⟩

theorem scal_inv (p : D.Reversible u) (n : f ≠ 0) :
    D.Reversible (D.scalar k f * u) := by
  obtain ⟨v,c,h,e⟩ := p
  exact ⟨v,f*c,mul_ne_zero n h,by rw [mul_assoc,e,map_mul]⟩

theorem left_scal (p : D.Reversible u) (n : f ≠ 0) :
    cut (D.turns k) (D.scalar k f * u) r = cut (D.turns k) u r :=
  same_cut (D.turns k) u r (D.bounded u p) (D.bounded _ (D.scal_inv u f p n))
    (fun _ => scale_ray (D.turns k) u (!r) _ f n)

theorem inv_block (p : D.Reversible u) (nz : f ≠ 0 ∨ g ≠ 0) :
    D.Reversible ((D.table k).block r f g * u) := by
  obtain ⟨v,c,h,e⟩ := p
  let b := (D.axis r).flip c
  let d := c*b
  have nd : d ≠ 0 := mul_ne_zero h ((D.axis r).flip_ne h)
  have fixed : D.twist (sign r) d = d := by
    have a : ((D.turns k) r).σ c = b := (D.matched r).1 c
    change ((D.turns k) r).σ (c*b) = c*b
    rw [map_mul,←a,((D.turns k) r).inv,mul_comm]
  have comm : (D.table k).block r f g * D.scalar k d = D.scalar k d * (D.table k).block r f g := by
    change (D.scalar k f + D.scalar k g * (of k G) (D.lift (sign r))) * D.scalar k d =
      D.scalar k d * (D.scalar k f + D.scalar k g * (of k G) (D.lift (sign r)))
    rw [add_mul,mul_add,mul_assoc,D.transport,fixed,←mul_assoc,←mul_assoc,←map_mul,
        ←map_mul,←map_mul,←map_mul,mul_comm f d,mul_comm g d]
  let y := (D.table k).block r ((D.axis r).flip f) (-g)
  refine ⟨v * D.scalar k b * y,d*(D.axis r).delta f g,
    mul_ne_zero nd ((D.axis r).nonsingular nz),?_⟩
  rw [←mul_assoc,←mul_assoc,mul_assoc _ u,e,mul_assoc _ (D.scalar k c),←map_mul]
  change (D.table k).block r f g * D.scalar k d * y = _
  rw [comm,mul_assoc]
  exact (congrArg (fun z : Space D k => D.scalar k d * z) (D.adj r f g)).trans
    (map_mul (D.scalar k) _ _).symm
end Cuts.Coordinates
