module
public import Order.Polycyclic.Reduction.Characters

/-! Descent in a polycyclic group, using one character at a time. -/
@[expose] public section
namespace Poly
open Subgroup hiding commutator
open scoped commutatorElement
variable {G : Type} [Group G]

theorem Polycyclic.minimal (h : Polycyclic G) (P : Subgroup G → Prop)
    (ex : ∃ D, D.Normal ∧ P D) :
    ∃ D, D.Normal ∧ P D ∧ ∀ E : Subgroup G, E.Normal → P E → E ≤ D → E.relIndex D ≠ 0 := by
  classical
  by_contra! bad
  let S := {D : Subgroup G // D.Normal ∧ P D}
  choose next hn hp le zero using fun d : S => bad d.val d.property.1 d.property.2
  obtain ⟨a,na,pa⟩ := ex
  let d : ℕ → S := Nat.rec ⟨a,na,pa⟩ fun _ x => ⟨next x,hn x,hp x⟩
  obtain ⟨n,hn⟩ := h.tail (fun i => (d i).val) (antitone_nat_of_succ_le (fun i => le (d i)))
    (fun i => (d i).property.1)
  exact hn n le_rfl (zero (d n))

variable (D : Subgroup G) [D.Normal] [Group.FG D]

theorem infinite_drop (pc : Polycyclic G) [Infinite (Abelianization D)] :
    ∃ H : Subgroup G, H.Normal ∧ H.FiniteIndex ∧ (⁅⁅H,H⁆,D⁆).relIndex D = 0 := by
  have := Chars.fd (G := D)
  have := Chars.nt (G := D)
  obtain ⟨K,fk,f,nf,χ,hχ⟩ := Linear.virtual_eigen (Chars.act D) pc
  have fix : ⁅K,K⁆ ≤ fixes (Chars.hom f) := by
    apply commutator_le.mpr
    intro x hx y hy a
    let u : K := ⟨x,hx⟩
    let v : K := ⟨y,hy⟩
    have eq : χ (⁅u,v⁆⁻¹) = 1 := by
      rw [commutatorElement_def,mul_inv_rev,mul_inv_rev,mul_inv_rev,inv_inv,inv_inv]
      simp only [map_mul]
      rw [mul_left_comm (χ u),← mul_assoc,← map_mul χ,mul_inv_cancel,
        map_one,one_mul,← map_mul χ,mul_inv_cancel,map_one]
    have e := hχ (⁅u,v⁆⁻¹)
    rw [eq,one_smul] at e
    have e' : f.val (rotate D (⁅x,y⁆⁻¹)⁻¹ a) = f.val a := congrFun (congrArg Subtype.val e) a
    rw [inv_inv] at e'
    exact congrArg Multiplicative.ofAdd e'
  let H := K.normalCore
  refine ⟨H,inferInstance,inferInstance,?_⟩
  by_contra hi
  have sub : ⁅H,H⁆ ≤ fixes (Chars.hom f) :=
    (commutator_mono K.normalCore_le K.normalCore_le).trans fix
  apply nf
  exact Subtype.ext (funext (fixed_zero ⟨hi⟩ f.val f.property
    (fun _ hk a => Multiplicative.ofAdd.injective (sub hk a))))

theorem finite_drop [Finite (Abelianization D)] :
    ∃ H : Subgroup G, H.FiniteIndex ∧ ⁅⁅H,H⁆,D⁆ ≤ ⁅D,D⁆ := by
  let φ : D →* Abelianization D := Abelianization.of
  let H := fixes φ
  refine ⟨H,fixes_index φ (fun _ => Set.toFinite _),?_⟩
  have e : φ.ker.map D.subtype = ⁅D,D⁆ := by
    unfold φ
    rw [Abelianization.ker_of,_root_.commutator,map_commutator,← MonoidHom.range_eq_map,
      D.range_subtype]
  rw [← e]
  apply commutator_le.mpr
  intro k hk x hx
  let a : D := ⟨x,hx⟩
  have h : φ (rotate D k a) = φ a := commutator_le_self H hk a
  refine ⟨rotate D k a * a⁻¹,?_,rfl⟩
  change φ (rotate D k a * a⁻¹) = 1
  rw [map_mul,map_inv,h,mul_inv_cancel]

end Poly
