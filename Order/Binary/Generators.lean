module

public import Order.Binary.Plane
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-! A subgroup inherits a generating pair. A pair with maximal first
order allows a Euclidean division on the relation of the second generator. -/

@[expose] public section

namespace Cross
open Subgroup
variable {P : Type*} [CommGroup P] [Finite P]

def Spans {G : Type*} [Group G] (x y : G) : Prop :=
  ∀ w : G, ∃ i j : ℕ, w = x ^ i * y ^ j

theorem subpair {x y : P} (h : Spans x y) (J : Subgroup P) :
    ∃ u v : J, Spans u v := by
  let π := (QuotientGroup.mk' (zpowers x)).comp J.subtype
  have k := (QuotientGroup.eq_one_iff (N := zpowers x) x).mpr (mem_zpowers x)
  let q := QuotientGroup.mk' (zpowers x)
  have qx : q x = 1 := k
  let : IsCyclic (P ⧸ zpowers x) := by
    refine ⟨q y, ?_⟩
    intro z
    obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨i, j, e⟩ := h p
    refine ⟨(j : ℤ), ?_⟩
    change q y ^ (j : ℤ) = q p
    rw [zpow_natCast, e, map_mul, map_pow, map_pow, qx, one_pow, one_mul]
  let ι : π.ker →* zpowers x := (J.subtype.comp π.ker.subtype).codRestrict (zpowers x)
    (fun t => (QuotientGroup.eq_one_iff _).mp t.property)
  let : IsCyclic π.ker := isCyclic_of_injective ι (by
    intro i j e
    exact Subtype.ext (Subtype.ext (congrArg (fun v : zpowers x => v.val) e)))
  obtain ⟨u, hu⟩ := IsCyclic.exists_monoid_generator (α := π.ker)
  obtain ⟨r, hr⟩ := IsCyclic.exists_monoid_generator (α := π.range)
  obtain ⟨v, hv⟩ := π.rangeRestrict_surjective r
  refine ⟨u.val, v, ?_⟩
  intro w
  obtain ⟨j, hj⟩ := (Submonoid.mem_powers_iff _ _).mp (hr (π.rangeRestrict w))
  rw [← hv, ← map_pow] at hj
  have eq : π (v ^ j) = π w := congrArg Subtype.val hj
  have mem : w / v ^ j ∈ π.ker := by rw [MonoidHom.mem_ker, map_div, eq, div_self']
  obtain ⟨i, hi⟩ := (Submonoid.mem_powers_iff _ _).mp (hu ⟨_, mem⟩)
  have e : u.val ^ i = w / v ^ j := congrArg Subtype.val hi
  exact ⟨i, j, by rw [e, div_mul_cancel]⟩

theorem basis_of_spans {u v : P} (h : Spans u v) : Nonempty (BasisPair P) := by
  let T := {x : P // ∃ y, Spans x y}
  let : Nonempty T := ⟨⟨u, v, h⟩⟩
  obtain ⟨X, top⟩ := Finite.exists_max (fun t : T => orderOf t.val)
  let x := X.val
  obtain ⟨y, xy⟩ := X.property
  let q := QuotientGroup.mk' (zpowers x)
  let n := orderOf (q y)
  have hn : 0 < n := orderOf_pos _
  have qx : q x = 1 := (QuotientGroup.eq_one_iff x).mpr (mem_zpowers x)
  have mem : y ^ n ∈ zpowers x := (QuotientGroup.eq_one_iff _).mp
    (show q (y ^ n) = 1 by rw [map_pow, pow_orderOf_eq_one])
  obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr mem)
  let z := y / x ^ (k / n)
  have qz : q z = q y := by unfold z; rw [map_div, map_pow, qx, one_pow, div_one]
  have xz : Spans x z := by
    intro w
    obtain ⟨i, j, e⟩ := xy w
    refine ⟨i + (k / n) * j, j, ?_⟩
    change w = x ^ (i + (k / n) * j) * (y / x ^ (k / n)) ^ j
    rw [e, pow_add, pow_mul, div_pow, mul_assoc, mul_comm ((x ^ (k / n)) ^ j), div_mul_cancel]
  have bound : orderOf z ≤ orderOf x := top ⟨z, x, fun w => by
    obtain ⟨i, j, e⟩ := xz w
    exact ⟨j, i, e.trans (mul_comm _ _)⟩⟩
  have rel : z ^ n = x ^ (k % n) := by
    unfold z
    rw [div_pow, ← hk, ← pow_mul, Nat.mul_comm (k / n), div_eq_iff_eq_mul, ← pow_add,
      Nat.mod_add_div]
  have dv : n ∣ orderOf z := by
    have e := orderOf_map_dvd q z
    rwa [qz] at e
  obtain ⟨l, hl⟩ := dv
  have lp : 0 < l := Nat.pos_of_ne_zero (fun e => (orderOf_pos z).ne' (by rw [hl, e, mul_zero]))
  have eq : x ^ ((k % n) * l) = 1 := by rw [pow_mul, ← rel, ← pow_mul, ← hl, pow_orderOf_eq_one]
  have lt : (k % n) * l < orderOf x := (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt k hn) lp).trans_le
    (hl ▸ bound)
  have zero : (k % n) * l = 0 := by
    by_contra ne
    exact pow_ne_one_of_lt_orderOf ne lt eq
  rw [(Nat.mul_eq_zero.mp zero).resolve_right lp.ne', pow_zero] at rel
  refine ⟨⟨x, z, mul_comm _ _, xz, ?_⟩⟩
  intro r hx hz
  obtain ⟨i, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr hz)
  have a : q (z ^ i) = 1 := (QuotientGroup.eq_one_iff _).mpr hx
  rw [map_pow, qz] at a
  obtain ⟨t, ht⟩ := orderOf_dvd_of_pow_eq_one a
  rw [ht, pow_mul, rel, one_pow]

theorem all_subgroups {x y : P} (h : Spans x y) : TwoCyclic P := by
  intro J
  obtain ⟨u, v, q⟩ := subpair h J
  exact basis_of_spans q

theorem two_generators {Q : Type*} [Group Q] [Finite Q] {x y : Q}
    (c : Commute x y) (span : Spans x y) : TwoCyclic Q := by
  let : CommGroup Q := { (inferInstance : Group Q) with
    mul_comm := fun a b => by
      obtain ⟨i, j, rfl⟩ := span a
      obtain ⟨k, l, rfl⟩ := span b
      exact ((((Commute.refl x).pow_left i).pow_right k).mul_right
        ((c.pow_left i).pow_right l)).mul_left
          (((c.symm.pow_left j).pow_right k).mul_right
            (((Commute.refl y).pow_left j).pow_right l)) }
  exact all_subgroups span

end Cross
