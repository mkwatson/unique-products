module

public import Order.Binary.Axis

/-! Rank two abelian point groups, allowing cyclic and trivial subgroups. -/

@[expose] public section

namespace Cross
open Inversion MonoidAlgebra
variable {G P : Type} [Group G] [Group P] [Finite P]

/-- The two cyclic factors may each have order one. -/
structure BasisPair (P : Type*) [Group P] where
  p : P
  q : P
  c : Commute p q
  span : ∀ r : P, ∃ i j : ℕ, r = p ^ i * q ^ j
  disjoint : ∀ r ∈ Subgroup.zpowers p, r ∈ Subgroup.zpowers q → r = 1

def TwoCyclic (P : Type*) [Group P] := ∀ J : Subgroup P, Nonempty (BasisPair J)

namespace BasisPair
def swap (d : BasisPair P) : BasisPair P where
  p := d.q
  q := d.p
  c := d.c.symm
  span r := by
    obtain ⟨i, j, h⟩ := d.span r
    exact ⟨j, i, h.trans ((d.c.pow_left i).pow_right j).eq⟩
  disjoint r u v := d.disjoint r v u

variable [IsMulTorsionFree G] (d : BasisPair P) (π : G →* P) [IsMulCommutative π.ker]
    (onto : Function.Surjective π) [Finite (Abelianization G)] {a b : G}

include onto in
theorem first_ne [Nontrivial G] (hb : π b = d.q) : d.p ≠ 1 := by
  intro he
  have cyclic (g : G) : ∃ j : ℕ, π g = π b ^ j := by
    obtain ⟨i, j, e⟩ := d.span (π g)
    rw [he, one_pow, one_mul, ← hb] at e
    exact ⟨j, e⟩
  have long : π (b ^ orderOf d.q) = 1 := by rw [map_pow, hb, pow_orderOf_eq_one]
  have t : b ^ orderOf d.q = 1 := by
    apply central π onto long
    intro g
    obtain ⟨j, q⟩ := cyclic g
    exact same_action π long (by rw [map_pow, q]) ((Commute.pow_self b _).pow_right j)
  have hb1 := (pow_eq_one_iff.mp t).resolve_right (orderOf_pos _).ne'
  have ht (g : G) : π g = 1 := by
    obtain ⟨j, h⟩ := cyclic g
    rwa [hb1, map_one, one_pow] at h
  obtain ⟨g, ng⟩ := exists_ne (1 : G)
  exact ng (central π onto (ht g) fun x => kernel_commute π g x (ht g) (ht x))

include onto in
theorem leg [Nontrivial G] (ha : π a = d.p) (hb : π b = d.q) :
    Leg a (a ^ orderOf d.p) (b ^ orderOf d.q) (orderOf d.p) := by
  have long : a ≠ 1 := fun e => d.first_ne π onto hb (by rw [← ha, e, map_one])
  have x : π (a ^ orderOf d.p) = 1 := by rw [map_pow, ha, pow_orderOf_eq_one]
  have z : π (b ^ orderOf d.q) = 1 := by rw [map_pow, hb, pow_orderOf_eq_one]
  refine ⟨rfl, ?_, kernel_commute π _ _ x z, (long_of_ne long).pow (orderOf_pos _)⟩
  exact norm_eq π onto a b _ (by rw [map_pow, z, one_pow]) ((Commute.pow_self _ _).pow_left _)
    (by rw [ha, hb]; exact d.c) (by rw [ha, hb]; exact d.span)
    _ (by rw [ha, pow_orderOf_eq_one])

omit [Finite (Abelianization G)] in
theorem product_long {a y z : G} {m : ℕ}
    (l : Leg a y z m) (hz : InfinitePowers z) : InfinitePowers (y * z ^ 2) := by
  apply long_of_ne
  intro e
  have ay : Commute a y := l.pow ▸ Commute.self_pow a m
  have ca : Commute (z ^ 2) a := by
    rw [eq_inv_of_mul_eq_one_right e]; exact ay.inv_right.symm
  have h := l.alt
  rw [ca.mul_pow, l.pow, ← pow_mul] at h
  have j : z ^ (2 * m) = z ^ 0 := by
    rw [pow_zero]; exact mul_right_cancel (h.trans (one_mul _).symm)
  have jm : m = 0 := by have := hz j; omega
  exact l.long.ne_inv (by rw [← l.pow, jm, pow_zero, inv_one])

include onto in
theorem marked [Nontrivial G] (ha : π a = d.p) (hb : π b = d.q) :
    Marked a (a ^ orderOf d.p) (b ^ orderOf d.q) (orderOf d.p)
      ((Subgroup.zpowers d.q).comap π) := by
  have l := d.leg π onto ha hb
  have h := d.swap.leg π onto hb ha
  refine ⟨l, ?_, ?_, ?_, product_long l h.long⟩
  · rw [Subgroup.mem_comap, map_pow, ha, pow_orderOf_eq_one]
    exact Subgroup.one_mem _
  · rw [Subgroup.mem_comap, map_pow, hb, pow_orderOf_eq_one]
    exact Subgroup.one_mem _
  intro i hi lt hq
  rw [Subgroup.mem_comap, map_pow, ha] at hq
  exact pow_ne_one_of_lt_orderOf hi.ne' lt
    (d.disjoint _ ((Subgroup.zpowers d.p).pow_mem (Subgroup.mem_zpowers _) i) hq)

include d onto in
theorem unit [Nontrivial G] :
    ∃ u v : RingG G, u * v = 1 ∧ v * u = 1 ∧ ∀ g c, u ≠ single g c := by
  obtain ⟨a, ha⟩ := onto d.p
  obtain ⟨b, hb⟩ := onto d.q
  apply double (d.marked π onto ha hb) (d.swap.marked π onto hb ha)
  rw [Subgroup.mem_comap, ha]
  exact Subgroup.mem_zpowers _

end BasisPair

theorem trivial_subgroup (tr : Trivial G) (H : Subgroup G) : Trivial H := by
  classical
  intro u v uv vu
  let F : RingG H →+* RingG G := mapDomainRingHom _ H.subtype
  have b := tr (F u) (F v) (by rw [← map_mul, uv, map_one]) (by rw [← map_mul, vu, map_one])
  change (mapDomain H.subtype u).coeff.support.card = 1 at b
  have inj : Function.Injective H.subtype := Subtype.val_injective
  rwa [coeff_mapDomain, Finsupp.mapDomain_support_of_injective inj,
    Finset.card_image_of_injective _ inj] at b

/-- Triviality of binary units forces every nontrivial finitely generated
subgroup to have infinite abelianization. -/
theorem coincidence [IsMulTorsionFree G] (π : G →* P) [IsMulCommutative π.ker]
    (p : TwoCyclic P) :
    (UniqueProds G ↔ Fibres.Diffuse G) ∧ (UniqueProds G ↔ Trivial G) := by
  classical
  refine ⟨(Fibres.diffuse_iff (Fibres.finite_quotient π)).symm,
    fun up u v uv _ => (trivial up u v uv).1, fun tr => Fibres.Local.up ?_⟩
  intro H _ nt
  refine ⟨fun fin => ?_⟩
  let ρ := π.comp H.subtype
  let _ : IsMulCommutative ρ.rangeRestrict.ker := by
    rw [ρ.ker_rangeRestrict]
    exact Fibres.restrict π H
  obtain ⟨u, v, h, k, ne⟩ := (p ρ.range).some.unit ρ.rangeRestrict ρ.rangeRestrict_surjective
  obtain ⟨g, hg⟩ := Finset.card_eq_one.mp (trivial_subgroup tr H u v h k)
  apply ne g (u.coeff g)
  ext i
  by_cases q : i = g
  · subst i; simp
  rw [coeff_single, Finsupp.single_eq_of_ne q]
  exact Finsupp.notMem_support_iff.mp (by simp [hg, q])

end Cross
