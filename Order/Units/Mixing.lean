module

public import Order.Units.RootFactor
@[expose] public section
noncomputable section

namespace Coincide.Roots
open Inversion MonoidAlgebra
variable (R : Type*) [Ring R] {G : Type*} [Group G] (d : Roots G)
local notation "ι" => of R G
local notation "A" => ι d.a
local notation "C" => ι d.c
local notation "Y" => ι d.y
local notation "V" => ι (d.y⁻¹)
local notation "Z" => ι d.z
local notation "W" => MonoidAlgebra R G

theorem degree : 0 < d.n := by
  by_contra! h
  have e := d.left
  rw [Nat.eq_zero_of_le_zero h, pow_zero] at e
  exact d.longY.ne_inv (by rw [← e, inv_one])

theorem az : ¬Commute d.a d.z := by
  intro h
  have e := d.right
  rw [h.mul_pow, d.left] at e
  have q : d.z ^ d.n = d.z ^ 0 := by
    rw [pow_zero]
    exact mul_left_cancel (e.trans (mul_one d.y).symm)
  exact d.degree.ne' (d.longZ q)

theorem notCentral [Nontrivial R] : ¬Commute (d.ρ R) Z := by
  intro h
  rw [d.expand R] at h
  let P := geom A d.n
  have cD : Commute (1 - Y) Z := (Commute.one_left _).sub_left (d.zyR R).symm
  have x : Commute (P * A) Z := by
    apply commute_cancel (diffReg R d.longZ).right
      ((Commute.one_left _).sub_left (.refl _))
    simpa only [add_sub_cancel_left] using h.sub_left cD
  have pe : P * (1 - A) = 1 - Y := by unfold P geom; rw [geom_sum_mul_neg, d.an R]
  have pf : (1 - A) * P = 1 - Y := by unfold P geom; rw [mul_neg_geom_sum, d.an R]
  have pc : Commute P Z := by
    rw [mul_sub, mul_one] at pe
    have k := cD.add_left x
    rw [← pe, sub_add_cancel] at k
    exact k
  have reg := (diffReg R d.longY).left
  rw [← pf] at reg
  have eq := (commute_cancel_left reg.of_mul pc x).eq
  rw [← map_mul, ← map_mul] at eq
  exact d.az (of_injective (R := R) eq)

theorem a_order : InfinitePowers d.a := by
  intro i j h
  apply d.longY
  change d.a ^ i = d.a ^ j at h
  change d.y ^ i = d.y ^ j
  rw [← d.left, ← pow_mul, ← pow_mul, Nat.mul_comm d.n i, Nat.mul_comm d.n j, pow_mul, pow_mul, h]

theorem atOne : (d.ρ R).coeff 1 = 1 := by
  classical
  have pos : (geom A d.n).coeff 1 = 1 := by
    unfold geom
    rw [coeff_sum, Finsupp.finsetSum_apply,
      Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr d.degree)]
    · simp [one_def]
    intro i _ ne
    have h : (1 : G) ≠ d.a ^ i := by
      intro e
      exact ne (d.a_order (e.symm.trans (pow_zero _).symm))
    rw [← map_pow, of_apply, coeff_single, Finsupp.single_eq_of_ne h]
  have neg : (geom A d.n * (A * Z)).coeff 1 = 0 := by
    unfold geom
    rw [Finset.sum_mul, coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h : (1 : G) ≠ d.a ^ i * (d.a * d.z) := by
      intro e
      rw [← mul_assoc, ← pow_succ] at e
      have eq := eq_inv_of_mul_eq_one_right e.symm
      exact d.az (by rw [eq]; exact (Commute.self_pow _ _).inv_right)
    rw [← map_pow, ← map_mul, ← map_mul, of_apply, coeff_single, Finsupp.single_eq_of_ne h]
  rw [ρ, mul_sub, mul_one, coeff_sub, Finsupp.sub_apply, pos, neg, sub_zero]

theorem notReversed [Nontrivial R] : Z * d.ρ R * Z ≠ d.ρ R := by
  intro h
  have all (n : ℕ) : Z ^ n * d.ρ R * Z ^ n = d.ρ R := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        _ = Z * (Z ^ n * d.ρ R * Z ^ n) * Z := by
          conv_lhs => lhs; lhs; rw [pow_succ']
          rw [pow_succ Z n]
          simp only [mul_assoc]
        _ = _ := by rw [ih, h]
  apply Set.infinite_range_of_injective (d.longZ.pow (show 0 < 2 by decide))
  apply (d.ρ R).coeff.support.finite_toSet.subset
  rintro _ ⟨n, rfl⟩
  apply Finsupp.mem_support_iff.mpr
  have eq := all n
  rw [← map_pow] at eq
  have q := congrArg (fun z : W => z.coeff ((d.z ^ n * 1) * d.z ^ n)) eq
  simp only [of_apply, coeff_mul_single_mul, coeff_single_mul_mul, d.atOne R] at q
  simp only [mul_one] at q
  change (d.ρ R).coeff ((d.z ^ 2) ^ n) ≠ 0
  rw [← pow_mul, Nat.mul_comm, pow_mul, pow_two, ← q]
  exact one_ne_zero

theorem ry : Commute (d.ρ R) Y :=
  (gcom (d.ayR R) _).mul_left
    ((Commute.one_left _).sub_left ((d.ayR R).mul_left (d.zyR R)))
theorem rv : Commute (d.ρ R) V :=
  (gcom (d.avR R) _).mul_left
    ((Commute.one_left _).sub_left ((d.avR R).mul_left (d.zvR R)))

theorem linear : d.k R - d.ρ R = d.k R * C - d.t R * d.ρ R := by
  have h := d.kf R
  rw [f, Roots.h, mul_sub, mul_one, sub_mul, one_mul, sub_eq_sub_iff_add_eq_add] at h
  rw [sub_eq_sub_iff_add_eq_add]
  exact h.trans (add_comm _ _)

theorem mixed₁ [Nontrivial R] : ¬Commute (d.k R) Y := by
  intro k
  have kv : Commute (d.k R) V := by
    apply (monoReg R d.y).right
    change d.k R * V * Y = V * d.k R * Y
    rw [mul_assoc, d.vy R, mul_one, mul_assoc, k.eq, ← mul_assoc, d.vy R, one_mul]
  have c : SemiconjBy (d.k R * C) Y V :=
    (show SemiconjBy (d.k R) V V from kv).mul_left (d.cy R)
  have e := split_unique (gapReg R d.longY) (k.sub_left (d.ry R))
    (c.sub_left ((d.ty R).mul_left (d.ry R))) (d.linear R)
  have h := d.linear R
  rw [e, eq_comm, sub_eq_zero, sub_eq_zero.mp e] at h
  have q := ((show SemiconjBy (d.ρ R) C (d.t R) from h).pow_right d.m).eq
  rw [d.cm R, d.tm R] at q
  exact d.notCentral R q

theorem mixed₂ [Nontrivial R] : ¬SemiconjBy (d.k R) Y V := by
  intro k
  have kv : SemiconjBy (d.k R) V Y := by
    apply (monoReg R d.y).right
    change d.k R * V * Y = Y * d.k R * Y
    rw [mul_assoc, d.vy R, mul_one, mul_assoc, k.eq, ← mul_assoc, d.yv R, one_mul]
  have c : Commute (d.k R * C) Y := kv.mul_left (d.cy R)
  have b : d.ρ R + d.k R * C = d.k R + d.t R * d.ρ R := by
    rw [add_comm]
    exact (sub_eq_sub_iff_add_eq_add.mp (d.linear R)).symm
  have e := split_unique (gapReg R d.longY) ((d.ry R).add_left c)
    (k.add_left ((d.ty R).mul_left (d.ry R))) b
  have q : d.t R * d.ρ R * C = d.ρ R := by
    rw [e, eq_comm] at b
    rw [add_eq_zero_iff_eq_neg'] at b
    rw [b, neg_mul]
    exact (eq_neg_of_add_eq_zero_left e).symm
  have all (n : ℕ) : (d.t R) ^ n * d.ρ R * C ^ n = d.ρ R := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' (d.t R), pow_succ C]
      calc
        _ = d.t R * ((d.t R) ^ n * d.ρ R * C ^ n) * C := by simp only [mul_assoc]
        _ = _ := by rw [ih, q]
  specialize all d.m
  rw [d.tm R, d.cm R] at all
  exact d.notReversed R all

end Coincide.Roots
end
