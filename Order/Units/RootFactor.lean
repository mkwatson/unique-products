module

public import Order.Units.Twist
public import Mathlib.Algebra.CharP.Two

/-! A factorization of (1-y)(1-y⁻¹) over an arbitrary ring. -/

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

def geom {B : Type*} [Ring B] (x : B) (n : ℕ) := ∑ i ∈ Finset.range n, x ^ i

theorem gcom {B : Type*} [Ring B] {x y : B} (h : Commute x y) (n : ℕ) :
    Commute (geom x n) y := Commute.sum_left _ _ _ fun i _ => h.pow_left i

theorem ay : Commute d.a d.y := d.left ▸ Commute.self_pow d.a d.n
theorem cz : Commute d.c d.z := d.top ▸ Commute.self_pow d.c d.m

theorem ayR : Commute A Y := d.ay.map _
theorem avR : Commute A V := d.ay.inv_right.map _
theorem zyR : Commute Z Y := d.yz.symm.map _
theorem zvR : Commute Z V := d.yz.symm.inv_right.map _
theorem yvR : Commute Y V := (Commute.refl d.y).inv_right.map _
theorem yv : Y * V = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
theorem vy : V * Y = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
theorem cy : SemiconjBy C Y V := (show SemiconjBy d.c d.y d.y⁻¹ from d.flip).map _
theorem cv : SemiconjBy C V Y := by
  have h := (show SemiconjBy d.c d.y d.y⁻¹ from d.flip).inv_right
  rw [inv_inv] at h
  exact h.map _
theorem an : A ^ d.n = Y := by rw [← map_pow, d.left]
theorem bn : (A * Z) ^ d.n = Y := by rw [← map_mul, ← map_pow, d.right]
theorem cm : C ^ d.m = Z := by rw [← map_pow, d.top]

def t : W := -(Y * C)
def f : W := 1 - C
def h : W := 1 - d.t R
def σ : W := (1 - Y) * (1 - V)
def ρ : W := geom A d.n * (1 - A * Z)
def ρ' : W := -V * (geom (A * Z) d.n * (1 - A))
def k : W := 1 - Y + d.h R * (geom A d.n * A) * geom C d.m
def l : W := 1 - V + d.f R * (V * (geom (A * Z) d.n * A)) * geom (d.t R) d.m

theorem ty : SemiconjBy (d.t R) Y V :=
  ((show SemiconjBy Y V V from d.yvR R).mul_left (d.cy R)).neg_left
theorem tv : SemiconjBy (d.t R) V Y :=
  ((show SemiconjBy Y Y Y from Commute.refl Y).mul_left (d.cv R)).neg_left

theorem σeq : d.σ R = 1 + 1 - (Y + V) := by
  unfold σ
  rw [sub_mul, mul_sub, mul_sub, d.yv R, one_mul, one_mul, mul_one]
  abel

theorem tD : SemiconjBy (1 - Y) C (d.t R) := by
  change (1 - Y) * C = -(Y * C) * (1 - Y)
  rw [neg_mul, mul_sub (Y * C), mul_one, mul_assoc Y, (d.cy R).eq, ← mul_assoc, d.yv R]
  noncomm_ring

theorem tm : (d.t R) ^ d.m = Z := by
  apply (diffReg R d.longY).right
  have e := ((d.tD R).pow_right d.m).eq
  rw [d.cm R] at e
  exact e.symm.trans (((Commute.one_right Z).sub_right (d.zyR R)).eq.symm)

theorem root_prod {a b : W} (ha : a ^ d.n = Y) (hb : b ^ d.n = Y)
    (ay : Commute a Y) (av : Commute a V) (bv : Commute b V) :
    geom a d.n * (1 - b) * (-V * (geom b d.n * (1 - a))) = d.σ R := by
  have ca := (gcom av d.n).mul_left ((Commute.one_left _).sub_left bv)
  have eb : (1 - b) * geom b d.n = 1 - Y := by rw [geom, mul_neg_geom_sum, hb]
  have ea : geom a d.n * (1 - a) = 1 - Y := by rw [geom, geom_sum_mul_neg, ha]
  have i : Commute (geom a d.n) (1 - Y) := (Commute.one_right _).sub_right (gcom ay _)
  have j : -V * (1 - Y) = 1 - V := by rw [neg_mul, mul_sub, mul_one, d.vy R]; abel
  rw [← mul_assoc, ca.neg_right.eq, mul_assoc (-V), mul_assoc (geom a d.n),
    ← mul_assoc (1 - b), eb, ← mul_assoc (geom a d.n), i.eq, mul_assoc (1 - Y), ea, ← mul_assoc, j]
  exact ((Commute.one_left (1 - Y)).sub_left
    ((Commute.one_right V).sub_right (d.yvR R).symm)).eq

theorem rm : d.ρ R * d.ρ' R = d.σ R :=
  d.root_prod R (d.an R) (d.bn R) (d.ayR R) (d.avR R) ((d.avR R).mul_left (d.zvR R))

theorem mr : d.ρ' R * d.ρ R = d.σ R := by
  have e := d.root_prod R (d.bn R) (d.an R) ((d.ayR R).mul_left (d.zyR R))
    ((d.avR R).mul_left (d.zvR R)) (d.avR R)
  have c := (gcom ((d.avR R).mul_left (d.zvR R)) d.n).mul_left
    ((Commute.one_left V).sub_left (d.avR R))
  rw [← mul_assoc, c.neg_right.eq] at e
  exact e

theorem expand : d.ρ R = 1 - Y + (geom A d.n * A) * (1 - Z) := by
  have q : geom A d.n * (1 - A) = 1 - Y := by rw [geom, geom_sum_mul_neg, d.an R]
  unfold ρ
  rw [← q]
  noncomm_ring

theorem expand' : d.ρ' R = 1 - V + (V * (geom (A * Z) d.n * A)) * (1 - Z) := by
  have q : geom (A * Z) d.n * (1 - A * Z) = 1 - Y := by rw [geom, geom_sum_mul_neg, d.bn R]
  have j : -V * (1 - Y) = 1 - V := by rw [neg_mul, mul_sub, mul_one, d.vy R]; abel
  unfold ρ'
  rw [← j, ← q]
  noncomm_ring

theorem kf : d.k R * d.f R = d.h R * d.ρ R := by
  have e : (1 - Y) * d.f R = d.h R * (1 - Y) :=
    (show SemiconjBy (1 - Y) 1 1 by simp [SemiconjBy]).sub_right (d.tD R)
  have u : geom C d.m * d.f R = 1 - Z := by rw [f, geom, geom_sum_mul_neg, d.cm R]
  rw [k, add_mul, e, mul_assoc _ (geom C d.m), u, d.expand R, mul_add (d.h R), mul_assoc]

theorem lh : d.l R * d.h R = d.f R * d.ρ' R := by
  have e : (1 - V) * d.h R = d.f R * (1 - V) := by
    unfold h t f
    rw [sub_neg_eq_add, sub_mul, one_mul, mul_add V, mul_one, ← mul_assoc V, d.vy R, one_mul,
        sub_mul, one_mul, mul_sub, mul_one, (d.cv R).eq]; abel
  have u : geom (d.t R) d.m * d.h R = 1 - Z := by rw [h, geom, geom_sum_mul_neg, d.tm R]
  rw [l, add_mul, e, mul_assoc _ (geom (d.t R) d.m), u, d.expand' R, mul_add (d.f R), mul_assoc]

theorem symm {x : W} (p : SemiconjBy x Y V) (q : SemiconjBy x V Y) :
    Commute (1 - x) (d.σ R) := by
  rw [d.σeq R]
  apply (Commute.one_left _).sub_left
  apply ((Commute.one_right _).add_right (Commute.one_right _)).sub_right
  exact (odd p q).symmPoly

theorem kl : d.k R * d.l R = d.σ R := by
  have e := (diffReg R d.longZ).right
  have u : d.h R * geom (d.t R) d.m = 1 - Z := by rw [h, geom, mul_neg_geom_sum, d.tm R]
  rw [← u] at e
  apply e.of_mul
  change d.k R * d.l R * d.h R = d.σ R * d.h R
  rw [mul_assoc, d.lh R, ← mul_assoc, d.kf R, mul_assoc, d.rm R,
    (show Commute (d.h R) (d.σ R) from d.symm R (d.ty R) (d.tv R)).eq]

theorem lk : d.l R * d.k R = d.σ R := by
  have e := (diffReg R d.longZ).right
  have u : d.f R * geom C d.m = 1 - Z := by rw [f, geom, mul_neg_geom_sum, d.cm R]
  rw [← u] at e
  apply e.of_mul
  change d.l R * d.k R * d.f R = d.σ R * d.f R
  rw [mul_assoc, d.kf R, ← mul_assoc, d.lh R, mul_assoc, d.mr R,
    (show Commute (d.f R) (d.σ R) from d.symm R (d.cy R) (d.cv R)).eq]

theorem split : Split Y V (d.k R) :=
  ((Split.one _ _).sub (even (.refl _) (d.yvR R))).add
    ((((Split.one _ _).sub (odd (d.ty R) (d.tv R))).mul
      (((even (d.ayR R) (d.avR R)).geom _).mul (even (d.ayR R) (d.avR R)))).mul
      ((odd (d.cy R) (d.cv R)).geom _))

end Coincide.Roots
end
