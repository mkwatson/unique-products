module

public import Order.Units.Isolation
public import Mathlib.Algebra.MonoidAlgebra.Lift

/-! Transport the orbit obstruction and use the integral polynomial. -/

@[expose] public section
noncomputable section

namespace Coincide.Roots
open Inversion MonoidAlgebra
variable (R : Type*) [Ring R] {G : Type*} [Group G] (d : Roots G)
local notation "ι" => of R G
local notation "Y" => ι d.y
local notation "V" => ι (d.y⁻¹)
local notation "C" => ι d.c
local notation "A" => MonoidAlgebra R G

theorem invComm {a : A} {g : G} (p : Commute a (ι g)) : Commute a (ι g⁻¹) := by
  apply (monoReg R g).right
  change a * ι g⁻¹ * ι g = ι g⁻¹ * a * ι g
  rw [mul_assoc, mul_assoc, p.eq, ← mul_assoc (ι g⁻¹), ← map_mul, inv_mul_cancel,
    map_one, one_mul, mul_one]

theorem separate {a e o b : A} {g : G} (hg : InfinitePowers g)
    (ha : Commute a (ι g)) (hb : Commute b (ι g))
    (he : Commute e (ι g)) (ho : SemiconjBy o (ι g) (ι g⁻¹))
    (h : a * (e + o) = (e + o) * b) : a * e = e * b ∧ a * o = o * b := by
  have hav : SemiconjBy a (ι g⁻¹) (ι g⁻¹) := invComm R ha
  rw [mul_add, add_mul] at h
  have eq : a * e - e * b = o * b - a * o := by
    rw [sub_eq_sub_iff_add_eq_add]; exact h.trans (add_comm _ _)
  have q := split_unique (gapReg R hg) ((ha.mul_left he).sub_left (he.mul_left hb))
    ((ho.mul_left hb).sub_left (hav.mul_left ho)) eq
  rw [q, eq_comm, sub_eq_zero] at eq
  exact ⟨sub_eq_zero.mp q, eq.symm⟩

theorem pos_power {a : A} (s : Split Y V a) (h : ¬Commute a Y)
    {n : ℕ} (hn : 0 < n) : ¬Commute a (ι (d.y ^ n)) := by
  rintro q
  obtain ⟨e, o, rfl, ey, _, oy, _⟩ := s
  rw [map_pow] at q
  have t : Commute o (Y ^ n) := by
    simpa only [add_sub_cancel_left] using q.sub_left (ey.pow_right n)
  have r := gapReg R (d.longY.pow hn)
  rw [← inv_pow, map_pow, map_pow] at r
  have z := split_unique r t (oy.pow_right n) rfl
  rw [z, add_zero] at h
  exact h ey

theorem neg_power {a : A} (s : Split Y V a) (h : ¬SemiconjBy a Y V)
    {n : ℕ} (hn : 0 < n) : ¬SemiconjBy a (ι (d.y ^ n)) (ι (d.y ^ n)⁻¹) := by
  rintro q
  obtain ⟨e, o, rfl, ey, _, oy, _⟩ := s
  rw [← inv_pow, map_pow, map_pow] at q
  have t : SemiconjBy e (Y ^ n) (V ^ n) := by
    simpa only [add_sub_cancel_right] using q.sub_left (oy.pow_right n)
  have r := gapReg R (d.longY.pow hn)
  rw [← inv_pow, map_pow, map_pow] at r
  have z := split_unique r (ey.pow_right n) t rfl
  rw [z, zero_add] at h
  exact h oy

def theta : A := Y + V
def rad : A := d.theta R + (1 + 1)
def S : A := d.theta R ^ 2 + d.theta R - (1 + 1 + 1)
def N : A := d.S R ^ 2 - d.σ R ^ 2 * d.rad R
def H : A := (1 + V ^ 9) * (Y - 1) * Y ^ 4

theorem rad_reg : IsRightRegular (d.σ R * d.rad R) := by
  have q : d.σ R * d.rad R = -((Y - V) * (Y - V)) := by
    rw [d.σeq R, rad, theta]
    noncomm_ring [d.yv R, d.vy R]
  rw [q]
  intro a b h
  exact ((gapReg R d.longY).right.mul (gapReg R d.longY).right) (by
    simpa only [mul_neg, neg_inj] using h)

theorem th_comm {a : A} (s : Split Y V a) : Commute a (d.theta R) := s.symmPoly

theorem rad_comm {a : A} (s : Split Y V a) : Commute a (d.rad R) :=
  (d.th_comm R s).add_right ((Commute.one_right a).add_right (Commute.one_right a))

theorem s_comm {a : A} (s : Split Y V a) : Commute a (d.S R) :=
  (((d.th_comm R s).pow_right 2).add_right (d.th_comm R s)).sub_right
    (((Commute.one_right a).add_right (Commute.one_right a)).add_right (Commute.one_right a))

theorem n_comm {a : A} (s : Split Y V a) : Commute a (d.N R) :=
  ((d.s_comm R s).pow_right 2).sub_right
    (((d.sigma_comm R s).pow_right 2).mul_right (d.rad_comm R s))

theorem hs : Split Y V (d.H R) := by
  have y := even (Commute.refl Y) (d.yvR R)
  have v := even (d.yvR R).symm (Commute.refl V)
  exact (((Split.one _ _).add (v.pow _)).mul (y.sub (Split.one _ _))).mul (y.pow _)

theorem n_expand : d.N R = 1 + (Y + V) + (Y ^ 2 + V ^ 2) + (Y ^ 3 + V ^ 3) + (Y ^ 4 + V ^ 4) := by
  have yv' (a : A) : Y * (V * a) = a := by rw [← mul_assoc, d.yv R, one_mul]
  have vy' (a : A) : V * (Y * a) = a := by rw [← mul_assoc, d.vy R, one_mul]
  unfold N S rad
  rw [d.σeq R, theta]
  noncomm_ring [d.yv R, d.vy R, yv', vy']

theorem integral_poly : d.H R * d.N R = ι (d.y ^ 9) - ι (d.y ^ 9)⁻¹ := by
  have yv' (a : A) : Y * (V * a) = a := by rw [← mul_assoc, d.yv R, one_mul]
  have q : (Y - 1) * (Y ^ 4 * d.N R) = Y ^ 9 - 1 := by
    rw [d.n_expand R]
    noncomm_ring [d.yv R, yv']
  have s : V ^ 9 * Y ^ 9 = 1 := by rw [← (d.yvR R).symm.mul_pow, d.vy R, one_pow]
  unfold H
  rw [mul_assoc, mul_assoc, q, ← inv_pow, map_pow, map_pow, add_mul, one_mul, mul_sub, s, mul_one]
  abel

theorem sy : Commute (d.σ R) Y := (d.sigma_comm R (even (.refl _) (d.yvR R))).symm

theorem lsplit : Split Y V (d.l R) :=
  let a := even (d.ayR R) (d.avR R)
  let z := even (d.zyR R) (d.zvR R)
  let v := even (d.yvR R).symm (Commute.refl V)
  ((Split.one _ _).sub v).add
    ((((Split.one _ _).sub (odd (d.cy R) (d.cv R))).mul
      (v.mul (((a.mul z).geom _).mul a))).mul ((odd (d.ty R) (d.tv R)).geom _))

variable {d} (u : Orbit d)
local notation "W" => ι u.w

theorem Orbit.py : Commute (u.P R) Y := by
  have p := (d.ayR R).mul_left (d.zyR R)
  have q : Commute (d.ρ' R) Y := (d.yvR R).symm.neg_left.mul_left
    ((gcom p _).mul_left ((Commute.one_left _).sub_left (d.ayR R)))
  exact ((d.ry R).mul_left (u.wy.map ι)).mul_left q

def Orbit.L : A := d.k R * W * d.l R

theorem Orbit.transport : u.L R * d.h R = d.h R * u.P R := by
  have wf : Commute W (d.f R) := (Commute.one_right W).sub_right (u.wc.map ι)
  unfold L P
  rw [mul_assoc _ (d.l R), d.lh R, mul_assoc, ← mul_assoc W, wf.eq,
    ← mul_assoc (d.k R), ← mul_assoc (d.k R), d.kf R]
  simp only [mul_assoc]

theorem Orbit.ly [Nontrivial R] : ¬Commute (u.L R) Y := by
  intro hy
  have sc : SemiconjBy (Y * C) Y V :=
    (show SemiconjBy Y V V from d.yvR R).mul_left (d.cy R)
  have ht : u.L R * (1 + Y * C) = (1 + Y * C) * u.P R := by
    simpa only [h, t, sub_neg_eq_add] using u.transport R
  obtain ⟨e, o⟩ := separate R d.longY hy (u.py R) (Commute.one_left _) sc ht
  rw [mul_one, one_mul] at e
  rw [e] at o
  have pc : Commute (u.P R) C :=
    (commute_cancel_left (monoReg R d.y).left (u.py R).symm
      (show Commute (Y * C) (u.P R) from o.symm)).symm
  exact u.obstruction R (by rw [← d.cm R]; exact pc.pow_right _)

end Coincide.Roots
end
