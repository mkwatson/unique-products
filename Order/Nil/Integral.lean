module

public import Order.Nil.Orbit
public import Mathlib.Algebra.MonoidAlgebra.Lift

/-! The Bartholdi and Mikhailov polynomial with a varying middle factor. -/

@[expose] public section
noncomputable section

namespace Nil.Glide
open Inversion MonoidAlgebra
variable (R : Type*) [Ring R] {G : Type*} [Group G] (d : Glide G)
local notation "ι" => of R G
local notation "Y" => ι (d.y ^ d.p)
local notation "V" => ι (d.y ^ d.p)⁻¹
local notation "A" => MonoidAlgebra R G

theorem ti : Y * V = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
theorem it : V * Y = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
theorem tiC : Commute Y V := ((Commute.refl (d.y ^ d.p)).inv_right).map _
theorem Ncomm {a : A} (s : Split Y V a) : Commute a (d.N R) :=
  s.symmPoly.sub_right ((Commute.one_right _).add_right (.one_right _))

theorem invComm {a : A} {g : G} (p : Commute a (ι g)) : Commute a (ι g⁻¹) := by
  apply (monoReg R g).right
  change a * ι g⁻¹ * ι g = ι g⁻¹ * a * ι g
  rw [mul_assoc, mul_assoc, p.eq, ← mul_assoc (ι g⁻¹), ← map_mul, inv_mul_cancel,
    map_one, one_mul, mul_one]

theorem pos_power {a : A} (s : Split Y V a) (h : ¬ Commute a Y)
    {n : ℕ} (hn : 0 < n) : ¬ Commute a (ι ((d.y ^ d.p) ^ n)) := by
  rintro q
  obtain ⟨e, o, rfl, ey, _, oy, _⟩ := s
  rw [map_pow] at q
  have t : Commute o (Y ^ n) := by
    simpa only [add_sub_cancel_left] using q.sub_left (ey.pow_right n)
  have r := gapReg R (d.longT.pow hn)
  rw [← inv_pow (d.y ^ d.p), map_pow ι (d.y ^ d.p), map_pow ι (d.y ^ d.p)⁻¹] at r
  have z := split_unique r t (oy.pow_right n) rfl
  rw [z, add_zero] at h
  exact h ey

theorem neg_power {a : A} (s : Split Y V a) (h : ¬ SemiconjBy a Y V)
    {n : ℕ} (hn : 0 < n) : ¬ SemiconjBy a (ι ((d.y ^ d.p) ^ n)) (ι ((d.y ^ d.p) ^ n)⁻¹) := by
  rintro q
  obtain ⟨e, o, rfl, ey, _, oy, _⟩ := s
  rw [← inv_pow (d.y ^ d.p), map_pow ι (d.y ^ d.p), map_pow ι (d.y ^ d.p)⁻¹] at q
  have t : SemiconjBy e (Y ^ n) (V ^ n) := by
    simpa only [add_sub_cancel_right] using q.sub_left (oy.pow_right n)
  have r := gapReg R (d.longT.pow hn)
  rw [← inv_pow (d.y ^ d.p), map_pow ι (d.y ^ d.p), map_pow ι (d.y ^ d.p)⁻¹] at r
  have z := split_unique r (ey.pow_right n) t rfl
  rw [z, zero_add] at h
  exact h oy

def theta : A := Y + V
def rad : A := d.theta R + (1 + 1)
def S : A := d.theta R ^ 2 + d.theta R - (1 + 1 + 1)
def Poly : A := d.S R ^ 2 - d.N R ^ 2 * d.rad R
def H : A := (1 + V ^ 9) * (Y - 1) * Y ^ 4

theorem th_comm {a : A} (s : Split Y V a) : Commute a (d.theta R) := s.symmPoly

theorem rad_comm {a : A} (s : Split Y V a) : Commute a (d.rad R) :=
  (d.th_comm R s).add_right ((Commute.one_right a).add_right (Commute.one_right a))

theorem s_comm {a : A} (s : Split Y V a) : Commute a (d.S R) :=
  (((d.th_comm R s).pow_right 2).add_right (d.th_comm R s)).sub_right
    (((Commute.one_right a).add_right (Commute.one_right a)).add_right (Commute.one_right a))

theorem n_comm {a : A} (s : Split Y V a) : Commute a (d.Poly R) :=
  ((d.s_comm R s).pow_right 2).sub_right
    (((d.Ncomm R s).pow_right 2).mul_right (d.rad_comm R s))

theorem hs : Split Y V (d.H R) := by
  have y := even (Commute.refl Y) (d.tiC R)
  have v := even (d.tiC R).symm (Commute.refl V)
  exact (((Split.one _ _).add (v.pow _)).mul (y.sub (Split.one _ _))).mul (y.pow _)

theorem n_expand :
    d.Poly R = 1 + (Y + V) + (Y ^ 2 + V ^ 2) + (Y ^ 3 + V ^ 3) + (Y ^ 4 + V ^ 4) := by
  have yv' (a : A) : Y * (V * a) = a := by rw [← mul_assoc, d.ti R, one_mul]
  have vy' (a : A) : V * (Y * a) = a := by rw [← mul_assoc, d.it R, one_mul]
  unfold Poly S rad
  rw [N, theta]
  noncomm_ring [d.ti R, d.it R, yv', vy']

theorem integral_poly : d.H R * d.Poly R = ι ((d.y ^ d.p) ^ 9) - ι ((d.y ^ d.p) ^ 9)⁻¹ := by
  have yv' (a : A) : Y * (V * a) = a := by rw [← mul_assoc, d.ti R, one_mul]
  have q : (Y - 1) * (Y ^ 4 * d.Poly R) = Y ^ 9 - 1 := by
    rw [d.n_expand R]
    noncomm_ring [d.ti R, yv']
  have s : V ^ 9 * Y ^ 9 = 1 := by rw [← (d.tiC R).symm.mul_pow, d.it R, one_pow]
  unfold H
  rw [mul_assoc, mul_assoc, q, ← inv_pow (d.y ^ d.p), map_pow ι (d.y ^ d.p),
    map_pow ι (d.y ^ d.p)⁻¹, add_mul, one_mul, mul_sub, s, mul_one]
  abel

def Q (a : A) : A := d.k R * a * d.l R
def X (a : A) : A := d.S R + d.Q R a
def X' (a : A) : A := d.S R - d.Q R a

theorem q_split {a : A} (ha : Split Y V a) : Split Y V (d.Q R a) :=
  ((d.ks R).mul ha).mul (d.ls R)

theorem q_mul {a b : A} (hb : Split Y V b) :
    d.Q R a * d.Q R b = d.k R * (a * b) * d.l R * d.N R := by
  unfold Q
  rw [← mul_assoc, ← mul_assoc, mul_assoc _ (d.l R), d.lk R,
    ← mul_assoc _ a b, mul_assoc _ (d.l R) (d.N R), (d.Ncomm R (d.ls R)).eq]
  have sb : Commute b (d.N R) := by
    exact d.Ncomm R hb
  rw [mul_assoc _ b (d.N R * d.l R), ← mul_assoc b, sb.eq]
  simp only [mul_assoc]

theorem sy : Commute (d.N R) Y :=
  (d.Ncomm R (even (.refl _) (d.tiC R))).symm

theorem q_sq {a : A} (s : Split Y V a) (p : a * a = d.rad R) :
    d.Q R a * d.Q R a = d.N R ^ 2 * d.rad R := by
  rw [d.q_mul R s, p, (d.rad_comm R (d.ks R)).eq, mul_assoc (d.rad R) (d.k R), d.kl R]
  have c := d.rad_comm R (even (d.sy R) (invComm R (d.sy R)))
  rw [mul_assoc, ← pow_two, (c.pow_left 2).eq]

theorem product {a : A} (s : Split Y V a) (p : a * a = d.rad R) :
    d.X R a * d.X' R a = d.Poly R ∧ d.X' R a * d.X R a = d.Poly R := by
  have q := d.q_sq R s p
  have c := (d.s_comm R (d.q_split R s)).eq
  unfold X X' Poly
  constructor
  · rw [add_mul, mul_sub, mul_sub, c, q, pow_two (d.S R)]; abel
  · rw [sub_mul, mul_add, mul_add, c, q, pow_two (d.S R)]; abel

def aug : A →+* R :=
  liftNCRingHom (.id R) (1 : G →* R) (fun x _ => Commute.one_right x)

theorem aug_mono (g : G) : aug R (ι g) = 1 := by
  rw [aug, of_apply, liftNCRingHom_single]; simp

theorem aug_S (two : (1 : R) + 1 = 0) : aug R (d.S R) = 1 := by
  simp only [S, theta, map_pow, map_add, map_sub, map_one, aug_mono, one_pow, two, zero_add,
    zero_pow (by decide : (2 : ℕ) ≠ 0), zero_sub]
  exact neg_eq_of_add_eq_zero_left two

theorem two_of_S (e : d.S R + d.S R = 0) : (1 : R) + 1 = 0 := by
  classical
  have sq : d.S R * Y ^ 2 = Y ^ 4 + Y ^ 3 - Y ^ 2 + Y + 1 := by
    have vy' (a : A) : V * (Y * a) = a := by rw [← mul_assoc, d.it R, one_mul]
    unfold S theta
    noncomm_ring [vy', d.it R]
  have q := congrArg (fun a : A => (a * Y ^ 2).coeff 1) e
  have pc (n : ℕ) (hn : n ≠ 0) : (Y ^ n).coeff 1 = 0 := by
    have ne : (d.y ^ d.p) ^ n ≠ 1 := fun p =>
      hn (d.longT (show (d.y ^ d.p) ^ n = (d.y ^ d.p) ^ 0 by rw [p, pow_zero]))
    rw [← map_pow, of_apply, coeff_single, Finsupp.single_eq_of_ne ne.symm]
  have yc : (Y).coeff 1 = 0 := by simpa only [pow_one] using pc 1 (by decide)
  simpa only [add_mul, sq, zero_mul, coeff_add, coeff_sub, coeff_zero, Finsupp.add_apply,
    Finsupp.sub_apply, pc 4 (by decide), pc 3 (by decide), pc 2 (by decide), yc,
    one_def, coeff_single, Finsupp.single_eq_same, Finsupp.zero_apply, sub_zero, zero_add] using q

theorem evenS : Commute (d.S R) Y := (d.s_comm R (even (.refl _) (d.tiC R))).symm

/-- In characteristic two the even part has augmentation one. In all other
characteristics the scalar part of the polynomial rules out odd X. -/
theorem x_neg [Nontrivial R] {a : A} (s : Split Y V a) (p2 : a * a = d.rad R) :
    ¬ SemiconjBy (d.X R a) Y V := by
  intro h
  have two : (1 : R) + 1 = 0 := by
    obtain ⟨xy, yx⟩ := d.product R s p2
    have q := (gapReg R (d.longT.pow (show 0 < 9 by decide))).left
    rw [← d.integral_poly R, ← yx] at q
    have reg : IsLeftRegular (d.X R a) := q.of_mul.of_mul
    have j : SemiconjBy (d.X' R a) V Y := by
      apply reg
      dsimp only
      rw [← mul_assoc, ← mul_assoc, h.eq, mul_assoc V, xy,
        (d.n_comm R (even (d.tiC R).symm (.refl _))).eq]
    have i : SemiconjBy (d.X R a) V Y := by
      apply (monoReg R (d.y ^ d.p)).right
      dsimp only
      rw [mul_assoc, d.it R, mul_one, mul_assoc, h.eq, ← mul_assoc, d.ti R, one_mul]
    have s2 := i.add_left j
    rw [show d.X R a + d.X' R a = d.S R + d.S R by unfold X X'; abel] at s2
    have sv := invComm R (d.evenS R)
    have z : (Y - V) * (d.S R + d.S R) = 0 := by
      rw [sub_mul, ← s2.eq, (sv.add_left sv).eq, sub_self]
    exact d.two_of_S R ((gapReg R d.longT).left.mul_left_eq_zero_iff.mp z)

  obtain ⟨e, o, _, oi⟩ := d.parity R
  obtain ⟨u, w, fac, eu, _, ow, _⟩ := s.mul (d.ls R)
  let E := d.S R + d.evenPart R * u + d.oddPart R * w
  let O := d.evenPart R * w + d.oddPart R * u
  have dec : d.X R a = E + O := by
    unfold X Q E O
    rw [mul_assoc, d.parts R, fac]
    noncomm_ring
  have ep : Commute E Y := ((d.evenS R).add_left (e.mul_left eu)).add_left (oi.mul_left ow)
  have op : SemiconjBy O Y V :=
    ((show SemiconjBy _ V V from (d.parity R).2.2.1).mul_left ow).add_left (o.mul_left eu)
  rw [dec] at h
  have t : SemiconjBy E Y V := by simpa only [add_sub_cancel_right] using h.sub_left op
  have q := split_unique (gapReg R d.longT) ep t rfl
  have ae : aug R E = 1 := by
    unfold E evenPart oddPart
    simp only [map_add, map_sub, map_one, map_mul, d.aug_S R two, aug_mono, one_mul,
      sub_self, zero_add, zero_mul, add_zero]
  rw [q, map_zero] at ae
  exact zero_ne_one ae

theorem beta_sq : d.beta R * d.beta R = d.rad R := by
  unfold beta rad theta
  have h := (Commute.one_right _).add_right (d.bI R)
  rw [mul_assoc, ← mul_assoc _ (1 + V), h.eq, mul_assoc _ _ (ι d.b * _), d.dd R]
  noncomm_ring [d.it R]

theorem middle {v : G} (m : d.Direction v) (n : ℕ) :
    Split Y V (ι (v ^ n) * d.beta R) ∧
    (ι (v ^ n) * d.beta R) * (ι (v ^ n) * d.beta R) = d.rad R := by
  have c := ((m.cy.pow_left n).pow_right d.p)
  have a := c.map ι
  have b := c.inv_right.map ι
  have vi : Commute (d.beta R) V :=
    ((Commute.one_left _).add_left (.refl _)).mul_left (d.bI R)
  have q : ι (v ^ n) * d.beta R * ι (v ^ n) = d.beta R := by
    have f := (m.flip.pow_right n).map ι
    rw [map_mul ι d.b (d.c * d.c), inv_pow] at f
    unfold beta
    rw [← mul_assoc, ((Commute.one_right _).add_right b).eq, mul_assoc, mul_assoc,
      f.eq, ← mul_assoc _ (ι (v ^ n)⁻¹), ← map_mul, mul_inv_cancel, map_one, one_mul]
  exact ⟨(even a b).mul (even (d.betaT R) vi), by rw [← mul_assoc, q, d.beta_sq R]⟩

theorem integral [Nontrivial R] {v : G} (m : d.Direction v) :
    TraceUnit R ((d.y ^ d.p) ^ 9) := by
  obtain ⟨n, h⟩ := d.moving R m
  let a := ι (v ^ n) * d.beta R
  obtain ⟨s, p⟩ := d.middle R m n
  obtain ⟨xy, yx⟩ := d.product R s p
  have pos : ¬ Commute (d.X R a) Y := by
    intro q
    apply h
    simpa only [X, Q, a, add_sub_cancel_left] using q.sub_left (d.evenS R)
  have xs : Split Y V (d.X R a) :=
    (even (d.evenS R) (invComm R (d.evenS R))).add (d.q_split R s)
  have t := xs.scale 9
  rw [← map_pow, ← map_pow, inv_pow] at t
  have hn := d.integral_poly R
  have nh := (d.n_comm R (d.hs R)).eq.symm.trans hn
  have nine : 0 < 9 := by decide
  exact conjugate (d.longT.pow nine) xy yx hn nh t
    (d.pos_power R xs pos nine) (d.neg_power R xs (d.x_neg R s p) nine)


end Nil.Glide
end
