module

public import Order.Units.Transport
public import Mathlib.Algebra.MonoidAlgebra.Lift

/-! The two middle factors and the construction of the trace unit. -/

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

def Q (a : A) : A := d.k R * a * d.l R
def X (a : A) : A := d.S R + d.Q R a
def X' (a : A) : A := d.S R - d.Q R a

theorem q_split {a : A} (ha : Split Y V a) : Split Y V (d.Q R a) :=
  ((d.split R).mul ha).mul (d.lsplit R)

theorem q_mul {a b : A} (hb : Split Y V b) :
    d.Q R a * d.Q R b = d.k R * (a * b) * d.l R * d.σ R := by
  unfold Q
  rw [← mul_assoc, ← mul_assoc, mul_assoc _ (d.l R), d.lk R,
    ← mul_assoc _ a b, mul_assoc _ (d.l R) (d.σ R), (d.sigma_comm R (d.lsplit R)).eq]
  have sb : Commute b (d.σ R) := by
    exact d.sigma_comm R hb
  rw [mul_assoc _ b (d.σ R * d.l R), ← mul_assoc b, sb.eq]
  simp only [mul_assoc]

theorem q_sq {a : A} (s : Split Y V a) (p : a * a = d.rad R) :
    d.Q R a * d.Q R a = d.σ R ^ 2 * d.rad R := by
  rw [d.q_mul R s, p, (d.rad_comm R (d.split R)).eq, mul_assoc (d.rad R) (d.k R), d.kl R]
  have c := d.rad_comm R (even (d.sy R) (invComm R (d.sy R)))
  rw [mul_assoc, ← pow_two, (c.pow_left 2).eq]

theorem product {a : A} (s : Split Y V a) (p : a * a = d.rad R) :
    d.X R a * d.X' R a = d.N R ∧ d.X' R a * d.X R a = d.N R := by
  have q := d.q_sq R s p
  have c := (d.s_comm R (d.q_split R s)).eq
  unfold X X' N
  constructor
  · rw [add_mul, mul_sub, mul_sub, c, q, pow_two (d.S R)]; abel
  · rw [sub_mul, mul_add, mul_add, c, q, pow_two (d.S R)]; abel

def aug : A →+* R :=
  liftNCRingHom (.id R) (1 : G →* R) (fun x _ => Commute.one_right x)

theorem aug_mono (g : G) : aug R (ι g) = 1 := by
  rw [aug, of_apply, liftNCRingHom_single]; simp

theorem aug_l : aug R (d.l R) = 0 := by
  simp only [l, f, map_add, map_sub, map_mul, map_one, aug_mono, sub_self, zero_mul, add_zero]

theorem aug_S (two : (1 : R) + 1 = 0) : aug R (d.S R) = 1 := by
  simp only [S, theta, map_pow, map_add, map_sub, map_one, aug_mono, two, zero_add,
    zero_pow (by decide : (2 : ℕ) ≠ 0), zero_sub]
  exact neg_eq_of_add_eq_zero_left two

theorem two_of_S (e : d.S R + d.S R = 0) : (1 : R) + 1 = 0 := by
  classical
  have sq : d.S R * Y ^ 2 = Y ^ 4 + Y ^ 3 - Y ^ 2 + Y + 1 := by
    have vy' (a : A) : V * (Y * a) = a := by rw [← mul_assoc, d.vy R, one_mul]
    unfold S theta
    noncomm_ring [vy', d.vy R]
  have q := congrArg (fun a : A => (a * Y ^ 2).coeff 1) e
  have pc (n : ℕ) (hn : n ≠ 0) : (Y ^ n).coeff 1 = 0 := by
    have ne : d.y ^ n ≠ 1 := fun p => hn (d.longY (show d.y ^ n = d.y ^ 0 by rw [p, pow_zero]))
    rw [← map_pow, of_apply, coeff_single, Finsupp.single_eq_of_ne ne.symm]
  have yc : (Y).coeff 1 = 0 := by simpa only [pow_one] using pc 1 (by decide)
  simpa only [add_mul, sq, zero_mul, coeff_add, coeff_sub, coeff_zero, Finsupp.add_apply,
    Finsupp.sub_apply, pc 4 (by decide), pc 3 (by decide), pc 2 (by decide), yc,
    one_def, coeff_single, Finsupp.single_eq_same, Finsupp.zero_apply, sub_zero, zero_add] using q

theorem evenS : Commute (d.S R) Y := (d.s_comm R (even (.refl _) (d.yvR R))).symm

/-- In characteristic two the even part has augmentation one. In all other
characteristics the scalar part of the polynomial rules out odd X. -/
theorem x_neg [Nontrivial R] {a : A} (s : Split Y V a) (p2 : a * a = d.rad R) :
    ¬SemiconjBy (d.X R a) Y V := by
  intro h
  have two : (1 : R) + 1 = 0 := by
    obtain ⟨xy, yx⟩ := d.product R s p2
    have q := (gapReg R (d.longY.pow (show 0 < 9 by decide))).left
    rw [← d.integral_poly R, ← yx] at q
    have reg : IsLeftRegular (d.X R a) := q.of_mul.of_mul
    have j : SemiconjBy (d.X' R a) V Y := by
      apply reg
      dsimp only
      rw [← mul_assoc, ← mul_assoc, h.eq, mul_assoc V, xy,
        (d.n_comm R (even (d.yvR R).symm (.refl _))).eq]
    have i : SemiconjBy (d.X R a) V Y := by
      apply (monoReg R d.y).right
      dsimp only
      rw [mul_assoc, d.vy R, mul_one, mul_assoc, h.eq, ← mul_assoc, d.yv R, one_mul]
    have s2 := i.add_left j
    rw [show d.X R a + d.X' R a = d.S R + d.S R by unfold X X'; abel] at s2
    have sv := invComm R (d.evenS R)
    have z : (Y - V) * (d.S R + d.S R) = 0 := by
      rw [sub_mul, ← s2.eq, (sv.add_left sv).eq, sub_self]
    exact d.two_of_S R ((gapReg R d.longY).left.mul_left_eq_zero_iff.mp z)
  let r := a * d.l R
  let p := (geom (ι d.a) d.n * ι d.a) * geom C d.m * r
  have sr : Split Y V r := s.mul (d.lsplit R)
  have sp : Split Y V p :=
    ((((even (d.ayR R) (d.avR R)).geom _).mul (even (d.ayR R) (d.avR R))).mul
      ((odd (d.cy R) (d.cv R)).geom _)).mul sr
  have ap : aug R p = 0 := by
    unfold p r
    rw [map_mul, map_mul (aug R) a, d.aug_l R, mul_zero, mul_zero]
  have eq : d.X R a = d.S R + (1 - Y) * r + (1 + Y * C) * p := by
    unfold X Q k Coincide.Roots.h t p r
    rw [sub_neg_eq_add]
    simp only [add_mul, mul_assoc, add_assoc]
  obtain ⟨u, v, er, eu, _, ov, _⟩ := sr
  obtain ⟨w, x, ep, ew, _, ox, ox'⟩ := sp
  let E := d.S R + (1 - Y) * u + w + Y * C * x
  let O := (1 - Y) * v + x + Y * C * w
  have dec : d.X R a = E + O := by
    unfold E O
    rw [eq, er, ep]; noncomm_ring
  have m : Commute (1 - Y) Y := (Commute.one_left Y).sub_left (.refl _)
  have n : Commute (1 - Y) V := (Commute.one_left V).sub_left (d.yvR R)
  have yc' : SemiconjBy (Y * C) V Y :=
    (show SemiconjBy Y Y Y from Commute.refl _).mul_left (d.cv R)
  have yc'' : SemiconjBy (Y * C) Y V :=
    (show SemiconjBy Y V V from d.yvR R).mul_left (d.cy R)
  have ce : Commute E Y :=
    (((d.evenS R).add_left (m.mul_left eu)).add_left ew).add_left (yc'.mul_left ox)
  have co : SemiconjBy O Y V :=
    (((show SemiconjBy (1 - Y) V V from n).mul_left ov).add_left ox).add_left (yc''.mul_left ew)
  rw [dec] at h
  have t : SemiconjBy E Y V := by simpa only [add_sub_cancel_right] using h.sub_left co
  have q := split_unique (gapReg R d.longY) ce t rfl
  have ae : aug R E = 1 := by
    unfold E
    simp only [map_add, map_mul, map_sub, map_one, d.aug_S R two, aug_mono, sub_self, zero_mul,
      one_mul, add_zero, add_assoc, ← map_add (aug R) w, ← ep, ap]
  rw [q, map_zero] at ae
  exact zero_ne_one ae

variable {d} (u : Orbit d)
local notation "W" => ι u.w
local notation "B" => ι u.b

theorem Orbit.byC : Commute B Y := by
  rw [← u.sq, map_mul]
  exact (Commute.refl B).mul_right (.refl _)
theorem Orbit.bvC : Commute B V := invComm R (u.byC R)
theorem Orbit.bb : B * B = Y := by rw [← map_mul, u.sq]
theorem Orbit.wbw : W * B * W = B := by rw [← map_mul, ← map_mul, u.turn]

def Orbit.beta : A := (1 + V) * B
theorem Orbit.beta_split : Split Y V (u.beta R) :=
  ((Split.one _ _).add (even (d.yvR R).symm (.refl _))).mul (even (u.byC R) (u.bvC R))

theorem Orbit.beta_sq : u.beta R * u.beta R = d.rad R := by
  have a := (Commute.one_right B).add_right (u.bvC R)
  unfold beta rad theta
  rw [mul_assoc, ← mul_assoc B, a.eq, mul_assoc _ B B, u.bb R,
    add_mul 1 V Y, one_mul, d.vy R, add_mul, one_mul, mul_add, d.vy R, mul_one]
  abel

theorem Orbit.wbeta_sq : W * u.beta R * (W * u.beta R) = d.rad R := by
  have a : Commute W (1 + V) := (Commute.one_right W).add_right (u.wy.inv_right.map ι)
  have q : W * u.beta R * W = u.beta R := by
    unfold beta
    rw [← mul_assoc, a.eq, mul_assoc, mul_assoc (1 + V), ← mul_assoc W, u.wbw R]
  rw [← mul_assoc, q, u.beta_sq R]

/-- If both choices commuted with y, their product would force k w l to do so. -/
theorem Orbit.choice [Nontrivial R] : ∃ a : A, (a = u.beta R ∨ a = W * u.beta R) ∧
    Split Y V a ∧ a * a = d.rad R ∧ ¬Commute (d.Q R a) Y := by
  have bs := u.beta_split R
  have zs := (even (u.wy.map ι) (u.wy.inv_right.map ι)).mul bs
  by_cases h : Commute (d.Q R (u.beta R)) Y
  · refine ⟨_, .inr rfl, zs, u.wbeta_sq R, ?_⟩
    intro h'
    apply u.ly R
    have t : Commute (d.σ R * d.rad R) Y :=
      (d.sy R).mul_left (d.rad_comm R (even (.refl _) (d.yvR R))).symm
    apply commute_cancel (d.rad_reg R) t
    have w := h'.mul_left h
    have c := d.rad_comm R (even (d.sy R) (invComm R (d.sy R)))
    rw [d.q_mul R bs, mul_assoc W, u.beta_sq R, ← mul_assoc,
      mul_assoc _ (d.rad R) (d.l R), ← (d.rad_comm R (d.lsplit R)).eq,
      ← mul_assoc _ (d.l R), mul_assoc _ (d.rad R) (d.σ R), ← c.eq] at w
    exact w
  · exact ⟨_, .inl rfl, bs, u.beta_sq R, h⟩

theorem Orbit.integral (u : Orbit d) [Nontrivial R] : TraceUnit R (d.y ^ 9) := by
  obtain ⟨a, _, s, p, h⟩ := u.choice R
  obtain ⟨xy, yx⟩ := d.product R s p
  have pos : ¬Commute (d.X R a) Y := by
    intro q
    apply h
    simpa only [X, add_sub_cancel_left] using q.sub_left (d.evenS R)
  have xs : Split Y V (d.X R a) :=
    (even (d.evenS R) (invComm R (d.evenS R))).add (d.q_split R s)
  have t := xs.scale 9
  rw [← map_pow, ← map_pow, inv_pow] at t
  have hn := d.integral_poly R
  have nh := (d.n_comm R (d.hs R)).eq.symm.trans hn
  have nine : 0 < 9 := by decide
  exact conjugate (d.longY.pow nine) xy yx hn nh t
    (d.pos_power R xs pos nine) (d.neg_power R xs (d.x_neg R s p) nine)

end Coincide.Roots
end
