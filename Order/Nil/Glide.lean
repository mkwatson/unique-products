module

public import Order.Units.Twist
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Tactic.Group

@[expose] public section
/- The two squares need only be powers of the same element. -/

namespace Nil
open MonoidAlgebra Inversion
noncomputable section
variable {G : Type*} [Group G]
structure Glide (G : Type*) [Group G] where
  b : G
  c : G
  y : G
  p : ℕ
  pos : 0 < p
  sq : b * b = y
  flip : c * y = y⁻¹ * c
  second : b * (c * c) * (b * (c * c)) = y ^ p
  longY : InfinitePowers y
  longZ : InfinitePowers (c * c)

namespace Glide
variable (R : Type*) [Ring R] (d : Glide G)
local notation "A" => MonoidAlgebra R G
local notation "ι" => of R G
local notation "B" => ι d.b
local notation "C" => ι d.c
local notation "Y" => ι d.y
local notation "V" => ι d.y⁻¹
local notation "Z" => ι (d.c * d.c)
local notation "W" => ι (d.c * d.c)⁻¹
local notation "T" => ι (d.y ^ d.p)
local notation "I" => ι (d.y ^ d.p)⁻¹

theorem yc : SemiconjBy C Y V := (show SemiconjBy d.c d.y d.y⁻¹ from d.flip).map _
theorem vc : SemiconjBy C V Y := by
  have q := (show SemiconjBy d.c d.y d.y⁻¹ from d.flip).inv_right
  rw [inv_inv] at q
  exact q.map _
theorem byG : Commute d.b d.y := by
  rw [← d.sq]; exact (Commute.refl _).mul_right (Commute.refl _)
theorem byC : Commute B Y := d.byG.map _
theorem bvC : Commute B V := d.byG.inv_right.map _
theorem yvC : Commute Y V := ((Commute.refl _).inv_right).map _
theorem bb : B * B = Y := by rw [← map_mul, d.sq]
theorem cc : C * C = Z := by rw [← map_mul]
theorem dd : B * Z * (B * Z) = T := by rw [← map_mul, ← map_mul, d.second]
theorem wz : W * Z = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
theorem ycy : Y * C * Y = C := by
  rw [mul_assoc, (d.yc R).eq, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
theorem zy : Commute Z Y := by rw [← (d.cc R)]; exact (d.vc R).mul_left (d.yc R)
theorem zv : Commute Z V := by rw [← (d.cc R)]; exact (d.yc R).mul_left (d.vc R)

def h := 1 + Y * C
def f := 1 - C
def r := (1 - B) * (1 + B * Z)
def s := (1 - B * Z) * (1 + B)
def U := I * ∑ i ∈ Finset.range d.p, Y ^ i
def N := T + I - (1 + 1)
def k := (1 - Y) + (d.h R) * (Y - B) * (1 + C)
def l := (d.U R) * (1 - T) + (d.f R) * (d.U R) * (B - T * W) * (1 - Y * C)

theorem hz : (d.h R) * (1 - Y * C) = 1 - Z := by
  unfold h
  rw [show ∀ a : A, (1 + a) * (1 - a) = 1 - a * a by intro a; noncomm_ring,
    ← mul_assoc, (d.ycy R), (d.cc R)]

theorem zh : (1 - Y * C) * (d.h R) = 1 - Z := by
  unfold h
  rw [show ∀ a : A, (1 - a) * (1 + a) = 1 - a * a by intro a; noncomm_ring,
    ← mul_assoc, (d.ycy R), (d.cc R)]

theorem zf : (1 + C) * (d.f R) = 1 - Z := by
  unfold f
  rw [show ∀ a : A, (1 + a) * (1 - a) = 1 - a * a by intro a; noncomm_ring, (d.cc R)]

theorem hf : (d.h R) * (1 - Y) = (1 - Y) * (d.f R) := by
  unfold h f
  rw [add_mul, mul_sub (Y * C), (d.ycy R)]
  noncomm_ring

theorem kf : (d.k R) * (d.f R) = (d.h R) * (d.r R) := by
  have q : (d.r R) = 1 - Y + (Y - B) * (1 - Z) := by
    unfold r
    rw [sub_mul, mul_add B, ← mul_assoc B B, (d.bb R)]
    noncomm_ring
  unfold k
  rw [add_mul, ← (d.hf R), mul_assoc _ (1 + C), (d.zf R), q, mul_add (d.h R) (1 - Y), mul_assoc]

theorem rs : (d.r R) * (d.s R) = (1 - Y) * (1 - T) := by
  have q : (1 + B * Z) * (1 - B * Z) = 1 - T := by rw [← (d.dd R)]; noncomm_ring
  have e : Commute (1 - T) (1 + B) := by
    rw [map_pow]
    exact (Commute.one_left _).sub_left
      ((Commute.one_right _).add_right ((d.byC R).symm.pow_left _))
  unfold r s
  rw [mul_assoc (1 - B), ← mul_assoc (1 + B * Z), q, e.eq, ← mul_assoc, ← (d.bb R)]
  noncomm_ring

theorem sr : (d.s R) * (d.r R) = (1 - Y) * (1 - T) := by
  have q : (1 + B) * (1 - B) = 1 - Y := by rw [← (d.bb R)]; noncomm_ring
  have e : Commute (1 - B * Z) (1 - Y) :=
    (Commute.one_left _).sub_left ((Commute.one_right _).sub_right ((d.byC R).mul_left (d.zy R)))
  unfold r s
  rw [mul_assoc (1 - B * Z), ← mul_assoc (1 + B), q, ← mul_assoc, e.eq, ← (d.dd R)]
  noncomm_ring

theorem commU {a : A} (u : Commute a Y) (v : Commute a V) : Commute a (d.U R) := by
  unfold U
  rw [← inv_pow, map_pow]
  exact (v.pow_right _).mul_right (Commute.sum_right _ _ _ fun i _ => u.pow_right i)

theorem nr : (d.U R) * ((1 - Y) * (1 - T)) = (d.N R) := by
  have q : I * T = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  unfold U N
  rw [← mul_assoc, mul_assoc I, geom_sum_mul_neg, ← map_pow, mul_sub I, mul_one, q,
      sub_mul, one_mul, mul_sub I, mul_one, q]
  abel

theorem ncomm : Commute C (d.N R) := by
  unfold N
  rw [← inv_pow, map_pow, map_pow]
  exact ((odd (d.yc R) (d.vc R)).scale _).symmPoly.sub_right
    ((Commute.one_right _).add_right (.one_right _))

theorem lh : (d.l R) * (d.h R) = (d.f R) * (d.U R) * (d.s R) := by
  have q : B * Z * B = T * W := by
    rw [← (d.dd R), mul_assoc (B * Z) B Z |>.symm, mul_assoc _ Z W,
      ← map_mul ι (d.c * d.c) (d.c * d.c)⁻¹,
        mul_inv_cancel, map_one, mul_one]
  have w : (d.s R) = 1 - T + (B - T * W) * (1 - Z) := by
    unfold s
    rw [sub_mul, mul_add (B * Z), q, mul_sub (B - T * W), sub_mul _ _ Z, mul_assoc T W Z, (d.wz R)]
    noncomm_ring
  have e : Commute (1 - T) (1 - Y) := by
    rw [map_pow]
    exact (Commute.one_left _).sub_left
      ((Commute.one_right _).sub_right ((Commute.refl _).pow_left _))
  have p : (d.U R) * (1 - T) * (d.h R) = (d.f R) * (d.U R) * (1 - T) := by
    apply (diffReg R d.longY).right
    change _ * (1 - Y) = _ * (1 - Y)
    rw [mul_assoc _ (d.h R), (d.hf R), ← mul_assoc _ (1 - Y), mul_assoc (d.U R), e.eq, (d.nr R),
      mul_assoc ((d.f R) * (d.U R)), e.eq, mul_assoc (d.f R), (d.nr R)]
    exact ((Commute.one_left (d.N R)).sub_left (d.ncomm R)).symm.eq
  unfold l
  rw [add_mul, p, mul_assoc _ (1 - Y * C), (d.zh R), w, mul_add ((d.f R) * (d.U R)),
    mul_assoc ((d.f R) * (d.U R))]

theorem kl : (d.k R) * (d.l R) = (d.N R) := by
  have hr : IsRightRegular (d.h R) := by
    have q := (diffReg R d.longZ).right
    rw [← (d.hz R)] at q
    exact q.of_mul
  have a := (d.commU R) (d.byC R) (d.bvC R)
  have b := (d.commU R) (d.zy R) (d.zv R)
  have e : Commute (d.r R) (d.U R) :=
    ((Commute.one_left _).sub_left a).mul_left ((Commute.one_left _).add_left (a.mul_left b))
  have g : Commute (d.N R) (d.h R) := by
    have a := ((Commute.refl d.y).pow_left d.p).map ι
    have b' := ((Commute.refl d.y).pow_left d.p).inv_left.map ι
    have t : Commute (d.N R) Y :=
      (a.add_left b').sub_left ((Commute.one_left _).add_left (.one_left _))
    exact (Commute.one_right _).add_right (t.mul_right (d.ncomm R).symm)
  apply hr
  change (d.k R) * (d.l R) * (d.h R) = (d.N R) * (d.h R)
  rw [mul_assoc, (d.lh R), ← mul_assoc, ← mul_assoc, (d.kf R), mul_assoc (d.h R), e.eq, mul_assoc,
    mul_assoc, (d.rs R), (d.nr R), g.eq]

theorem lk : (d.l R) * (d.k R) = (d.N R) := by
  have hr : IsRightRegular (d.f R) := by
    have q := (diffReg R d.longZ).right
    rw [← show (d.f R) * (1 + C) = 1 - Z by unfold f; rw [← (d.cc R)]; noncomm_ring] at q
    exact q.of_mul
  apply hr
  change (d.l R) * (d.k R) * (d.f R) = (d.N R) * (d.f R)
  rw [mul_assoc, (d.kf R), ← mul_assoc, (d.lh R), mul_assoc, mul_assoc, (d.sr R), (d.nr R)]
  exact ((Commute.one_left (d.N R)).sub_left (d.ncomm R)).eq

def evenPart := 1 - B + Z - Y * C * B * C
def oddPart := Y * C - B * C + C - Y * C * B

theorem parts : (d.k R) = (d.evenPart R) + (d.oddPart R) := by
  unfold k h evenPart oddPart
  rw [← (d.cc R)]
  noncomm_ring [(d.ycy R)]

theorem evenNZ [Nontrivial R] : (d.evenPart R) ≠ 0 := by
  have bn : d.b ≠ 1 := by
    intro e
    have h := d.longY.ne_inv
    simp [← d.sq, e] at h
  have zn : d.c * d.c ≠ 1 := by
    intro e
    have h := d.longZ.ne_inv
    simp [e] at h
  have qn : d.y * d.c * d.b * d.c ≠ 1 := by
    intro e
    have q : d.b = d.y * (d.c * d.c)⁻¹ := by
      have q1 : d.c⁻¹ * d.y⁻¹ = d.y * d.c⁻¹ := by
        rw [← mul_right_inj d.c, ← mul_assoc, ← mul_assoc, d.flip]; group
      calc
        d.b = d.c⁻¹ * d.y⁻¹ * (d.y * d.c * d.b * d.c) * d.c⁻¹ := by group
        _ = d.y * (d.c * d.c)⁻¹ := by rw [e, q1]; group
    have u : d.y = d.c * d.c * (d.c * d.c) := by
      apply mul_left_cancel (a := d.y)
      calc
        d.y * d.y = d.b * d.b * (d.c * d.c * (d.c * d.c)) := by
          rw [q]
          have g : Commute (d.c * d.c) d.y := by
            have j := (show SemiconjBy d.c d.y d.y⁻¹ from d.flip)
            have j' := j.inv_right
            rw [inv_inv] at j'
            exact j'.mul_left j
          rw [mul_assoc d.y _ (d.y * _ ), ← mul_assoc (d.c * d.c)⁻¹, g.inv_left.eq]; group
        _ = d.y * (d.c * d.c * (d.c * d.c)) := by rw [d.sq]
    have g : Commute d.c d.y := by
      rw [u]; exact ((Commute.refl _).mul_right (.refl _)).mul_right
        ((Commute.refl _).mul_right (.refl _))
    exact d.longY.ne_inv (mul_right_cancel (g.eq.symm.trans d.flip))
  intro zero
  have ev := congrArg (fun a : A => a.coeff 1) zero
  unfold evenPart at ev
  rw [← map_mul, ← map_mul, ← map_mul] at ev
  simp [of_apply, one_def, bn, zn, qn] at ev

theorem oddNZ [Nontrivial R] : (d.oddPart R) ≠ 0 := by
  have yn : d.y ≠ 1 := by
    intro e
    exact d.longY.ne_inv (by rw [e, inv_one])
  have bn : d.b ≠ 1 := by
    intro e
    exact yn (by rw [← d.sq, e, one_mul])
  have qn : d.y * d.c * d.b ≠ d.c := by
    intro e
    have c : d.c * d.y⁻¹ = d.y * d.c := by
      have j := (show SemiconjBy d.c d.y d.y⁻¹ from d.flip).inv_right
      rw [inv_inv] at j
      exact j
    rw [← c, mul_assoc] at e
    have h := mul_left_cancel (e.trans (mul_one _).symm)
    have j := inv_mul_eq_one.mp h
    exact bn (mul_left_cancel (d.sq.trans (j.trans (mul_one _).symm)))
  intro zero
  have ev := congrArg (fun a : A => a.coeff d.c) zero
  unfold oddPart at ev
  simp only [← map_mul] at ev
  simp [of_apply, qn, yn, bn] at ev

theorem parity :
    Commute (d.evenPart R) T ∧ SemiconjBy (d.oddPart R) T I ∧
    Commute (d.evenPart R) I ∧ SemiconjBy (d.oddPart R) I T := by
  have yc : SemiconjBy (Y * C) Y V := (show SemiconjBy Y V V from d.yvC R).mul_left (d.yc R)
  have yc' : SemiconjBy (Y * C) V Y := (show SemiconjBy Y Y Y from Commute.refl Y).mul_left (d.vc R)
  have E : Commute (d.evenPart R) T := by
    have e : Commute (d.evenPart R) Y :=
      (((Commute.one_left _).sub_left (d.byC R)).add_left (d.zy R)).sub_left
        ((yc'.mul_left (d.bvC R)).mul_left (d.yc R))
    rw [map_pow]; exact e.pow_right _
  have O : SemiconjBy (d.oddPart R) T I := by
    have q : SemiconjBy (d.oddPart R) Y V :=
      ((yc.sub_left
        ((show SemiconjBy B V V from (d.bvC R)).mul_left (d.yc R))).add_left (d.yc R)).sub_left
        (yc.mul_left (d.byC R))
    rw [← inv_pow, map_pow, map_pow]; exact q.pow_right _
  have E' : Commute (d.evenPart R) I := by
    have q : Commute (d.evenPart R) V :=
      (((Commute.one_left _).sub_left (d.bvC R)).add_left (d.zv R)).sub_left
        (((yc.mul_left (d.byC R)).mul_left (d.vc R)))
    rw [← inv_pow, map_pow]; exact q.pow_right _
  have O' : SemiconjBy (d.oddPart R) I T := by
    have q : SemiconjBy (d.oddPart R) V Y :=
      ((yc'.sub_left
        ((show SemiconjBy B Y Y from (d.byC R)).mul_left (d.vc R))).add_left (d.vc R)).sub_left
        (yc'.mul_left (d.bvC R))
    rw [← inv_pow, map_pow, map_pow]; exact q.pow_right _
  exact ⟨E, O, E', O'⟩

theorem binary [Nontrivial R] [CharP R 2] : TraceUnit R (d.y ^ d.p) := by
  let _ : CharP A 2 := by
    constructor
    intro n
    rw [← map_natCast (singleOneRingHom : R →+* A)]
    change single (1 : G) (n : R) = 0 ↔ 2 ∣ n
    rw [single_eq_zero, CharP.cast_eq_zero_iff R 2]
  obtain ⟨E, O, E', O'⟩ := d.parity R
  have hr := gapReg R (d.longY.pow d.pos)
  apply conjugate (d.longY.pow d.pos) (d.kl R) (d.lk R) (H := 1) _ _
    ⟨_, _, (d.parts R), E, E', O, O'⟩
  · intro q
    rw [(d.parts R)] at q
    have p : Commute (d.oddPart R) T := by
      simpa only [add_sub_cancel_left] using q.sub_left E
    exact (d.oddNZ R) (split_unique hr p O rfl)
  · intro q
    rw [(d.parts R)] at q
    have p : SemiconjBy (d.evenPart R) T I := by
      simpa only [add_sub_cancel_right] using q.sub_left O
    exact (d.evenNZ R) (split_unique hr E p rfl)
  · rw [one_mul, N, CharTwo.add_self_eq_zero, sub_zero, CharTwo.sub_eq_add]
  · rw [mul_one, N, CharTwo.add_self_eq_zero, sub_zero, CharTwo.sub_eq_add]
theorem unit : TraceUnit (ZMod 2) (d.y ^ d.p) := d.binary (ZMod 2)

end Glide
end

end Nil
