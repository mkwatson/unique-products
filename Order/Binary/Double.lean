module

public import Order.Binary.Cross
public import Order.Units.RootFactor
public import Order.Binary.Trivial
public import Mathlib.Algebra.MonoidAlgebra.Lift

@[expose] public section
noncomputable section

namespace Cross
open Inversion MonoidAlgebra Coincide.Roots

section
variable {R : Type*} [Ring R] {x w Y Z : R} {m : ℕ}

theorem mkSide (h : 1 - x ^ m = Y) (g : 1 - (w * x) ^ m = Y)
    (r : IsRegular Y) (c : Commute Y Z) (s : Z ^ 2 = 1 - w) :
    ∃ d : Side Y Z, d.K = x * geom x m := by
  have xy : Commute x Y := h ▸ (Commute.one_right _).sub_right (Commute.self_pow _ _)
  have ty : Commute (w * x) Y := g ▸ (Commute.one_right _).sub_right (Commute.self_pow _ _)
  have p : (1 - x) * geom x m = Y := by rw [geom, mul_neg_geom_sum, h]
  have q : (1 - w * x) * geom (w * x) m = Y := by rw [geom, mul_neg_geom_sum, g]
  refine ⟨⟨x * geom x m, -(x * geom (w * x) m), r, c,
    (xy.mul_left (gcom xy m)).symm, (xy.mul_left (gcom ty m)).neg_left.symm, ?_, ?_⟩, rfl⟩
  · have e : Y + Z ^ 2 * (x * geom x m) = (1 - w * x) * geom x m := by
      rw [← p, s, ← mul_assoc (1 - w), ← add_mul, sub_mul, one_mul, sub_add_sub_cancel]
    rw [e, neg_mul, ← mul_assoc, mul_assoc x, geom, geom_sum_mul_neg, g,
      xy.eq, mul_assoc]
  · have e : Y + Z ^ 2 * -(x * geom (w * x) m) = (1 - x) * geom (w * x) m := by
      rw [← q, s, mul_neg, ← mul_assoc (1 - w), ← sub_eq_add_neg, ← sub_mul,
        sub_mul (1 : R) w x, one_mul, sub_sub_sub_cancel_right]
    rw [e, ← mul_assoc, mul_assoc x, geom, geom_sum_mul_neg, h,
      xy.eq, mul_assoc, mul_neg, neg_neg]
end

variable {G : Type*} [Group G]
theorem binaryChar : CharP (MonoidAlgebra (ZMod 2) G) 2 where
  cast_eq_zero_iff n := by
    rw [← map_natCast (singleOneRingHom : ZMod 2 →+* MonoidAlgebra (ZMod 2) G)]
    change single (1 : G) (n : ZMod 2) = 0 ↔ 2 ∣ n
    rw [single_eq_zero, CharP.cast_eq_zero_iff (ZMod 2) 2]

abbrev RingG (G : Type*) [Group G] := MonoidAlgebra (ZMod 2) G
abbrev e (x : G) : RingG G := of (ZMod 2) G x
def D (x : G) : RingG G := 1 - e x

structure Leg (a y z : G) (m : ℕ) : Prop where
  pow : a ^ m = y
  alt : (z ^ 2 * a) ^ m = y
  yz : Commute y z
  long : InfinitePowers y

theorem Leg.side {a y z : G} {m : ℕ} (d : Leg a y z m) :
    ∃ S : Side (D y) (D z), S.K = e a * geom (e a) m := by
  refine mkSide (w := e (z ^ 2)) ?_ ?_ (diffReg _ d.long)
    ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right (d.yz.map _))) ?_
  · rw [e, ← map_pow, d.pow]; rfl
  · rw [e, e, ← map_mul, ← map_pow, d.alt]; rfl
  · unfold D e
    let : CharP (RingG G) 2 := binaryChar
    rw [map_pow, CharTwo.sub_eq_add, CharTwo.sub_eq_add, (Commute.one_left _).add_sq,
      one_pow, show (2 : RingG G) = 0 by rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero],
      zero_mul, zero_mul, add_zero]

end Cross
