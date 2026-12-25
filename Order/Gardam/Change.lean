module

public import Order.Gardam.Stable
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section
namespace Cuts.Index
open Associates
local notation "mk" => Associates.mk
variable {R V : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [AddCommGroup V] [Module R V]
local notation "D" => Associates R
local notation "F" => V →ₗ[R] R
variable {A B C : List V} {v w : V}
variable (T : Bool → Turn R V) (u : V) (r : Bool) (n m : ℕ)

omit [UniqueFactorizationMonoid R] in
theorem scale_ray (c : R) (hc : c ≠ 0) :
    EquivList R (ray T (c • u) r n) (ray T u r n) := by
  induction n generalizing c r with
  | zero => exact fun _ => Iff.rfl
  | succ n ih =>
    intro l
    simp only [ray,kcons,(T r).kills, map_smul,smul_eq_mul,mul_eq_zero,hc,false_or]
    exact and_congr_right fun _ => ih (!r) c hc _

theorem same_cut {z : V} (pu : Bounded T u) (pz : Bounded T z)
    (e : ∀ i, EquivList R (ray T z (!r) (2*i)) (ray T u (!r) (2*i))) :
    cut T z r = cut T u r := by
  let i := size T u + size T z
  have a : size T u ≤ 2*i := by unfold i; omega
  have b : size T z ≤ 2*i := by unfold i; omega
  rw [←atCut T z r _ _ pz b b,←atCut T u r _ _ pu a a]
  apply congrRel (ok T z r _ _ pz) (ok T u r _ _ pu) (e i)
  intro l
  rw [branch,branch,(T r).kills,(T r).kills]
  exact e i _

def change (f g : R) := f • u + g • (T r).a u
def off (g : R) := (T r).y * (T r).σ g
def delta (f g : R) := f * (T r).σ f - off T r g * g
variable (f g : R)
omit [UniqueFactorizationMonoid R] [IsDomain R] in
theorem turnChange : (T r).a (change T u r f g) =
    off T r g • u + (T r).σ f • (T r).a u := by
  rw [change,map_add,(T r).rule,(T r).rule,(T r).sq,smul_smul,off,mul_comm,add_comm]

omit [UniqueFactorizationMonoid R] in
theorem pairs (hd : delta T r f g ≠ 0) :
    EquivList R (ray T (change T u r f g) r (2*n)) (ray T u r (2*n)) := by
  induction n with
  | zero => exact fun _ => Iff.rfl
  | succ n ih =>
    intro l
    have inter : ∀ a b : R, (f*a+g*b = 0 ∧ off T r g*a+(T r).σ f*b = 0) ↔ a=0 ∧ b=0 := by
      intro a b
      constructor
      · rintro ⟨h,k⟩
        constructor
        · apply (mul_eq_zero.mp (show delta T r f g * a = 0 by
            unfold delta
            linear_combination (T r).σ f * h - g * k)).resolve_left hd
        apply (mul_eq_zero.mp (show delta T r f g * b = 0 by
          unfold delta
          linear_combination f * k - off T r g * h)).resolve_left hd
      rintro ⟨rfl,rfl⟩
      simp
    rw [show 2*(n+1)=2*n+1+1 by omega]
    simp only [ray,List.map_cons,kcons,Bool.not_not,turnChange,map_add,map_smul,smul_eq_mul,
      ←and_assoc]
    rw [show l (change T u r f g) = f*l u + g*l ((T r).a u) by simp [change], inter,
      (T r).kills,(T (!r)).kills,(T r).kills,(T (!r)).kills,ih]

theorem opposite (p : Bounded T u) (q : Bounded T (change T u r f g))
    (hd : delta T r f g ≠ 0) :
    cut T (change T u r f g) (!r) = cut T u (!r) := by
  apply same_cut T u (!r) p q
  simp only [Bool.not_not]
  exact fun i => pairs T u r i f g hd

def left := branch T u (!r) (2*n)
def right := ((left T u r n).map (T r).a)
theorem balance (p : Bounded T u) (large : size T u ≤ 2*n) :
    cut T u r * d (R:=R) u (left T u r n) =
    cut T u (!r) * d u ((T r).a u :: right T u r n) := by
  have a : size T u ≤ 2*n+1 := by omega
  have b : size T u ≤ 2*n+2 := by omega
  rw [←atCut T u r _ _ p a a,←atCut T u (!r) _ _ p b large]
  unfold J
  rw [symm (ok T u (!r) _ _ p)]
  simp only [Bool.not_not,ray,branch,List.map_cons,left,right]
  exact move (by simpa only [branch,ray,Bool.not_not,List.map_cons] using ok T u r (2*n+1) (2*n+1) p)
end Cuts.Index
