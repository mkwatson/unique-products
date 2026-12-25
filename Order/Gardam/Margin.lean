module

public import Order.Gardam.Change

/-! A one-row test at the middle edge suffices for the local inequality. -/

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
variable (f g : R)

theorem upper :
    d (R:=R) (change T u r f g) A ≤ mk g * d ((T r).a u) (u::A) := by
  obtain ⟨q,hq⟩ := mk_surjective (d (R:=R) (change T u r f g) A)
  rw [←hq,test]
  intro l hl
  obtain ⟨hz,hA⟩ := kcons.mp hl
  have p := test1.mp hq.le l hA
  simpa [change,hz,mk_le_mk_iff_dvd] using p

theorem lower :
    mk (delta T r f g) * d u A ≤
    mk g * d ((T r).a (change T u r f g)) (change T u r f g :: A) := by
  obtain ⟨q,hq⟩ := mk_surjective (mk (delta T r f g) * d u A)
  rw [←hq,test]
  intro l hl
  obtain ⟨hz,hA⟩ := kcons.mp hl
  simp [change] at hz
  have e : g * l ((T r).a (change T u r f g)) = -(delta T r f g * l u) := by
    rw [turnChange,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,delta]
    linear_combination (T r).σ f * hz
  rw [e,dvd_neg,←mk_le_mk_iff_dvd,hq,←mk_mul_mk]
  exact mul_dvd_mul (dvd_refl _) (test1.mp le_rfl l hA)

def a0 := d (R:=R) u (left T u r n)
def a1 := d (R:=R) ((T r).a u) (u :: left T u r n)
theorem eqn (p : Bounded T u) (large : size T u ≤ 2*n) :
    cut T u r * a0 T u r n = cut T u (!r) * act (T r).σ (a1 T u r n) := by
  rw [a0,a1,balance T u r n p large,←(T r).shift,List.map_cons,(T r).sq]
  congr 1
  apply le_antisymm
  · apply test1.mpr
    intro l hl
    have k : kill l ((T r).a u :: right T u r n) := hl
    have q := test1.mp (le_refl (d (R:=R) u ((T r).a u::right T u r n))) l k
    simpa [←mk_mul_mk,mk_eq_one.mpr (T r).yunit] using q
  apply test1.mpr
  intro l hl
  have k : kill l ((T r).a u :: right T u r n) := hl
  have q := test1.mp (le_refl (d (R:=R) ((T r).y • u) ((T r).a u::right T u r n))) l k
  simpa [right,←mk_mul_mk,mk_eq_one.mpr (T r).yunit] using q

theorem n0 (p : Bounded T u) : a0 T u r n ≠ 0 := by
  obtain ⟨b,bn,e⟩ := p (!r)
  exact ne_zero_of_dvd_ne_zero bn (e (2*n))

theorem n1 (p : Bounded T u) (large : size T u ≤ 2*n) : a1 T u r n ≠ 0 := by
  have j := mul_ne_zero (cut_ne T u r p) (n0 T u r n p)
  rw [eqn T u r n p large] at j
  intro z
  rw [z,show (0:D) = mk (0:R) from rfl,act_mk,map_zero,mk_zero,mul_zero] at j
  exact j rfl

theorem margins (hd : delta T r f g ≠ 0) :
    a0 T (change T u r f g) r n ≤ mk g * a1 T u r n ∧
    mk (delta T r f g) * a0 T u r n ≤ mk g * a1 T (change T u r f g) r n := by
  have e : EquivList R (left T (change T u r f g) r n) (left T u r n) := by
    intro l
    simp only [left,branch,Bool.not_not,(T (!r)).kills,pairs T u r n f g hd _]
  unfold a0 a1
  constructor
  · rw [dcongr (fun l => (e l).symm)]
    exact upper T u r f g
  have t := lower (A:=left T u r n) T u r f g
  rwa [dcongr (A:=change T u r f g::left T u r n)
    (B:=change T u r f g::left T (change T u r f g) r n)
    (fun l => by simp only [kcons,e l])] at t
end Cuts.Index
