module

public import Order.Gardam.Ray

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

def J := rel (R:=R) (ray T u (!r) n) (branch T u r m)

theorem ok (p : Bounded T u) :
    vol (R:=R) (ray T u (!r) n ++ branch T u r m) ≠ 0 := by
  simpa using full T u (!r) n m p

theorem reverse (p : Bounded T u) : J T u r n m = act (T r).σ (J T u r m n) := by
  unfold J
  rw [← (T r).rshift (ok T u r m n p)]
  have e : vol (R:=R) ((ray T u (!r) m).map (T r).a ++
      (branch T u r n).map (T r).a) ≠ 0 := by
    rw [←List.map_append,(T r).vshift]
    exact (T r).nz (ok T u r m n p)
  rw [symm (ok T u r n m p)]
  exact congR (by rw [perm List.perm_append_comm]; exact ok T u r n m p)
    (fun l => (turn2 T r _ l).symm)

theorem existsCut (p : Bounded T u) :
    ∃ N, ∀ r n m, N ≤ n → N ≤ m → J T u r n m = J T u r N N := by
  obtain ⟨N,hN⟩ := endStable T u p
  have fixed (q : Bool) (x y : ℕ) (hx : N ≤ x) : J T u q x y = J T u q N y := by
    induction x,hx using Nat.le_induction with
    | base => rfl
    | succ i hi ih =>
      refine Eq.trans ?_ ih
      have e := hN (!q) i y hi
      simp only [front,Bool.not_not,branch,ray,List.map_nil,List.append_nil] at e
      unfold J
      have k := ok T u q (i+1) y p
      rw [snoc] at k ⊢
      have z : (ray T u (!q) i ++ [tip T u (!q) i]).Perm (tip T u (!q) i :: ray T u (!q) i) :=
        List.perm_append_comm
      rw [relPerm k z (List.Perm.refl _)]
      exact extend (by rw [←perm (z.append (List.Perm.refl _))]; exact k) e
  refine ⟨N,fun q x y hx hy => ?_⟩
  rw [fixed q x y hx,reverse T u q N y p,fixed q y N hy,←reverse T u q N N p]

open scoped Classical
def size := if p : Bounded T u then Classical.choose (existsCut T u p) else 0
def cut := J T u r (size T u) (size T u)

theorem atCut (p : Bounded T u) (x : size T u ≤ n) (y : size T u ≤ m) :
    J T u r n m = cut T u r := by
  unfold cut size at *
  simp only [dite_eq_left p] at *
  exact Classical.choose_spec (existsCut T u p) r n m x y

theorem cut_ne (p : Bounded T u) : cut T u r ≠ 0 := (factors (ok T u r _ _ p)).1
theorem cut_fixed (p : Bounded T u) : cut T u r = act (T r).σ (cut T u r) :=
  reverse T u r _ _ p

end Cuts.Index
