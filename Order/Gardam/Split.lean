module

public import Order.Gardam.Stable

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

/-- If later columns impose no extra restriction at the origin, all cuts split. -/
theorem uncoupled (p : Bounded T u) (base : ∀ q i, h T u q i = h T u q 0) :
    cut T u r = 1 := by
  have st (q : Bool) (i j a : ℕ) : front T u q i j = front T u q i a := by
    induction i generalizing q j a with
    | zero => exact (base (!q) j).trans (base (!q) a).symm
    | succ i ih => rw [advance,advance,ih (!q) _ (a+1)]
  have e (i j : ℕ) : J T u r i j = 1 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      refine Eq.trans ?_ ih
      have e := st (!r) i j 0
      simp only [front,Bool.not_not,branch,ray,List.map_nil,List.append_nil] at e
      unfold J
      have k := ok T u r (i+1) j p
      rw [snoc] at k ⊢
      have z : (ray T u (!r) i ++ [tip T u (!r) i]).Perm (tip T u (!r) i :: ray T u (!r) i) :=
        List.perm_append_comm
      rw [relPerm k z (List.Perm.refl _)]
      exact extend (by rw [←perm (z.append (List.Perm.refl _))]; exact k) e
  exact e _ _
end Cuts.Index
