module

public import Order.Gardam.Join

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

structure Turn (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V] where
  σ : R ≃+* R
  inv : ∀ x, σ (σ x) = x
  a : V →+ V
  rule : ∀ c x, a (c • x) = σ c • a x
  y : R
  yunit : IsUnit y
  sq : ∀ x, a (a x) = y • x

namespace Turn
variable (T : Turn R V)

omit [IsDomain R] [UniqueFactorizationMonoid R] in
theorem act_inv (x : D) : act T.σ (act T.σ x) = x := by
  obtain ⟨c,rfl⟩ := mk_surjective x
  rw [act_mk,act_mk,T.inv]

omit [IsDomain R] [UniqueFactorizationMonoid R] in
theorem nz {x : D} (n : x ≠ 0) : act T.σ x ≠ 0 := by
  obtain ⟨c,rfl⟩ := mk_surjective x
  simpa using n

def pull (l : F) : F where
  toFun x := T.σ (l (T.a x))
  map_add' x y := by simp
  map_smul' c x := by simp [T.rule,T.inv]

omit [IsDomain R] [UniqueFactorizationMonoid R] in
theorem kills (l : F) (A : List V) : kill l (A.map T.a) ↔ kill (T.pull l) A := by
  simp [kill,pull]

theorem shift : d (R:=R) (T.a v) (A.map T.a) = act T.σ (d v A) := by
  apply le_antisymm
  · have h : act T.σ (d (T.a v) (A.map T.a)) ≤ d v A := by
      apply test1.mpr
      intro l hl
      have hp : kill (T.pull l) (A.map T.a) := by
        apply (T.kills _ _).mpr
        intro x hx
        simp [pull,T.sq,hl x hx]
      have le := test1.mp (le_refl (d (R:=R) (T.a v) (A.map T.a))) (T.pull l) hp
      have q := map_dvd (act T.σ) le
      simpa [Associates.dvd_eq_le,pull,T.sq,T.inv,←mk_mul_mk,mk_eq_one.mpr T.yunit] using q
    have p := map_dvd (act T.σ) h
    rwa [T.act_inv] at p
  apply test1.mpr
  intro l hl
  have p := test1.mp (le_refl (d (R:=R) v A)) (T.pull l) ((T.kills _ _).mp hl)
  simpa [Associates.dvd_eq_le,pull,T.inv] using map_dvd (act T.σ) p

theorem vshift (A : List V) : vol (R:=R) (A.map T.a) = act T.σ (vol A) := by
  induction A with
  | nil => simp [vol]
  | cons x t ih => rw [List.map_cons,vol,vol,T.shift,ih,map_mul]

theorem rshift (n : vol (R:=R) (A++B) ≠ 0) :
    rel (R:=R) (A.map T.a) (B.map T.a) = act T.σ (rel A B) := by
  apply mul_right_cancel₀ (mul_ne_zero (T.nz (factors n).2.1) (T.nz (factors n).2.2))
  rw [←map_mul,←map_mul,←spec,←T.vshift,List.map_append,spec,T.vshift,T.vshift,map_mul]
end Turn
end Cuts.Index
