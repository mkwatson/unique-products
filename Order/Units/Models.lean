module

public import Order.Units.Integral
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Tactic.IntervalCases

/-! The affine groups of the eight left permutation lists. Positions
are indexed from zero in this file. -/

@[expose] public section

namespace Dietzel
open Coincide Inversion SemidirectProduct Multiplicative
abbrev I := Fin 8
abbrev V := I → ℤ
abbrev P := Equiv.Perm I
def action : P →* MulAut (Multiplicative V) where
  toFun p :=
    { toFun := fun v => ofAdd fun i => v.toAdd (p.symm i)
      invFun := fun v => ofAdd fun i => v.toAdd (p i)
      left_inv := by intro v; apply toAdd.injective; funext i; simp
      right_inv := by intro v; apply toAdd.injective; funext i; simp
      map_mul' := by intros; rfl }
  map_one' := rfl
  map_mul' _ _ := rfl

abbrev Aff := Multiplicative V ⋊[action] P

structure Row where
  s : I → P
  i : I
  j : I

namespace Row
variable (t : Row)

def x (i : I) : Aff :=
  ⟨ofAdd (fun k => if i = k then 1 else 0), t.s i⟩

def S := Subgroup.closure (Set.range t.x)
abbrev G := ↥t.S
def gen (i : I) : t.G := ⟨t.x i, Subgroup.subset_closure ⟨i, rfl⟩⟩
def π : t.G →* P := rightHom.comp t.S.subtype
def a := t.gen 0 * (t.gen t.i)⁻¹
def c := t.gen 0 * (t.gen t.j)⁻¹
def b := t.a * t.a
def y := t.a ^ 4
def z := t.c ^ 2
def w := t.b * t.z * t.b⁻¹ * t.z⁻¹
def r (i : ℕ) := (t.a ^ (i + 1))⁻¹ * t.z * t.a ^ (i + 1)

def same (g h : t.G) := ∀ i : I, g.val.right i = h.val.right i ∧
  g.val.left.toAdd i = h.val.left.toAdd i
instance (g h : t.G) : Decidable (t.same g h) := by unfold same; infer_instance
theorem same_iff (g h : t.G) : t.same g h ↔ g = h := by
  refine ⟨fun h => Subtype.ext (SemidirectProduct.ext ?_ ?_), ?_⟩
  · exact toAdd.injective (funext fun i => (h i).2)
  · exact Equiv.ext fun i => (h i).1
  · rintro rfl i; exact ⟨rfl, rfl⟩

def valid :=
  (∀ i, t.π t.y i = i) ∧ (∀ i, t.π t.z i = i) ∧
  ¬ t.same t.y 1 ∧ ¬ t.same t.z 1 ∧ ¬ t.same (t.y * t.z) 1 ∧
  t.same ((t.a * t.z) ^ 4) t.y ∧ t.same (t.c * t.y) (t.y⁻¹ * t.c) ∧
  t.same (t.w * t.b * t.w) t.b ∧ t.same (t.w * t.c) (t.c * t.w) ∧
  ¬ t.same (t.a * t.w) (t.w * t.a) ∧
  ¬ t.same (t.r 0) t.z ∧ ¬ t.same (t.r 1) t.z ∧ ¬ t.same (t.r 2) t.z
instance : Decidable t.valid := by unfold valid; infer_instance

theorem pure (g : t.G) (h : t.π g = 1) : g.val = inl g.val.left := by
  exact SemidirectProduct.ext rfl h

theorem ab {g h : t.G} (hg : t.π g = 1) (hh : t.π h = 1) : Commute g h := by
  apply Subtype.ext
  change g.val * h.val = h.val * g.val
  rw [t.pure _ hg, t.pure _ hh, ← map_mul, ← map_mul, mul_comm]

theorem long {g : t.G} (h : t.π g = 1) (ne : g ≠ 1) : InfinitePowers g := by
  intro m n e
  change g ^ m = g ^ n at e
  have nz : ∃ i, g.val.left.toAdd i ≠ 0 := by
    by_contra! bad
    apply ne
    apply Subtype.ext
    exact SemidirectProduct.ext (toAdd.injective (funext bad)) h
  obtain ⟨i, hi⟩ := nz
  have q := congrArg t.S.subtype e
  rw [map_pow, map_pow, Subgroup.subtype_apply, t.pure g h, ← map_pow, ← map_pow, inl_inj] at q
  have f := congrFun (congrArg toAdd q) i
  simp only [toAdd_pow, Pi.smul_apply, nsmul_eq_mul] at f
  exact Int.ofNat_injective (mul_right_cancel₀ hi f)

set_option maxRecDepth 8192 in
theorem data (h : t.valid) :
    ∃ d : Roots t.G, d.y = t.y ∧ Nonempty d.Orbit := by
  simp only [valid, same_iff] at h
  obtain ⟨hy, hz, ny, nz, nyz, root, flip, turn, wc, aw, r0, r1, r2⟩ := h
  have py : t.π t.y = 1 := Equiv.ext hy
  have pz : t.π t.z = 1 := Equiv.ext hz
  have pw : t.π t.w = 1 := by simp [w, pz]
  have pr (i) : t.π (t.r i) = 1 := by simp [r, pz]
  let d : Roots t.G := ⟨t.a, t.c, t.y, t.z, 4, 2, rfl, root, rfl, flip,
    t.ab py pz, t.long py ny, t.long pz nz⟩
  refine ⟨d, rfl, ⟨⟨t.b, t.w, t.r, ?_, turn, (show Commute t.w t.c from wc),
    t.ab pw py, (show ¬Commute t.a t.w from aw), ?_,
    fun i => t.ab pz (pr i), fun i j => t.ab (pr i) (pr j), fun i => t.ab pw (pr i),
    fun i => t.ab py (pr i), ?_, t.long (by change t.π (t.y * t.z) = 1; simp [py, pz]) nyz⟩⟩⟩
  · change (t.a * t.a) * (t.a * t.a) = t.a ^ 4
    rw [show 4 = 2 + 2 from rfl, pow_add, pow_two]
  · intro i
    change t.a ^ (i + 1) * t.r i = t.z * t.a ^ (i + 1)
    rw [r, ← mul_assoc, mul_inv_cancel_left]
  · intro i hi
    change i < 3 at hi
    change InfinitePowers (t.z⁻¹ * t.r i)
    apply t.long (g := t.z⁻¹ * t.r i) (by simp [pr, pz])
    intro e
    have e' := (eq_of_inv_mul_eq_one e).symm
    interval_cases i <;> contradiction

theorem units (h : t.valid) (R : Type*) [Ring R] [Nontrivial R] :
    TraceUnit R (t.y ^ 9) := by
  obtain ⟨d, hy, ⟨u⟩⟩ := t.data h
  rw [← hy]
  exact u.integral R
end Row
end Dietzel
