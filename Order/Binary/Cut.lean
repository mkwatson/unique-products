module

public import Order.Binary.Double

@[expose] public section
noncomputable section

namespace Cross
open Inversion MonoidAlgebra Coincide.Roots
variable {G : Type*} [Group G] (S : Subgroup G)
open scoped Classical in
def cut : RingG G →+ RingG G where
  toFun f := ofCoeff (f.coeff.filter (· ∈ S))
  map_zero' := by ext; simp [Finsupp.filter_apply]
  map_add' a b := by apply coeff_injective; simp [Finsupp.filter_add]

open scoped Classical in
theorem cut_at (u : RingG G) (g : G) :
    (cut S u).coeff g = if g ∈ S then u.coeff g else 0 := by
  change (ofCoeff _).coeff _ = _
  rw [coeff_ofCoeff, Finsupp.filter_apply]

theorem cut_single (g : G) (c : ZMod 2) [Decidable (g ∈ S)] :
    cut S (single g c) = if g ∈ S then single g c else 0 := by
  classical
  ext h
  rw [cut_at]
  split <;> split <;> first | rfl | (simp_all [Finsupp.single_apply]; grind)

theorem cut_e (g : G) [Decidable (g ∈ S)] :
    cut S (e g) = if g ∈ S then e g else 0 := cut_single _ _ _

@[simp] theorem cut_one : cut S 1 = 1 := by
  classical
  rw [one_def, cut_single, ite_eq_left S.one_mem]

structure Inside (x : RingG G) : Prop where
  left : ∀ u, cut S (x * u) = x * cut S u
  right : ∀ u, cut S (u * x) = cut S u * x

variable {S} {x y : RingG G} {a z : G}

namespace Inside
theorem fixed (h : Inside S x) : cut S x = x := by simpa using h.left 1

theorem monomial {r : ZMod 2} (h : a ∈ S) : Inside S (single a r) := by
  classical
  constructor <;> intro u <;> ext g
  · rw [cut_at, coeff_single_mul_apply, coeff_single_mul_apply, cut_at,
      S.mul_mem_cancel_left (S.inv_mem h)]
    split <;> simp
  · rw [cut_at, coeff_mul_single_apply, coeff_mul_single_apply, cut_at,
      S.mul_mem_cancel_right (S.inv_mem h)]
    split <;> simp

theorem basic (h : a ∈ S) : Inside S (e a) := monomial h
theorem one : Inside S 1 := by rw [one_def]; exact monomial S.one_mem
theorem add (f : Inside S x) (g : Inside S y) : Inside S (x + y) := by
  constructor <;> intro u <;> simp only [add_mul, mul_add, map_add, f.left, g.left,
    f.right, g.right]
theorem sub (f : Inside S x) (g : Inside S y) : Inside S (x - y) := by
  constructor <;> intro u <;> simp only [sub_mul, mul_sub, map_sub, f.left, g.left,
    f.right, g.right]
theorem mul (f : Inside S x) (g : Inside S y) : Inside S (x * y) := by
  constructor <;> intro u
  · rw [mul_assoc, f.left, g.left, mul_assoc]
  · rw [← mul_assoc, g.right, f.right, mul_assoc]
theorem pow (f : Inside S x) (n : ℕ) : Inside S (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul f
theorem series (f : Inside S x) (n : ℕ) : Inside S (geom x n) := by
  induction n with
  | zero =>
    simp only [geom, Finset.range_zero, Finset.sum_empty]
    constructor <;> simp
  | succ n ih =>
    rw [geom, Finset.sum_range_succ]
    exact ih.add (f.pow n)
theorem diff (h : z ∈ S) : Inside S (D z) := one.sub (basic h)

end Inside

def aug : RingG G →ₐ[ZMod 2] ZMod 2 := lift _ _ _ (1 : G →* ZMod 2)
@[simp] theorem aug_D (a : G) : aug (D a) = 0 := by
  simp [aug, D, e, of_apply]

theorem inside_of_single {g : G} {r : ZMod 2}
    (h : aug (cut S (single g r)) = 1) : Inside S (single g r) := by
  classical
  by_cases q : g ∈ S
  · exact Inside.monomial q
  rw [cut_single, ite_eq_right q, map_zero] at h
  exact (zero_ne_one h).elim

theorem cut_series {n : ℕ} (p : 0 < n) (out : ∀ i : ℕ, 0 < i → i < n → a ^ i ∉ S)
    (last : a ^ n ∈ S) :
    cut S (e a * geom (e a) n) = e (a ^ n) := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  rw [geom, Finset.mul_sum, map_sum,
    Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (by omega))]
  · rw [← pow_succ', e, ← map_pow]
    exact (Inside.basic last).fixed
  intro i hi h
  rw [Finset.mem_range] at hi
  rw [← pow_succ', e, ← map_pow]
  exact (cut_e S (a ^ (i + 1))).trans (ite_eq_right (out _ (by omega) (by omega)))

end Cross
