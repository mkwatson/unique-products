module

public import Order.Metabelian

/-! Coordinates relative to a section. The finite quotient need not commute. -/

@[expose] public section

namespace Fibres
open Finset
noncomputable section

variable {G H V : Type} [Group G] [Group H] [AddCommGroup V]

/-- Coordinates on a group extension with abelian kernel. -/
structure Chart (G H V : Type) [Group G] [Group H] [AddCommGroup V] where
  /-- Quotient homomorphism. -/
  π : G →* H
  /-- Chosen representative of a fibre. -/
  r : H → G
  sec : ∀ s, π (r s) = s
  /-- Inclusion of the kernel in additive coordinates. -/
  tr : V → G
  add : ∀ u v, tr (u + v) = tr u * tr v
  ker : ∀ v, π (tr v) = 1
  inj : Function.Injective tr
  /-- Kernel coordinate relative to the chosen representative. -/
  z : G → V
  split : ∀ g, r (π g) * tr (z g) = g

/-- Form a chart from a section and additive coordinates on the kernel. -/
def chart (π : G →* H) (r : H → G) (sec : ∀ s, π (r s) = s)
    (e : Additive π.ker ≃+ V) : Chart G H V where
  π := π
  r := r
  sec := sec
  tr v := (e.symm v).toMul.val
  add := by intros; rw [map_add]; rfl
  ker v := (e.symm v).toMul.prop
  inj := fun _ _ h => e.symm.injective (Additive.toMul.injective (Subtype.ext h))
  z g := e (Additive.ofMul ⟨(r (π g))⁻¹ * g, by rw [MonoidHom.mem_ker, map_mul, map_inv, sec,
      inv_mul_cancel]⟩)
  split := by
    intro g
    rw [AddEquiv.symm_apply_apply]
    exact mul_inv_cancel_left _ _

namespace Chart
variable (C : Chart G H V)

theorem tr_zero : C.tr 0 = 1 := by
  have h := C.add 0 0
  rw [zero_add] at h
  exact mul_left_cancel ((h.symm).trans (mul_one _).symm)

theorem ext {x y : G} (h : C.π x = C.π y) (k : C.z x = C.z y) : x = y := by
  calc
    x = C.r (C.π x) * C.tr (C.z x) := (C.split x).symm
    _ = y := by rw [h, k, C.split]

theorem right (g : G) (v : V) : C.z (g * C.tr v) = C.z g + v := by
  apply C.inj
  apply mul_left_cancel (a := C.r (C.π g))
  have p := C.split (g * C.tr v)
  rw [map_mul, C.ker, mul_one] at p
  rw [p, C.add, ← mul_assoc, C.split]

theorem at_rep (s : H) : C.z (C.r s) = 0 := by
  apply C.inj
  have p := C.split (C.r s)
  rw [C.sec] at p
  exact mul_left_cancel (p.trans (by rw [C.tr_zero, mul_one]))

/-- Kernel coordinate of the product of `g` with the representative of `s`. -/
def w (g : G) (s : H) := C.z (g * C.r s)

theorem compose (g h : G) : C.z (g * h) = C.w g (C.π h) + C.z h := by
  rw [w, ← C.right, mul_assoc, C.split]

theorem chain (g h : G) (s : H) : C.w (g * h) s = C.w g (C.π h * s) + C.w h s := by
  rw [w, mul_assoc, C.compose, map_mul, C.sec]; rfl

/-- Action on the kernel read in the fibre over `s`. -/
def turn (s : H) (v : V) := C.w (C.tr v) s

theorem turn_val (s : H) (v : V) : C.tr (C.turn s v) = (C.r s)⁻¹ * C.tr v * C.r s := by
  have p := C.split (C.tr v * C.r s)
  rw [map_mul, C.ker, C.sec, one_mul] at p
  rw [turn, w, mul_assoc, eq_inv_mul_iff_mul_eq]
  exact p

theorem turn_one (v : V) : C.turn 1 v = v := by
  have e := C.split 1
  rw [map_one] at e
  have com : C.tr v * C.tr (C.z 1) = C.tr (C.z 1) * C.tr v := by
    rw [← C.add, add_comm, C.add]
  apply C.inj
  rw [C.turn_val, show C.r 1 = (C.tr (C.z 1))⁻¹ from eq_inv_of_mul_eq_one_left e,
    inv_inv, ← com, mul_assoc, mul_inv_cancel, mul_one]

theorem turn_nat (s : H) (n : ℕ) (v : V) : C.turn s (n • v) = n • C.turn s v := by
  induction n with
  | zero => simp [turn, w, C.tr_zero, C.at_rep]
  | succ n ih =>
    rw [succ_nsmul, turn, C.add, C.chain, C.ker, one_mul, ← turn, ih, succ_nsmul]
    rfl

variable [Fintype H]

/-- Sum the kernel displacements over the finite quotient. -/
def total : G →* Multiplicative V := MonoidHom.mk'
  (fun g => Multiplicative.ofAdd (∑ s, C.w g s)) (by
    intro g h
    apply congrArg Multiplicative.ofAdd (show (∑ s, C.w (g * h) s) = (∑ s, C.w g s) + ∑ s,
        C.w h s from ?_)
    simp only [C.chain, sum_add_distrib]
    rw [show ∑ s, C.w g (C.π h * s) = ∑ s, C.w g s from Equiv.sum_comp (Equiv.mulLeft _) (C.w g)])

theorem transfer [Finite (Abelianization G)] [IsAddTorsionFree V] (v : V) :
    ∑ s, C.turn s v = 0 := by
  let q := Nat.card (Abelianization G)
  have pos : 0 < q := Nat.card_pos
  have h : (C.total (C.tr v)) ^ q = 1 := by
    rw [← Abelianization.lift_apply_of C.total, ← map_pow, show (Abelianization.of (C.tr v)) ^ q = 1
      from pow_card_eq_one', map_one]
  have e : q • ∑ s, C.turn s v = 0 := congrArg Multiplicative.toAdd h
  exact (nsmul_eq_zero_iff.mp e).resolve_right pos.ne'

end Chart

/-- The integer lattice with coordinate set `P`. -/
abbrev Vec (P : Type) := P → ℤ

variable {P : Type} [Fintype P] [Nonempty P]
open Odd

/-- Maximum absolute coordinate. -/
def size (p : Vec P) : ℤ := univ.sup' univ_nonempty (fun i => |p i|)

theorem coord_le (p : Vec P) (i : P) : |p i| ≤ size p :=
  le_sup' (f := fun i => |p i|) (mem_univ i)

theorem size_pos {p : Vec P} (np : p ≠ 0) : 0 < size p := by
  obtain ⟨i, h⟩ := Function.ne_iff.mp np
  exact (abs_pos.mpr h).trans_le (coord_le p i)

theorem bounded {J : Type} [Finite J] (f : J → Vec P) :
    ∃ n : ℕ, ∀ p : Vec P, p ≠ 0 → ∀ j, dot p (f j) ≤ n * size p := by
  let _ := Fintype.ofFinite J
  let cost (j : J) := ∑ i, (f j i).natAbs
  refine ⟨univ.sup cost, fun p np j => ?_⟩
  have pos := size_pos np
  have hi : (cost j : ℤ) ≤ ↑(univ.sup cost) := by exact_mod_cast le_sup (f := cost) (mem_univ j)
  apply le_trans _ (mul_le_mul_of_nonneg_right hi pos.le)
  simp only [cost, Nat.cast_sum, Int.natCast_natAbs, sum_mul]
  apply sum_le_sum
  intro i _
  calc
    p i * f j i ≤ |p i * f j i| := le_abs_self _
    _ ≤ _ := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (coord_le _ _) (abs_nonneg _)

open scoped Classical in
/-- A signed coordinate vector. -/
def axis (i : P) (b : Bool) : Vec P := fun j => if j = i then (if b then 1 else -1) else 0

namespace Chart
variable (C : Chart G H (Vec P)) [Fintype H]

/-- A signed axis together with a quotient element. -/
abbrev Dir (P H : Type) := P × Bool × H

/-- The difference of a signed axis and its image under the quotient action. -/
def focus (u : Dir P H) := axis u.1 u.2.1 - C.turn u.2.2 (axis u.1 u.2.1)

theorem peak (h : ∀ v, ∑ s, C.turn s v = 0) (p : Vec P) :
    ∃ u, size p ≤ dot p (C.focus u) := by
  classical
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' univ_nonempty (fun i => |p i|)
  change size p = |p i| at hi
  obtain ⟨b, hb⟩ : ∃ b, dot p (axis i b) = size p := by
    by_cases hp : 0 ≤ p i
    · exact ⟨true, by simp [dot, axis, hi, abs_of_nonneg hp]⟩
    exact ⟨false, by simp [dot, axis, hi, abs_of_neg (lt_of_not_ge hp)]⟩
  have ex : ∃ s, dot p (C.turn s (axis i b)) ≤ 0 := by
    by_contra! bad
    have pos := sum_pos (s := univ) (fun s _ => bad s) univ_nonempty
    rw [← map_sum, h, map_zero] at pos
    exact lt_irrefl _ pos
  obtain ⟨s, hs⟩ := ex
  refine ⟨(i, b, s), ?_⟩
  change _ ≤ dot p (axis i b - C.turn s (axis i b))
  rw [map_sub, hb]; omega

end Chart
end

end Fibres
