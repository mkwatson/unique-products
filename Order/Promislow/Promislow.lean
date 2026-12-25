module

public import Order.Promislow.Shell
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.FinCases

/-! The doubled affine chart of Tabei, section 2. The tag order is I,X,Y,Z.
The model assumption is just a bijection with four copies of the integer
lattice and the formula for the translation part of multiplication. -/

@[expose] public section
noncomputable section

namespace Promislow
open Finset Shell

abbrev V := ℤ × ℤ × ℤ
abbrev C := Fin 4 × V

def bits (i : Fin 4) : V :=
  match i.val with
  | 0 => (0, 0, 0)
  | 1 => (1, 1, 0)
  | 2 => (0, 1, 1)
  | _ => (1, 0, 1)

def vec (p : C) : V :=
  (2 * p.2.1 + (bits p.1).1, 2 * p.2.2.1 + (bits p.1).2.1, 2 * p.2.2.2 + (bits p.1).2.2)

def turn (i a : ℤ) := if i % 2 = 0 then a else -a

def op (a b : V) : V :=
  (a.1 + turn a.2.2 b.1, a.2.1 + turn a.1 b.2.1, a.2.2 + turn a.2.1 b.2.2)

def norm (v : V) := max |v.1| (max |v.2.1| |v.2.2|)

theorem injective : Function.Injective vec := by
  rintro ⟨i, a, b, c⟩ ⟨j, d, e, f⟩ h
  fin_cases i <;> fin_cases j <;>
    simp [vec, bits, Prod.mk.injEq] at h ⊢ <;> omega

def seed : Finset C :=
  { (1, 0, 0, 0), (1, -1, 0, 0), (1, 0, -1, 0), (1, -1, 1, 0), (1, -1, 0, 1), (1, 0, 0, 1),
    (3, 0, 0, -1), (3, 0, 0, 0), (3, 0, 1, -1), (3, 0, 1, 0), (3, -1, 0, 0), (3, -1, 1, -1),
    (0, 0, 1, 0), (0, 0, -1, 0) }

set_option maxHeartbeats 1600000 in
theorem verified : seed.Nonempty ∧ (∀ a ∈ seed, norm (vec a) ≤ 3) ∧
    ∀ a ∈ seed, ∀ b ∈ seed, ∃ c ∈ seed, ∃ d ∈ seed,
      c ≠ a ∧ op (vec c) (vec d) = op (vec a) (vec b) := by
  decide +kernel

variable {G : Type*} (e : G ≃ C)
def v (g : G) := vec (e g)
def Law [Group G] := ∀ g h : G, v e (g * h) = op (v e g) (v e h)

theorem small (g : G) (r : ℤ) (h : norm (v e g) ≤ 2 * r) :
    (let p := (e g).2;
    -r ≤ p.1 ∧ p.1 ≤ r ∧ -r ≤ p.2.1 ∧ p.2.1 ≤ r ∧ -r ≤ p.2.2 ∧ p.2.2 ≤ r) := by
  unfold v at h
  generalize e g = p at *
  rcases p with ⟨i, a, b, c⟩
  fin_cases i <;> simp [norm, vec, bits, abs_le] at * <;> omega

def cube (r : ℕ) : Finset G :=
  let a := Icc (-(r : ℤ)) (r : ℤ)
  (univ ×ˢ a ×ˢ a ×ˢ a).map e.symm.toEmbedding

theorem cube_mem (g : G) (r : ℕ) : g ∈ cube e r ↔
    (let p := (e g).2;
    -(r : ℤ) ≤ p.1 ∧ p.1 ≤ r ∧ -(r : ℤ) ≤ p.2.1 ∧ p.2.1 ≤ r ∧ -(r : ℤ) ≤ p.2.2 ∧ p.2.2 ≤ r) := by
  simp [cube, and_assoc]

theorem cube_card (r : ℕ) : (cube e r).card = 4 * (2 * r + 1) ^ 3 := by
  have h : ((r : ℤ) + 1 + r).toNat = 2 * r + 1 := by omega
  simp [cube, card_product, Int.card_Icc, h]
  ring

theorem cube_high (r : ℕ) (g : G) (h : g ∈ cube e r) : norm (v e g) ≤ 2 * (r : ℤ) + 1 := by
  rw [cube_mem] at h
  unfold v
  generalize e g = p at *
  rcases p with ⟨i, a, b, c⟩
  fin_cases i <;> simp [norm, vec, bits, abs_le] at * <;> omega

variable [Group G] (law : Law e)
include law

def chart (H : Law e) : Coordinates G where
  x g := (v e g).1
  y g := (v e g).2.1
  z g := (v e g).2.2
  tr g a b c ha hb hc := by
    let u := e.symm (0, a / 2, b / 2, c / 2)
    have r : v e u = (a, b, c) := by
      simp [v, u, vec, bits]
      omega
    have q := H u (u⁻¹ * g)
    rw [mul_inv_cancel_left, r] at q
    simp [op, turn, ha, hb, hc, Prod.ext_iff] at q
    exact ⟨u, by rw [r], by rw [r], by rw [r], by omega, by omega, by omega⟩

theorem tri (g h : G) : norm (v e (g * h)) ≤ norm (v e g) + norm (v e h) := by
  let l := norm (v e g)
  let r := norm (v e h)
  rw [law]
  change norm (op (v e g) (v e h)) ≤ l + r
  have P : norm (v e g) ≤ l := le_rfl
  have Q : norm (v e h) ≤ r := le_rfl
  simp only [norm, op, turn, max_le_iff, abs_le] at P Q ⊢
  split_ifs <;> omega

theorem rev_aux (g : G) : norm (v e g⁻¹) ≤ norm (v e g) := by
  have zz : v e 1 = (0, 0, 0) := by
    have p := law 1 (e.symm (0, 0, 0, 0))
    rw [one_mul, show v e (e.symm (0, 0, 0, 0)) = (0, 0, 0) by simp [v, vec, bits]] at p
    simpa [op, turn] using p.symm
  have p := law g g⁻¹
  rw [mul_inv_cancel, zz] at p
  let l := norm (v e g)
  change norm (v e g⁻¹) ≤ l
  have H : norm (v e g) ≤ l := le_rfl
  simp only [norm, op, turn, max_le_iff, abs_le, Prod.mk.injEq] at H p ⊢
  split_ifs at p <;> omega

theorem result (k n : ℕ) (big : 1441 ≤ k) (lo : k ^ 3 ≤ n) (hi : n < (k + 1) ^ 3) :
    ∃ B : Finset G, B.card = n ∧ Repeated B ∧
      ∀ x ∈ B, norm (v e x) ≤ 2 * (k : ℤ) + 14 := by
  classical
  let A := seed.map e.symm.toEmbedding
  have mem (a) : a ∈ A ↔ e a ∈ seed := by simp [A]
  obtain ⟨⟨p, hp⟩, bound, coll⟩ := verified
  have ph : e.symm p ∈ A := (mem _).mpr (by simpa)
  have bad : Repeated A := by
    intro a ha b hb
    obtain ⟨c, hc, d, hd, ne, eq⟩ := coll _ ((mem _).mp ha) _ ((mem _).mp hb)
    refine ⟨e.symm c, (mem _).mpr (by simpa), e.symm d, (mem _).mpr (by simpa),
      fun h => ne (e.symm_apply_eq.mp h), ?_⟩
    apply e.injective
    apply injective
    change v e _ = v e _
    rw [law, law]
    simpa [v] using eq
  let E := (cube e (k + 7)).filter
    (fun g => 2 * (k : ℤ) - 14 ≤ norm (v e g) ∧ norm (v e g) ≤ 2 * k + 14)
  let T := (cube e (k + 7)).filter
    (fun g => 2 * (k : ℤ) - 2 ≤ norm (v e g) ∧ norm (v e g) ≤ 2 * k + 2)
  let j := (k - 1) / 2
  have contain (x) (h : norm (v e x) ≤ 2 * (k : ℤ) + 14) : x ∈ cube e (k + 7) :=
    (cube_mem _ _ _).mpr (small _ _ _ (by omega))
  have sym (x : G) : norm (v e x⁻¹) = norm (v e x) :=
    le_antisymm (rev_aux e law x) (by simpa using rev_aux e law x⁻¹)
  refine radius (chart e law) (tri e law) sym A bad _ ph
    (fun g hg => bound _ ((mem _).mp hg)) k n big lo hi (cube e j) T E ?_ ?_ ?_ ?_ ?_
  · intro g h
    change norm (v e g) ≤ (k : ℤ)
    have := cube_high e _ _ h
    unfold j at *
    omega
  · intro g
    exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨contain g
      (le_trans h.2 (by omega)), h⟩⟩
  · intro g
    exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨contain g h.2, h⟩⟩
  · rw [cube_card]
    have q := Nat.pow_le_pow_left (show 2 * (k + 1) ≤ 3 * (2 * j + 1) by unfold j; omega) 3
    rw [mul_pow, mul_pow 3] at q
    omega
  · have sub : cube e (k - 8) ⊆ cube e (k + 7) := by
      intro g h
      have := cube_high e _ _ h
      exact contain _ (by omega)
    have area : E ⊆ cube e (k + 7) \ cube e (k - 8) := by
      intro g h
      obtain ⟨a, b, _⟩ := mem_filter.mp h
      exact mem_sdiff.mpr ⟨a, fun q => by have := cube_high e _ _ q; omega⟩
    apply (card_le_card area).trans
    rw [card_sdiff_of_subset sub, cube_card, cube_card, tsub_le_iff_right]
    obtain ⟨l, r⟩ := Nat.exists_eq_add_of_le (show 8 ≤ k by omega)
    rw [r, Nat.add_sub_cancel_left]
    nlinarith

end Promislow
end
