module

public import Order.Manifold.Torus
public import Mathlib.Algebra.Group.Subgroup.Basic

/-! Products of root intervals with possible singletons on the central fibre. -/

@[expose] public section

namespace Geo
open Finset
open scoped Classical Pointwise
noncomputable section
variable {G : Type*} [Group G] {h : G} {J : Subgroup G}

def Root (h x : G) := x ≠ 1 ∧ ∃ n : ℕ, x ^ (n + 2) = h
def PosWord (h : G) (w : List G) := ∀ s ∈ w, Root h s
def invs (w : List G) := (w.map (·⁻¹)).prod

structure Band (J : Subgroup G) (h : G) (n : ℕ) (A B : Finset G) : Prop where
  left : ∀ a ∈ A, a ∈ J
  one : (1 : G) ∈ A ∧ (1 : G) ∈ B
  hit : ∀ k : ℕ, k ≤ n → Hit A B (h ^ k)
  guard : Guard A B (fun y => ∃ k : ℕ, k ≤ n ∧ y = h ^ k)

variable {A B C D : Finset G} {n m : ℕ}

lemma Band.join (a : Band J h n A B) (b : Band J h m C D)
    (central : ∀ x ∈ J, Commute x h) : Band J h (n + m) (A * C) (D * B) where
  left := by
    intro u hu
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_mul.mp hu
    exact J.mul_mem (a.left x hx) (b.left y hy)
  one := ⟨by simpa using mul_mem_mul a.one.1 b.one.1,
          by simpa using mul_mem_mul b.one.2 a.one.2⟩
  hit := by
    intro k hk
    obtain ⟨x, hx, y, hy, e⟩ := a.hit (k - m) (by omega)
    have t := (b.hit (min k m) (by omega)).wrap hx hy
    rw [((central _ (a.left _ hx)).pow_right _).eq, mul_assoc, e, ← pow_add,
      show min k m + (k - m) = k by omega] at t
    exact t
  guard := by
    intro t ht p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_mul.mp ht
    obtain ⟨z, hz, w, hw, rfl⟩ := mem_mul.mp hp
    rw [mul_assoc, ← mul_assoc y, ← mul_assoc]
    rcases b.guard _ hy _ hz with d | ⟨j, hj, e⟩
    · exact .inl (d.wrap hx hw)
    rw [e, ((central _ (a.left _ hx)).pow_right j).eq, mul_assoc]
    rcases a.guard _ hx _ hw with d | ⟨i, hi, f⟩
    · left
      obtain ⟨l, hl, r, hr, g⟩ := b.hit j hj
      obtain ⟨s, hs, t, ht', u, hu, v, hv, st, uv, ne⟩ := d
      refine ⟨_, mul_mem_mul hs hl, _, mul_mem_mul hr ht', _, mul_mem_mul hu hl, _,
        mul_mem_mul hr hv, ?_, ?_, fun q => ne (mul_right_cancel q)⟩
      · rw [mul_assoc, ← mul_assoc l, g, ← mul_assoc, ((central _ (a.left _ hs)).pow_right j).eq,
          mul_assoc, st]
      rw [mul_assoc, ← mul_assoc l, g, ← mul_assoc, ((central _ (a.left _ hu)).pow_right j).eq,
          mul_assoc, uv]
    exact .inr ⟨j + i, by omega, by rw [f, pow_add]⟩

lemma slot {s : G} (r : Root h s) (j : s ∈ J) :
    ∃ A B : Finset G, Band J h 1 A B ∧ s ∈ A ∧ h * s⁻¹ ∈ A ∧
      Twice A B s ∧ Twice A B (h * s⁻¹) := by
  obtain ⟨ne, d, rfl⟩ := r
  let A := (range (d + 2)).image fun i => s ^ i
  let B : Finset G := {1, s}
  have ha (i : ℕ) (hi : i < d + 2) : s ^ i ∈ A := mem_image_of_mem _ (mem_range.mpr hi)
  have h1 : (1 : G) ∈ A := by simpa using ha 0 (by omega)
  have h2 : s ∈ A := by simpa using ha 1 (by omega)
  have hb : (1 : G) ∈ B := by simp [B]
  have hs : s ∈ B := by simp [B]
  have dbl (i : ℕ) (hi : i < d + 1) : Twice A B (s ^ (i + 1)) := by
    refine ⟨_, ha _ (show i + 1 < d + 2 by omega), _, hb, _, ha i (by omega), _, hs,
      mul_one _, (pow_succ _ _).symm, ?_⟩
    rw [pow_succ]
    exact fun q => ne (mul_left_cancel (q.trans (mul_one _).symm))
  have e : s ^ (d + 2) * s⁻¹ = s ^ (d + 1) := by rw [pow_succ s (d + 1), mul_inv_cancel_right]
  refine ⟨A, B, ?_, h2, by rw [e]; exact ha _ (by omega), by simpa using dbl 0 (by omega),
    by rw [e]; exact dbl d (by omega)⟩
  refine ⟨?_, ⟨h1, hb⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact J.pow_mem j i
  · intro k hk
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · exact ⟨_, h1, _, hb, by simp⟩
    exact ⟨_, ha (d + 1) (by omega), _, hs, by rw [pow_one, pow_succ s (d + 1)]⟩
  intro x hx y hy
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  replace hi := mem_range.mp hi
  rcases mem_insert.mp hy with rfl | hy
  · rw [mul_one]
    cases i with
    | zero => exact .inr ⟨0, by omega, by simp⟩
    | succ i => exact .inl (dbl _ (by omega))
  obtain rfl := mem_singleton.mp hy
  rw [← pow_succ]
  by_cases hi' : i < d + 1
  · exact .inl (dbl _ hi')
  exact .inr ⟨1, by omega, by rw [pow_one, show i + 1 = d + 2 by omega]⟩

theorem wordBand (central : ∀ x ∈ J, Commute x h) (w : List G)
    (good : PosWord h w) (ok : ∀ x ∈ w, x ∈ J) (hn : w ≠ []) :
    ∃ A B : Finset G, Band J h w.length A B ∧
      Twice A B w.prod ∧ Twice A B (h ^ w.length * invs w) := by
  induction w with
  | nil => contradiction
  | cons s w ih =>
    obtain ⟨C, D, b, ls, lt, ds, dt⟩ := slot (good s (by simp)) (ok s (by simp))
    by_cases hw : w = []
    · subst w
      exact ⟨C, D, b, by simpa using ds, by simpa [invs] using dt⟩
    obtain ⟨A, B, a, p, q⟩ := ih (fun x hx => good x (List.mem_cons_of_mem _ hx))
      (fun x hx => ok x (List.mem_cons_of_mem _ hx)) hw
    refine ⟨C * A, B * D, by simpa [Nat.add_comm] using b.join a central,
      by simpa using p.wrap ls b.one.2, ?_⟩
    have l := q.wrap lt b.one.2
    have t := ((central s (ok s (by simp))).inv_left.pow_right w.length).eq
    rw [mul_one, mul_assoc h, ← mul_assoc (s⁻¹), t, mul_assoc, ← mul_assoc h, ← pow_succ'] at l
    simpa [invs, mul_assoc] using l

lemma invs_rev (w : List G) : invs w.reverse = w.prod⁻¹ := by
  induction w with
  | nil => simp [invs]
  | cons s w ih =>
    unfold invs at *
    simp only [List.map_reverse] at ih
    simp [ih]

theorem symmetricBand (central : ∀ x ∈ J, Commute x h) (w : List G)
    (good : PosWord h w) (ok : ∀ x ∈ w, x ∈ J) (hn : w ≠ []) :
    ∃ A B : Finset G, Band J h (w.length + w.length) A B ∧
      Twice A B w.prod ∧ Twice A B (h ^ (w.length + w.length) * w.prod⁻¹) := by
  obtain ⟨A, B, a, p, _⟩ := wordBand central w good ok hn
  obtain ⟨C, D, b, _, q⟩ := wordBand central w.reverse (fun x hx => good x (List.mem_reverse.mp hx))
    (fun x hx => ok x (List.mem_reverse.mp hx)) (by simpa using hn)
  rw [List.length_reverse] at b q
  rw [invs_rev] at q
  refine ⟨C * A, B * D, b.join a central, by simpa using p.wrap b.one.1 b.one.2, ?_⟩
  obtain ⟨l, hl, r, hr, lr⟩ := a.hit w.length le_rfl
  obtain ⟨s, hs, t, ht, u, hu, v, hv, st, uv, ne⟩ := q
  refine ⟨_, mul_mem_mul hs hl, _, mul_mem_mul hr ht, _, mul_mem_mul hu hl, _,
    mul_mem_mul hr hv, ?_, ?_, fun z => ne (mul_right_cancel z)⟩
  · rw [mul_assoc, ← mul_assoc l, lr, ← mul_assoc, ((central _ (b.left _ hs)).pow_right _).eq,
      mul_assoc, st, ← mul_assoc, ← pow_add]
  rw [mul_assoc, ← mul_assoc l, lr, ← mul_assoc, ((central _ (b.left _ hu)).pow_right _).eq,
    mul_assoc, uv, ← mul_assoc, ← pow_add]

theorem closed (central : ∀ x : G, Commute x h) (w : List G)
    (good : PosWord h w) (hn : w ≠ []) (e : w.prod = 1) : ¬ UniqueProds G := by
  obtain ⟨A, B, a, p, q⟩ := symmetricBand (J := ⊤) (fun x _ => central x) w good
    (fun _ _ => Subgroup.mem_top _) hn
  rw [e] at p q
  rw [inv_one, mul_one] at q
  let n := w.length + w.length
  let P := (range (n + 1)).image fun i => h ^ i
  have hp (i : ℕ) (hi : i ≤ n) : h ^ i ∈ P := mem_image_of_mem _ (mem_range.mpr (by omega))
  apply failure (A := P * A) (B := B) ⟨_, mul_mem_mul (hp 0 (by omega)) a.one.1⟩ ⟨_, a.one.2⟩
  intro x hx y hy
  obtain ⟨t, ht, u, hu, rfl⟩ := mem_mul.mp hx
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
  have hil : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [mul_assoc]
  rcases a.guard _ hu _ hy with d | ⟨k, hk, g⟩
  · exact d.pre (hp i hil)
  rw [g, ← pow_add]
  by_cases m : i + k ≤ n
  · simpa using p.pre (hp (i + k) m)
  have hkn : k ≤ n := hk
  change Twice A B (h ^ n) at q
  have o := q.pre (hp (i + k - n) (by omega))
  rwa [← pow_add, Nat.sub_add_cancel (by omega : n ≤ i + k)] at o

end

end Geo
