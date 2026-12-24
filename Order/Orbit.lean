module

public import Order.Strips

@[expose] public section

namespace Odd
noncomputable section
open Finset

variable {H V C : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [AddCommGroup C]
  (F : Frame H V C)

/-- Vectors whose entire orbit is bounded by a uniform multiple of `M` in every direction. -/
def small (M : (V →+ ℤ) → ℤ) : AddSubgroup V where
  carrier := {v | ∃ n : ℕ, ∀ L : V →+ ℤ, ∀ k : H, |L (F.R k v)| ≤ n * M L}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨m, h⟩ ⟨n, g⟩
    refine ⟨m + n, fun L k => ?_⟩
    rw [map_add, map_add, Nat.cast_add, add_mul]
    exact (abs_add_le ..).trans (add_le_add (h L k) (g L k))
  neg_mem' := by
    rintro x ⟨m, h⟩
    exact ⟨m, fun L k => by rw [map_neg, map_neg, abs_neg]; exact h L k⟩

variable {F} {M : (V →+ ℤ) → ℤ}
omit [Fintype H] in
theorem small_rotate {v} (hv : v ∈ small F M) (s : H) : F.R s v ∈ small F M := by
  obtain ⟨n, hn⟩ := hv
  exact ⟨n, fun L k => by rw [← F.rot]; exact hn L _⟩

omit [Fintype H] in
theorem small_div {v : V} {q : ℕ} (pos : 0 < q) (hv : q • v ∈ small F M) :
    v ∈ small F M := by
  obtain ⟨n, hn⟩ := hv
  refine ⟨n, fun L k => ?_⟩
  have p := hn L k
  rw [map_nsmul, map_nsmul, nsmul_eq_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg q)] at p
  exact (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast pos)).trans p

variable (F)

/-- The maximum of a functional over the two orbits. -/
def summit (x y : V) (L : V →+ ℤ) : ℤ :=
  univ.sup' univ_nonempty (fun i : H ⊕ H => Sum.elim (fun k => L (F.R k x))
    (fun k => L (F.R k y)) i)

theorem small_diff (M : (V →+ ℤ) → ℤ) (c : V) (d : H)
    (hi : ∀ (L : V →+ ℤ) k, L (F.R k (c - F.R d c)) ≤ M L) :
    c - F.R d c ∈ small F M := by
  classical
  let q := Fintype.card H
  refine ⟨q, fun L k => ?_⟩
  let f (s : H) := L (F.R s (c - F.R d c))
  have z : ∑ s, f s = 0 := by
    have e := Equiv.sum_comp (Equiv.addRight d) (fun h => L (F.R h c))
    simp only [f, map_sub, ← F.rot, sum_sub_distrib]
    exact sub_eq_zero.mpr e.symm
  have ub (A : Finset H) : ∑ s ∈ A, f s ≤ A.card * M L := by
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum (s := A) fun i _ => hi L i
  have pos : (1 : ℤ) ≤ q := by exact_mod_cast (Fintype.card_pos (α := H))
  have nonneg : 0 ≤ M L := by
    have a := ub univ
    rw [z, card_univ] at a
    change 0 ≤ (q : ℤ) * M L at a
    nlinarith
  have low := (ub (univ.erase k)).trans
    (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (card_le_univ _)) nonneg)
  have eq := (sum_erase_add univ f (mem_univ k)).trans z
  change |f k| ≤ (q : ℤ) * M L
  exact abs_le.mpr ⟨by unfold q; linarith, (hi L k).trans (le_mul_of_one_le_left nonneg pos)⟩

theorem small_average (M : (V →+ ℤ) → ℤ) (c : V)
    (z : ∑ s, F.R s c = 0) (paths : ∀ s, c - F.R s c ∈ small F M) :
    c ∈ small F M := by
  have e := (small F M).sum_mem (t := univ) (fun s _ => paths s)
  rw [sum_sub_distrib, z, sub_zero, sum_const, card_univ] at e
  exact small_div Fintype.card_pos e

/-- Rotor obtained from the displacement of a vector of grade zero. -/
def drift {m : ℕ} (d : H) (ne : d ≠ 0) (period : (m + 1) • d = 0)
    (c : V) (hc : F.grade c = 0) (v : V) : Rotor F m where
  d := d
  ne := ne
  period := period
  x := c - F.R d c
  v := v
  base := c
  zero := by rw [map_sub, hc, F.rotate_zero hc, sub_self]
  base_zero := hc
  scale := 0
  delta := by simp

variable {F}

/-- Construct the directional bound from the spanning condition. -/
def controlOfSpan {m : ℕ} (D E : Rotor F m)
    (span : ∀ v, v ∈ small F (summit F D.x E.x)) : Control D E where
  size := summit F D.x E.x
  pos := by
    intro L ne
    by_contra! bad
    apply ne
    apply AddMonoidHom.ext
    intro v
    obtain ⟨n, h⟩ := span v
    have e := h L 0
    rw [F.id] at e
    exact abs_nonpos_iff.mp (e.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) bad))
  peak := by
    intro L
    obtain ⟨i, _, e⟩ := exists_mem_eq_sup' univ_nonempty (fun i : H ⊕ H =>
      Sum.elim (fun k => L (F.R k D.x)) (fun k => L (F.R k E.x)) i)
    cases i with
    | inl k => exact .inl ⟨k, e.le⟩
    | inr k => exact .inr ⟨k, e.le⟩
  bound := by
    intro v
    obtain ⟨n, h⟩ := span v
    refine ⟨n, fun L _ => ?_⟩
    have e := h L 0
    rw [F.id] at e
    exact (le_abs_self _).trans e

end

end Odd
