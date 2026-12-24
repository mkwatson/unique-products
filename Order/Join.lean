module

public import Order.Strips

@[expose] public section

namespace Odd
noncomputable section
open Finset

variable {rlen : ℕ} {H V C : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]
  [AddCommGroup V] [AddCommGroup C] {F : Frame H V C}

/-- An index for a matching minor or for one of the two extra columns. -/
abbrev Ticket (H : Type) (rlen : ℕ) := (H × Minor H (CardIndex rlen)) ⊕ (H × Bool)

/-- The column selected by a ticket. -/
def col (e : H) : Ticket H rlen → H
  | .inl (r, p) => p.1 r
  | .inr (s, b) => if b then s + e else s

/-- Translation attached to a ticket before the final displacement. -/
def offset (D E : Rotor F rlen) (N : ℕ) : Ticket H rlen → V
  | .inl (r, p) => minor (W D E N) r p + F.rep r
  | .inr (s, b) => (if b then -F.R s E.v else 0) + F.rep s

/-- Direction of the final displacement for the given ticket. -/
def focus (D E : Rotor F rlen) : Ticket H rlen → V
  | .inl (r, _) => F.R r D.x
  | .inr (s, _) => F.R s E.x

/-- Add `M` copies of the focus vector to the offset. -/
def shift (D E : Rotor F rlen) (N M : ℕ) (j : Ticket H rlen) :=
  offset D E N j + M • focus D E j

variable (D E : Rotor F rlen)

theorem shift_grade (hd : F.grade D.v = F.mark D.d) (he : F.grade E.v = -F.mark E.d)
    (N M : ℕ) (j : Ticket H rlen) :
    F.grade (shift D E N M j) = F.mark (col E.d j) := by
  have z : F.grade (focus D E j) = 0 := by
    rcases j with ⟨r, p⟩|⟨s, b⟩ <;> simp only [focus, F.rotate_zero D.zero, F.rotate_zero E.zero]
  rw [shift, map_add, map_nsmul, z, smul_zero, add_zero]
  rcases j with ⟨r, p⟩|⟨s, b⟩
  · rw [offset, map_add, F.lift, minor, map_sum]
    simp only [W_grade D E hd he, sum_sub_distrib, col]
    have a := sum_erase_add univ (fun i => F.mark i) (mem_univ r)
    have b := sum_erase_add univ (fun i => F.mark (p.1 i)) (mem_univ r)
    rw [Equiv.sum_comp p.1 F.mark] at b
    have e := a.trans b.symm
    apply add_left_cancel (a := ∑ i ∈ univ.erase r, F.mark (p.1 i))
    rw [← e]
    abel
  · cases b <;> simp [offset, col, F.advance_neg he, F.lift, add_comm]

/-- A double representation at the chosen entry or at least `b` higher under `L`. -/
def hit {J : Type} (A : H → H → CardIndex rlen → V) (s : J → H) (z : J → V)
    (L : V →+ ℤ) (b : ℤ) (k : H) (j : J) (i : CardIndex rlen) :=
  ∃ u, Double A s z k u ∧ (u = A k (s j) i + z j ∨ L (A k (s j) i + z j) + b ≤ L u)

omit [AddCommGroup H] [Fintype H] [DecidableEq H] in
theorem hit.transfer {J K : Type} {A : H → H → CardIndex rlen → V} {s : J → H} {z : J → V}
    {a : K → H} {c : K → V} {k : H} {j : J} {i : CardIndex rlen} {L : V →+ ℤ} {b : ℤ}
    (h : hit A s z L b k j i) (f : J → K) (v : V)
    (hf : ∀ p, a (f p) = s p) (hg : ∀ p, c (f p) = z p + v) :
    hit A a c L b k (f j) i := by
  obtain ⟨u, d, e⟩ := h
  refine ⟨u + v, d.transfer f v hf hg, ?_⟩
  rw [hf, hg, ← add_assoc]
  rcases e with rfl | e
  · exact .inl rfl
  right
  rw [map_add L (A _ _ _ + _), map_add L u]
  omega

theorem local_hit {N M : ℕ} {L : V →+ ℤ} {b : ℤ} (pos : 0 < b)
    (co : ∀ k s i j, L (core D E k s i - core D E k s j) ≤ N * b)
    (k : H) (j : Ticket H rlen) (i : CardIndex rlen)
    (active : b ≤ 2 * L (focus D E j)) :
    hit (W D E (2 * N + 2)) (col E.d) (shift D E (2 * N + 2) M) L b k j i := by
  rcases j with ⟨r, p⟩|⟨s, m⟩
  · have ne : r + D.d ≠ r := by simpa using D.ne
    have h := rows (W D E (2 * N + 2)) ne pos (row_pair co pos (k := r) active) k p i
    exact hit.transfer h (a := col E.d) (c := shift D E (2 * N + 2) M)
      (fun q => .inl (r, q)) (F.rep r + M • F.R r D.x) (fun _ => rfl)
      (fun q => by simp only [shift, offset, focus, add_assoc])
  · have ne : s ≠ s + E.d := by simpa using E.ne
    have h := columns (W D E (2 * N + 2)) ne pos (col_pair co pos (s := s) active) k m i
    exact hit.transfer h (a := col E.d) (c := shift D E (2 * N + 2) M)
      (fun q => .inr (s, q)) (F.rep s + M • F.R s E.x) (fun _ => rfl)
      (fun q => by simp only [shift, offset, focus, add_assoc])

theorem joined (c : Control D E) :
    ∃ N M : ℕ, ∀ L : V →+ ℤ, L ≠ 0 → ∀ k j i,
      hit (W D E N) (col E.d) (shift D E N M) L (c.size L) k j i := by
  classical
  obtain ⟨n, hn⟩ := c.uniform (fun p : H × H × CardIndex rlen × CardIndex rlen =>
    core D E p.1 p.2.1 p.2.2.1 - core D E p.1 p.2.1 p.2.2.2)
  let N := 2 * n + 2
  let out (k : H) (j : Ticket H rlen) (i : CardIndex rlen) :=
    W D E N k (col E.d j) i + offset D E N j
  obtain ⟨m, hm⟩ := c.uniform (fun p : H × Ticket H rlen × Ticket H rlen × CardIndex rlen =>
    out p.1 p.2.1 p.2.2.2 - out p.1 p.2.2.1 p.2.2.2)
  let M := 2 * m + 2
  refine ⟨N, M, fun L h k j i => ?_⟩
  have hc : ∀ r s a b, L (core D E r s a - core D E r s b) ≤ n * c.size L :=
    fun r s a b => hn L h (r, s, a, b)
  by_cases act : c.size L ≤ 2 * L (focus D E j)
  · exact local_hit D E (M := M) (c.pos L h) hc k j i act
  obtain ⟨p, hp⟩ : ∃ p : Ticket H rlen, c.size L ≤ L (focus D E p) := by
    rcases c.peak L with ⟨r, hr⟩|⟨s, hs⟩
    · exact ⟨.inl (r, Equiv.refl _, fun _ => default), hr⟩
    · exact ⟨.inr (s, false), hs⟩
  have pos := c.pos L h
  obtain ⟨u, hu, e⟩ := local_hit D E (M := M) pos hc k p i (by omega)
  have diff : L (out k j i - out k p i) ≤ m * c.size L := hm L h (k, j, p, i)
  have le : c.size L ≤ 2 * L (focus D E p - focus D E j) := by rw [map_sub]; omega
  have up := gain (x := focus D E j) diff le pos
  rw [add_comm (focus D E j), sub_add_cancel] at up
  refine ⟨u, hu, .inr ?_⟩
  rw [shift, ← add_assoc]
  apply up.trans
  change L (out k p i + M • focus D E p) ≤ L u
  unfold out
  rw [add_assoc]
  rcases e with rfl | e
  · exact le_rfl
  exact (le_add_of_nonneg_right pos.le).trans e

end

end Odd
