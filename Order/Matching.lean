module

public import Mathlib

/-! Matchings in a table of finite sets of vectors. Rows label output
colours, columns label right factors. The left factors are encoded by
the entries. A repeated output in different columns survives adding
the same vector to all the right factors. -/

@[expose] public section

namespace Odd
open Finset
noncomputable section

variable {H I V : Type} [Fintype H] [DecidableEq H] [AddCommGroup V]

/-- A permutation of columns and a choice of entry in each row. -/
abbrev Minor (H I : Type) := (Equiv.Perm H) × (H → I)

/-- Sum along a labelled permutation, omitting row `r`. -/
def minor (W : H → H → I → V) (r : H) (m : Minor H I) : V :=
  ∑ i ∈ univ.erase r, W i (m.1 i) (m.2 i)

/-- Two columns can attain equal entries after a shift, or each
unpaired entry can be improved by a definite amount. -/
def Paired (f g : I → V) (v : V) (L : V →+ ℤ) (b : ℤ) : Prop :=
  (∀ i, (∃ j, g j = f i + v) ∨ (∃ j, L (f i) + b ≤ L (f j))) ∧
  (∀ j, (∃ i, g j = f i + v) ∨ (∃ i, L (g j) + b ≤ L (g i)))

/-- A vector realised in two different columns. -/
def Double {J : Type} (W : H → H → I → V) (s : J → H) (z : J → V) (k : H) (u : V) : Prop :=
  ∃ (m n : J) (i j : I), s m ≠ s n ∧
    W k (s m) i + z m = u ∧ W k (s n) j + z n = u

omit [Fintype H] [DecidableEq H] in
theorem Double.transfer {J K : Type} {W : H → H → I → V} {s : J → H} {z : J → V}
    {a : K → H} {c : K → V} {k : H} {u : V}
    (h : Double W s z k u) (f : J → K) (v : V)
    (hf : ∀ j, a (f j) = s j) (hg : ∀ j, c (f j) = z j + v) :
    Double W a c k (u + v) := by
  obtain ⟨m, n, i, j, ne, x, y⟩ := h
  exact ⟨f m, f n, i, j, by rwa [hf, hf], by rw [hf, hg, ← add_assoc, x],
    by rw [hf, hg, ← add_assoc, y]⟩

/-- Exchange the columns of two rows and replace the label at the second row. -/
def swapMinor (r l : H) (m : Minor H I) (j : I) : Minor H I :=
  ((Equiv.swap r l).trans m.1, Function.update m.2 l j)

theorem swap_eq (W : H → H → I → V) (r l : H) (ne : l ≠ r) (m : Minor H I) (j : I) :
    minor W r (swapMinor r l m j) + W l (m.1 l) (m.2 l) =
    minor W r m + W l (m.1 r) j := by
  have hl : l ∈ (univ : Finset H).erase r := mem_erase.mpr ⟨ne, mem_univ _⟩
  unfold minor
  rw [← sum_erase_add _ _ hl, ← sum_erase_add _ (fun i => W i (m.1 i) (m.2 i)) hl]
  have eq : ∀ i ∈ (univ.erase r).erase l,
      W i ((swapMinor r l m j).1 i) ((swapMinor r l m j).2 i) = W i (m.1 i) (m.2 i) := by
    intro i hi
    obtain ⟨u, h⟩ := mem_erase.mp hi
    simp [swapMinor, Equiv.swap_apply_of_ne_of_ne (mem_erase.mp h).1 u, u]
  rw [sum_congr rfl eq]
  simp only [swapMinor, Equiv.trans_apply, Equiv.swap_apply_right, Function.update_self]
  abel

theorem exchange (W : H → H → I → V) {r l k : H} (ne : l ≠ r)
    (m : Minor H I) (i j t : I)
    (eq : W k (m.1 r) i + W l (m.1 l) (m.2 l) =
          W k (m.1 l) t + W l (m.1 r) j) :
    Double W (fun p : Minor H I => p.1 r) (minor W r) k
      (W k (m.1 r) i + minor W r m) := by
  refine ⟨m, swapMinor r l m j, i, t, ?_, rfl, ?_⟩
  · simpa [swapMinor] using m.1.injective.ne ne.symm
  simp only [swapMinor, Equiv.trans_apply, Equiv.swap_apply_left]
  change W k (m.1 l) t + minor W r (swapMinor r l m j) = _
  apply add_right_cancel (b := W l (m.1 l) (m.2 l))
  rw [add_assoc, swap_eq W r l ne m j, add_comm (minor W r m) (W l (m.1 r) j), ← add_assoc, ← eq]
  abel

theorem improve [Fintype I] (f g : I → V) (v : V) (L : V →+ ℤ) (b : ℤ)
    (h : ∀ i, (∃ j, g j = f i + v) ∨ (∃ j, L (f i) + b ≤ L (f j)))
    (pos : 0 < b) (i : I) :
    ∃ t j, g j = f t + v ∧ (t = i ∨ L (f i) + b ≤ L (f t)) := by
  rcases h i with ⟨j, hj⟩|⟨l, hl⟩
  · exact ⟨i, j, hj, .inl rfl⟩
  obtain ⟨t, _, ht⟩ := (univ : Finset I).exists_max_image (fun i => L (f i)) ⟨i, mem_univ i⟩
  rcases h t with ⟨j, hj⟩|⟨j, hj⟩
  · exact ⟨t, j, hj, .inr (hl.trans (ht _ (mem_univ l)))⟩
  exact False.elim ((lt_add_of_pos_right _ pos).not_ge (hj.trans (ht _ (mem_univ j))))

theorem Paired.flip {f g : I → V} {v : V} {L : V →+ ℤ} {b : ℤ}
    (h : Paired f g v L b) : Paired g f (-v) L b := by
  have iff (i j) : g j = f i + v ↔ f i = g j + -v := by
    rw [← sub_eq_add_neg, eq_sub_iff_add_eq, eq_comm]
  exact ⟨fun j => (h.2 j).imp (fun ⟨i, hi⟩ => ⟨i, (iff i j).mp hi⟩) id,
    fun i => (h.1 i).imp (fun ⟨j, hj⟩ => ⟨j, (iff i j).mp hj⟩) id⟩

/-- When rows r and l agree up to translation at their upper ends,
the cofactors deleting r give a right factor for every output colour. -/
theorem rows [Fintype I] (W : H → H → I → V) {r l : H} (ne : l ≠ r)
    {v : V} {L : V →+ ℤ} {b : ℤ} (pos : 0 < b)
    (pair : ∀ s, Paired (W r s) (W l s) v L b)
    (k : H) (m : Minor H I) (i : I) :
    ∃ u, Double W (fun p : Minor H I => p.1 r) (minor W r) k u ∧
      (u = W k (m.1 r) i + minor W r m ∨
        L (W k (m.1 r) i + minor W r m) + b ≤ L u) := by
  by_cases e : k = r
  · subst k
    obtain ⟨i', j, hj, hi⟩ := improve _ _ _ _ _ (pair (m.1 r)).1 pos i
    obtain ⟨a, t, ht, ha⟩ := improve _ _ _ _ _ (pair (m.1 l)).flip.1 pos (m.2 l)
    let n : Minor H I := (m.1, Function.update m.2 l a)
    have up : minor W r n + W l (m.1 l) (m.2 l) = minor W r m + W l (m.1 l) a := by
      have hl : l ∈ (univ : Finset H).erase r := mem_erase.mpr ⟨ne, mem_univ _⟩
      unfold minor
      rw [← sum_erase_add _ _ hl, ← sum_erase_add _ (fun h => W h (m.1 h) (m.2 h)) hl]
      have eq : ∀ h ∈ (univ.erase r).erase l,
          W h (n.1 h) (n.2 h) = W h (m.1 h) (m.2 h) := by
        intro h hh
        simp [n, (mem_erase.mp hh).1]
      rw [sum_congr rfl eq]
      simp only [n, Function.update_self]
      abel
    refine ⟨_, exchange W ne n i' j t ?_, ?_⟩
    · change W r (m.1 r) i' + W l (m.1 l) (Function.update m.2 l a l) = _
      simp only [n, Function.update_self, hj, ht]
      abel
    change _ = _ ∨ _ ≤ L (W r (m.1 r) i' + minor W r n)
    have hu := congrArg L up
    simp only [map_add] at hu ⊢
    rcases hi with hi | hi <;> rcases ha with ha | ha
    · left
      rw [ha] at up
      rw [add_right_cancel up, hi]
    · right; rw [hi]; omega
    · right; rw [ha] at hu; omega
    · right; omega
  exact ⟨_, exchange W e m i i (m.2 k) (add_comm ..), .inl rfl⟩

omit [Fintype H] [DecidableEq H] in
theorem columns [Fintype I] (W : H → H → I → V) {s t : H} (ne : s ≠ t)
    {v : V} {L : V →+ ℤ} {b : ℤ} (pos : 0 < b)
    (pair : ∀ k, Paired (W k s) (W k t) v L b)
    (k : H) (m : Bool) (i : I) :
    ∃ u, Double W (fun p : Bool => if p then t else s)
      (fun p : Bool => if p then -v else 0) k u ∧
      (u = W k (if m then t else s) i + (if m then -v else 0) ∨
        L (W k (if m then t else s) i + (if m then -v else 0)) + b ≤ L u) := by
  cases m
  · obtain ⟨a, j, hj, ha⟩ := improve _ _ _ _ _ (pair k).1 pos i
    refine ⟨W k s a, ⟨false, true, a, j, ne, add_zero _, by simp [hj]⟩, ?_⟩
    simpa using ha.imp (fun e => congrArg (W k s) e) id
  · obtain ⟨a, j, hj, ha⟩ := improve _ _ _ _ _ (pair k).flip.1 pos i
    refine ⟨W k t a + -v, ⟨false, true, j, a, ne, by simp [hj], rfl⟩, ?_⟩
    rcases ha with rfl | h
    · exact .inl rfl
    right
    simp only [↓reduceIte, map_add, map_neg]
    omega

end

end Odd
