module

public import Mathlib.Algebra.Group.UniqueProds.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Finset.Union
public import Mathlib.Tactic.Group

@[expose] public section

namespace Seifert
open Finset
open scoped Pointwise
variable {G : Type*} [Group G] {h g : G}

def Central (h : G) := ∀ x : G, Commute h x
def Root (h g : G) := ∃ n : ℕ, 0 < n ∧ g ^ n = h

lemma Root.ne (r : Root h g) (hn : h ≠ 1) : g ≠ 1 := by
  obtain ⟨n, _, e⟩ := r
  intro a
  exact hn (by rw [← e, a, one_pow])

/-- What is needed from the two products of intervals taken in opposite orders. -/
structure Layers (h : G) (S C D : Finset G) (t : G) : Prop where
  ct : Central t
  c0 : 1 ∈ C
  d0 : 1 ∈ D
  c1 : t ∈ C
  d1 : t ∈ D
  low : ∀ g, g = h ∨ g ∈ S → g ∈ D
  high : ∀ g, g = h ∨ g ∈ S → t * g⁻¹ ∈ D
  ends : ∀ {a b}, a ∈ C → b ∈ D → UniqueMul C D a b →
    (a = 1 ∧ b = 1) ∨ (a = t ∧ b = t)

private lemma trade {n i j : ℕ} (gn : g ≠ 1) (hi : i ≤ n) (hj : j ≤ n)
    (uniq : ∀ a b : ℕ, a ≤ n → b ≤ n → a + b = i + j → g ^ a = g ^ i) :
    (i = 0 ∧ j = 0) ∨ (i = n ∧ j = n) := by
  have n1 (k : ℕ) : g ^ (k + 1) ≠ g ^ k := by
    rw [pow_succ]
    exact fun e => gn (mul_left_cancel (e.trans (mul_one _).symm))
  by_cases h1 : i < n ∧ 0 < j
  · exact (n1 i (uniq (i + 1) (j - 1) (by omega) (by omega) (by omega))).elim
  by_cases h2 : 0 < i ∧ j < n
  · have e := uniq (i - 1) (j + 1) (by omega) (by omega) (by omega)
    exact (n1 (i - 1) (by rw [Nat.sub_add_cancel h2.1, e])).elim
  omega

/-- A central interval {1,h} starts the induction. Each new interval is put
on the outside of C and D, in reverse order on the two sides. -/
theorem layers (hc : Central h) (hn : h ≠ 1) (S : Finset G)
    (rs : ∀ x ∈ S, Root h x) : ∃ C D t, Layers h S C D t := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨{1, h}, {1, h}, h, hc, by simp, by simp, by simp, by simp, ?_, ?_, ?_⟩
    · simp
    · simp
    intro a b ha hb u
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with e|e <;> rcases hb with f|f <;> subst a b
    · exact .inl ⟨rfl, rfl⟩
    · exact (hn (u (a := h) (b := 1) (by simp) (by simp) (by simp)).1).elim
    · exact (hn (u (a := 1) (b := h) (by simp) (by simp) (by simp)).2).elim
    · exact .inr ⟨rfl, rfl⟩
  | @insert g S _ ih =>
    obtain ⟨C, D, t, L⟩ := ih (fun _ hx => rs _ (mem_insert_of_mem hx))
    have rg := rs g (mem_insert_self ..)
    have gn := rg.ne hn
    obtain ⟨n, np, ng⟩ := rg
    let I := (range (n + 1)).image fun i => g ^ i
    have ip (i : ℕ) (a : i ≤ n) : g ^ i ∈ I := mem_image_of_mem _ (mem_range.mpr (by omega))
    have i0 : 1 ∈ I := by simpa using ip 0 (by omega)
    have ih' : h ∈ I := ng ▸ ip n le_rfl
    have im {x : G} (ax : x ∈ I) : ∃ i : ℕ, i ≤ n ∧ g ^ i = x := by
      obtain ⟨i, ai, rfl⟩ := mem_image.mp ax
      exact ⟨_, Nat.le_of_lt_succ (mem_range.mp ai), rfl⟩
    refine ⟨I * C, D * I, h * t, fun x => (hc x).mul_left (L.ct x),
      by simpa using mul_mem_mul i0 L.c0,
      ?_, mul_mem_mul ih' L.c1, ?_, ?_, ?_, ?_⟩
    · simpa using mul_mem_mul L.d0 i0
    · rw [(hc t).eq]; exact mul_mem_mul L.d1 ih'
    · intro x hx
      simp only [mem_insert] at hx
      rcases hx with h0 | rfl | h0
      · simpa using mul_mem_mul (L.low _ (.inl h0)) i0
      · simpa using mul_mem_mul L.d0 (ip 1 np)
      · simpa using mul_mem_mul (L.low _ (.inr h0)) i0
    · intro x hx
      rw [(hc t).eq]
      simp only [mem_insert] at hx
      rcases hx with h0 | rfl | h0
      · rw [mul_assoc, (hc _).eq, ← mul_assoc]
        exact mul_mem_mul (L.high _ (.inl h0)) ih'
      · have e : h * x⁻¹ = x ^ (n - 1) := by
          rw [← ng, show x ^ n = x ^ (n - 1) * x by rw [← pow_succ, Nat.sub_add_cancel np],
            mul_inv_cancel_right]
        rw [mul_assoc, e]
        exact mul_mem_mul L.d1 (ip _ (by omega))
      · rw [mul_assoc, (hc _).eq, ← mul_assoc]
        exact mul_mem_mul (L.high _ (.inr h0)) ih'
    intro a b ha hb u
    obtain ⟨l, hl, c, hc', rfl⟩ := mem_mul.mp ha
    obtain ⟨d, hd, r, hr, rfl⟩ := mem_mul.mp hb
    obtain ⟨i, hi, rfl⟩ := im hl
    obtain ⟨j, hj, rfl⟩ := im hr
    have v : UniqueMul C D c d := by
      intro a b h₁ h₂ e
      have f := u (mul_mem_mul hl h₁) (mul_mem_mul h₂ hr)
        (by rw [mul_assoc, ← mul_assoc a, e, mul_assoc (g ^ i) c, ← mul_assoc c])
      exact ⟨mul_left_cancel f.1, mul_right_cancel f.2⟩
    have aux (z : G) (cz : Central z) (e : c = z) (f : d = z) :
        (i = 0 ∧ j = 0) ∨ (i = n ∧ j = n) := by
      subst c d
      apply trade gn hi hj
      intro k l hk hh eq
      have norm (a b : ℕ) : g ^ a * z * (z * g ^ b) = g ^ (a + b) * (z * z) := by
        rw [← mul_assoc, mul_assoc (g ^ a) z z, mul_assoc,
            ((cz _).mul_left (cz _)).eq, ← mul_assoc, pow_add]
      exact mul_right_cancel (u (mul_mem_mul (ip _ hk) hc') (mul_mem_mul hd (ip _ hh))
        (by rw [norm, norm, eq])).1
    rcases L.ends hc' hd v with ⟨e, f⟩|⟨e, f⟩ <;> subst c d
    · rcases aux 1 (fun x => Commute.one_left x) rfl rfl with ⟨rfl, rfl⟩|⟨rfl, rfl⟩
      · exact .inl (by simp)
      · rw [ng, mul_one, one_mul] at u
        have e := u (a := 1 * 1) (b := h * h) (mul_mem_mul i0 L.c0)
          (mul_mem_mul (L.low h (.inl rfl)) ih') (by simp)
        exact (hn (by simpa using e.1.symm)).elim
    · rcases aux t L.ct rfl rfl with ⟨rfl, rfl⟩|⟨rfl, rfl⟩
      · rw [pow_zero, one_mul, mul_one] at u
        have e := u (mul_mem_mul ih' L.c1) (mul_mem_mul (L.high h (.inl rfl)) i0)
          (by rw [mul_one, ← mul_assoc, mul_assoc h, (hc (t * t)).eq, mul_inv_cancel_right])
        exact (hn (mul_right_cancel (e.1.trans (one_mul t).symm))).elim
      · exact .inr (by simp [ng, (hc t).eq])

/-- The prefix vertices in a walk, allowing repetitions in the original list. -/
private lemma path (w : List G) (x : G) :
    ∃ X : Finset G, x ∈ X ∧ x * w.prod ∈ X ∧
    (∀ y ∈ X, (∃ z ∈ X, ∃ r ∈ w, z * r = y) ∨ y = x) ∧
    (∀ y ∈ X, y = x * w.prod ∨ ∃ z ∈ X, ∃ r ∈ w, y * r = z) ∧
    (w ≠ [] → (∃ z ∈ X, ∃ r ∈ w, z * r = x * w.prod) ∧ (∃ z ∈ X, ∃ r ∈ w, x * r = z)) := by
  classical
  induction w generalizing x with
  | nil => exact ⟨{x}, by simp⟩
  | cons g w ih =>
    obtain ⟨X, hg, he, hin, hout, ends⟩ := ih (x * g)
    rw [List.prod_cons, ← mul_assoc]
    refine ⟨insert x X, mem_insert_self .., mem_insert_of_mem he, ?_, ?_, ?_⟩
    · intro y hy
      rcases mem_insert.mp hy with e | hy
      · exact .inr e
      left
      rcases hin y hy with ⟨z, hz, r, hr, e⟩|e
      · exact ⟨z, mem_insert_of_mem hz, r, List.mem_cons_of_mem _ hr, e⟩
      · exact ⟨x, mem_insert_self .., g, by simp, e.symm⟩
    · intro y hy
      rcases mem_insert.mp hy with e|hy
      · subst y; exact .inr ⟨_, mem_insert_of_mem hg, g, by simp, rfl⟩
      rcases hout y hy with e|⟨z, hz, r, hr, e⟩
      · exact .inl e
      · exact .inr ⟨z, mem_insert_of_mem hz, r, List.mem_cons_of_mem _ hr, e⟩
    · intro _
      refine ⟨?_, _, mem_insert_of_mem hg, g, by simp, rfl⟩
      by_cases hw : w = []
      · exact ⟨x, mem_insert_self .., g, by simp, by simp [hw]⟩
      obtain ⟨z, hz, r, hr, e⟩ := (ends hw).1
      exact ⟨z, mem_insert_of_mem hz, r, List.mem_cons_of_mem _ hr, e⟩

theorem obstruction (hc : Central h) (hn : h ≠ 1) (w : List G)
    (rs : ∀ g ∈ w, Root h g) (nw : w ≠ []) (ew : w.prod = 1) : ¬ UniqueProds G := by
  classical
  obtain ⟨X, x0, _, hi, ho, ends⟩ := path w 1
  rw [ew, one_mul] at ho ends
  obtain ⟨C, D, t, L⟩ := layers hc hn w.toFinset (by simpa using rs)
  intro up
  obtain ⟨a, ha, b, hb, u⟩ := up.uniqueMul_of_nonempty
    (show (X * C).Nonempty from ⟨_, mul_mem_mul x0 L.c0⟩)
    (show D.Nonempty from ⟨_, L.d0⟩)
  obtain ⟨x, hx, c, hc', rfl⟩ := mem_mul.mp ha
  have v : UniqueMul C D c b := by
    intro k l hk hl e
    have f := u (mul_mem_mul hx hk) hl (by rw [mul_assoc, e, mul_assoc])
    exact ⟨mul_left_cancel f.1, f.2⟩
  rcases L.ends hc' hb v with ⟨e, f⟩|⟨e, f⟩ <;> subst c b
  · have p : ∃ y ∈ X, ∃ g ∈ w, y * g = x :=
      (hi x hx).elim id (fun e => e.symm ▸ (ends nw).1)
    obtain ⟨y, hy, g, hg, eg⟩ := p
    exact (rs g hg).ne hn (u (mul_mem_mul hy L.c0)
      (L.low g (.inr (List.mem_toFinset.mpr hg))) (by simp [eg])).2
  · have p : ∃ y ∈ X, ∃ g ∈ w, x * g = y :=
      (ho x hx).elim (fun e => e.symm ▸ (ends nw).2) id
    obtain ⟨y, hy, g, hg, eg⟩ := p
    have f := u (mul_mem_mul hy L.c1) (L.high g (.inr (List.mem_toFinset.mpr hg)))
      (by rw [← eg, ← mul_assoc, mul_assoc _ t t, mul_assoc x g,
              ←((L.ct g).mul_left (L.ct g)).eq]; group)
    exact (rs g hg).ne hn (mul_left_cancel (a := x)
      (eg.trans ((mul_right_cancel f.1).trans (mul_one x).symm)))

def Reach (h a b : G) := ∃ w : List G, (∀ g ∈ w, Root h g) ∧ a * w.prod = b

namespace Reach
variable {a b c d : G}
lemma refl (h a : G) : Reach h a a := ⟨[], by simp⟩
lemma step (r : Root h g) : Reach h 1 g := ⟨[g], by simpa⟩
lemma trans (p : Reach h a b) (q : Reach h b c) : Reach h a c := by
  obtain ⟨u, ru, eu⟩ := p
  obtain ⟨v, rv, ev⟩ := q
  refine ⟨u++v, ?_, by rw [List.prod_append, ← mul_assoc, eu, ev]⟩
  intro g hg
  exact (List.mem_append.mp hg).elim (ru g) (rv g)

lemma left (p : Reach h a b) (x : G) : Reach h (x * a) (x * b) := by
  obtain ⟨u, ru, eu⟩ := p
  exact ⟨u, ru, by rw [mul_assoc, eu]⟩

lemma right (p : Reach h a b) (hc : Central h) (x : G) : Reach h (a * x) (b * x) := by
  obtain ⟨u, ru, eu⟩ := p
  let f : G →* G := {
    toFun := fun v => x⁻¹ * v * x
    map_one' := by simp
    map_mul' := by intros; group }
  refine ⟨u.map f, ?_, ?_⟩
  · intro g hg
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hg
    obtain ⟨n, np, en⟩ := ru v hv
    refine ⟨n, np, ?_⟩
    rw [← map_pow, en]
    change x⁻¹ * h * x = h
    rw [mul_assoc, (hc x).eq, inv_mul_cancel_left]
  · rw [← map_list_prod, ← eu]
    change a * x * (x⁻¹ * u.prod * x) = _
    group

lemma mul (p : Reach h a b) (hc : Central h) (q : Reach h c d) :
    Reach h (a * c) (b * d) := (p.right hc c).trans (q.left b)

lemma inv (p : Reach h a b) (hc : Central h) : Reach h b⁻¹ a⁻¹ := by
  simpa [mul_assoc] using ((p.left a⁻¹).right hc b⁻¹)

lemma pow (p : Reach h a b) (hc : Central h) (n : ℕ) : Reach h (a ^ n) (b ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact refl ..
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hc p

lemma antisymm (p : Reach h a b) (hc : Central h) (hn : h ≠ 1) (up : UniqueProds G)
    (q : Reach h b a) : a = b := by
  classical
  obtain ⟨u, ru, eu⟩ := p
  obtain ⟨v, rv, ev⟩ := q
  by_cases hu : u = []
  · simpa [hu] using eu
  exfalso
  apply obstruction hc hn (u++v) _ (by simp [hu]) _ up
  · intro g hg
    exact (List.mem_append.mp hg).elim (ru g) (rv g)
  · apply mul_left_cancel (a := a)
    rw [List.prod_append, ← mul_assoc, eu, ev, mul_one]

end Reach
end Seifert
