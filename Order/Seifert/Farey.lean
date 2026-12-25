module

public import Order.Seifert.RootOrder

@[expose] public section

namespace Seifert
variable {G : Type*} [Group G] {h P Q H K a b' c : G} {b f : ℕ}

lemma Central.pow (hc : Central h) (i : ℕ) : Central (h ^ i) := fun _ => (hc _).pow_left i
lemma Central.mul (hc : Central h) (ac : Central a) : Central (h * a) :=
  fun _ => (hc _).mul_left (ac _)
lemma Central.inv (hc : Central h) : Central h⁻¹ := fun _ => (hc _).inv_left
lemma Reach.cl (p : Reach h (a * b') (a * c)) : Reach h b' c := by
  simpa using p.left a⁻¹
lemma Reach.cr (p : Reach h (b' * a) (c * a)) (hc : Central h) : Reach h b' c := by
  simpa using p.right hc a⁻¹

/-- Adjacent Farey denominators. H and K will be central powers of opposite signs. -/
structure Bounds (h P Q H K : G) (b f : ℕ) : Prop where
  hc : Central h
  ch : Central H
  ck : Central K
  w : Reach h 1 (Q * P)
  ph : Reach h (P ^ f) H
  qk : Reach h (Q ^ b) K
  bf : 1 < b
  ff : 1 < f
  cop : ∀ i j : ℕ, i < b → j < f → i * f = j * b → i = 0 ∧ j = 0

def tailTerm (P Q : G) (u v : ℕ) := if v ≤ u then Q ^ (u - v) else P ^ (v - u)

namespace Bounds
variable (B : Bounds h P Q H K b f)
include B

lemma capP (l : ℕ) (hl : l < f) :
    Reach h ((Q * P) * P ^ l) (H * Q ^ (f - l)) := by
  have le : Reach h P⁻¹ Q := by simpa using B.w.right B.hc P⁻¹
  obtain ⟨k, hk⟩ : ∃ k : ℕ, f = l + 1 + k := ⟨f - l - 1, by omega⟩
  have step := (B.ph.mul B.hc (le.pow B.hc k)).left Q
  rw [hk, pow_add, inv_pow, mul_inv_cancel_right, ← mul_assoc, ←(B.ch Q).eq,
      mul_assoc H, ← pow_succ'] at step
  rw [mul_assoc, ← pow_succ', show f - l = k + 1 by omega]
  exact step

lemma capQ (l : ℕ) (hl : l < b) :
    Reach h (Q ^ l * (Q * P)) (K * P ^ (b - l)) := by
  have le : Reach h Q⁻¹ P := by simpa using B.w.left Q⁻¹
  obtain ⟨k, hk⟩ : ∃ k : ℕ, b = k + (l + 1) := ⟨b - l - 1, by omega⟩
  have step := ((le.pow B.hc k).mul B.hc B.qk).right B.hc P
  rw [hk, pow_add, inv_pow, inv_mul_cancel_left, ← (B.ck (P ^ k)).eq,
    mul_assoc K, ← pow_succ] at step
  rw [← mul_assoc, ← pow_succ, show b - l = k + 1 by omega]
  exact step

lemma moreP (u v : ℕ) (lt : v < u + f) :
    Reach h (Q * P * tailTerm P Q u v) (H * tailTerm P Q (u + f) v) := by
  simp only [tailTerm, ite_eq_left lt.le]
  by_cases e : v ≤ u
  · rw [ite_eq_left e, show u + f - v = f + (u - v) by omega, pow_add, ← mul_assoc H]
    simpa using (B.capP 0 (by have := B.ff; omega)).right B.hc (Q ^ (u - v))
  · rw [ite_eq_right e, show u + f - v = f - (v - u) by omega]
    exact B.capP _ (by omega)

lemma moreQ (u v : ℕ) (lt : u < v + b) :
    Reach h (tailTerm P Q u v * (Q * P)) (K * tailTerm P Q u (v + b)) := by
  simp only [tailTerm, ite_eq_right (not_le.mpr lt)]
  by_cases e : v ≤ u
  · rw [ite_eq_left e, show v + b - u = b - (u - v) by omega]
    exact B.capQ _ (by omega)
  · rw [ite_eq_right e, show v + b - u = (v - u) + b by omega, pow_add, ← mul_assoc K,
        (B.ck (P ^ (v - u))).eq, mul_assoc]
    simpa using (B.capQ 0 (by have := B.bf; omega)).left (P ^ (v - u))

/-- Work in the open rectangle. The sign of i*f-j*b chooses the previous position
and determines on which side to adjoin Q * P. -/
theorem bound (i j : ℕ) (hi : i < b) (hj : j < f) :
    Reach h ((Q * P) ^ (i + j)) (H ^ i * K ^ j * tailTerm P Q (i * f) (j * b)) := by
  rcases lt_trichotomy (i * f) (j * b) with lt|e|lt
  · cases j with
    | zero => simp at lt
    | succ j =>
      rw [Nat.succ_mul] at lt ⊢
      have prev := (bound i j hi (by omega)).right B.hc (Q * P)
      rw [mul_assoc (H ^ i * K ^ j)] at prev
      have step := prev.trans ((B.moreQ _ _ lt).left (H ^ i * K ^ j))
      rw [← mul_assoc (H ^ i * K ^ j), mul_assoc (H ^ i), ← pow_succ K] at step
      rw [Nat.add_succ, pow_succ]
      exact step
  · obtain ⟨rfl, rfl⟩ := B.cop i j hi hj e
    simpa [tailTerm] using Reach.refl h 1
  · cases i with
    | zero => simp at lt
    | succ i =>
      rw [Nat.succ_mul] at lt ⊢
      have prev := (bound i j (by omega) hj).left (Q * P)
      rw [← mul_assoc, ←((B.ch.pow i |>.mul (B.ck.pow j)) _).eq, mul_assoc (H ^ i * K ^ j)] at prev
      have step := prev.trans ((B.moreP _ _ lt).left (H ^ i * K ^ j))
      rw [← mul_assoc (H ^ i * K ^ j), mul_assoc (H ^ i), ←(B.ch (K ^ j)).eq, ← mul_assoc (H ^ i),
          ← pow_succ] at step
      rw [Nat.succ_add, pow_succ']
      exact step
termination_by i + j
decreasing_by all_goals omega

lemma middle (wbig : Reach h (H ^ b * K ^ f) ((Q * P) ^ (b + f))) :
    Reach h (H * K) (Q * P * tailTerm P Q b f * (Q * P)) := by
  have bf := B.bf
  have ff := B.ff
  let i := b - 1
  let j := f - 1
  have ib : i + 1 = b := by unfold i; omega
  have jf : j + 1 = f := by unfold j; omega
  have e : i * f + f = j * b + b := by
    rw [← Nat.succ_mul, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.succ_eq_add_one,
      ib, jf, Nat.mul_comm]
  have t : tailTerm P Q (i * f) (j * b) = tailTerm P Q b f := by
    unfold tailTerm
    simp only [show j * b ≤ i * f ↔ f ≤ b by omega, show i * f - j * b = b - f by omega,
        show j * b - i * f = f - b by omega]
  have prev := ((B.bound i j (by omega) (by omega)).left (Q * P)).right B.hc (Q * P)
  have ce := (B.ch.pow i).mul (B.ck.pow j)
  rw [t, ← pow_succ' (Q * P), ← pow_succ (Q * P),
      show i + j + 1 + 1 = b + f by omega, ← mul_assoc (Q * P) (H ^ i * K ^ j),
      ←(ce _).eq, mul_assoc (H ^ i * K ^ j), mul_assoc (H ^ i * K ^ j)] at prev
  have z := wbig.trans prev
  have c : H ^ b * K ^ f = H ^ i * K ^ j * (H * K) := by
    rw [← ib, ← jf, pow_succ H, pow_succ K, ← mul_assoc, mul_assoc (H ^ i) H,
        (B.ch (K ^ j)).eq, ← mul_assoc, ← mul_assoc]
  rw [c] at z
  exact z.cl

lemma shorter {n : ℕ} (hn : 2 ≤ n)
    (e : Reach h (P ^ n * (Q * P)⁻¹ * Q ^ n) (Q * P)) : Reach h (P * Q) (Q * P) := by
  have pos : Reach h 1 (P * Q) := by
    simpa [mul_assoc] using ((B.w.left P).right B.hc P⁻¹)
  have inc (m : ℕ) : Reach h (P ^ m * Q ^ m) (P ^ (m + 1) * Q ^ (m + 1)) := by
    rw [pow_succ P, pow_succ' Q]
    simpa [mul_assoc] using ((pos.left (P ^ m)).right B.hc (Q ^ m))
  have grow (m : ℕ) : Reach h (P * Q) (P ^ (m + 1) * Q ^ (m + 1)) := by
    induction m with
    | zero => simpa using Reach.refl h (P * Q)
    | succ m ih => exact ih.trans (inc _)
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 + 1 := ⟨n - 2, by omega⟩
  rw [pow_succ P (m + 1), pow_succ' Q (m + 1), mul_inv_rev, ← mul_assoc _ P⁻¹ Q⁻¹,
      mul_inv_cancel_right, mul_assoc, inv_mul_cancel_left] at e
  exact (grow _).trans e

theorem compare (wbig : Reach h (H ^ b * K ^ f) ((Q * P) ^ (b + f))) :
    Reach h (P * Q) (Q * P) := by
  have mid := B.middle wbig
  unfold tailTerm at mid
  by_cases le : f ≤ b
  · rw [ite_eq_left le] at mid
    have z := (mid.right B.hc ((Q * P)⁻¹ * Q ^ f))
    rw [mul_assoc H, (B.ck _).eq, ← mul_assoc H, ← mul_assoc H, ← mul_assoc _ (Q * P)⁻¹,
        mul_inv_cancel_right, mul_assoc (Q * P) (Q ^ (b - f)), ← pow_add,
        Nat.sub_add_cancel le] at z
    have u := (z.trans (B.qk.left (Q * P))).cr B.hc
    exact B.shorter B.ff (((B.ph.right B.hc _).right B.hc _).trans u)
  · rw [ite_eq_right le] at mid
    have z := mid.left (P ^ b * (Q * P)⁻¹)
    rw [← mul_assoc _ H, ←(B.ch _).eq, mul_assoc H,
        ← mul_assoc _ (Q * P * P ^ (f - b)) (Q * P), ← mul_assoc _ (Q * P) (P ^ (f - b)),
          inv_mul_cancel_right,
        ← pow_add, Nat.add_sub_of_le (by omega : b ≤ f)] at z
    have u := (z.trans (B.ph.right B.hc (Q * P))).cl
    exact B.shorter B.bf ((B.qk.left _).trans u)

end Bounds

/-- A weak commutation inequality closes up because conjugation by Q is periodic. -/
lemma cycle (hc : Central h) (hn : h ≠ 1) (up : UniqueProds G)
    {n : ℕ} (np : 0 < n) (qc : Central (Q ^ n)) (e : Reach h (P * Q) (Q * P)) :
    P * Q = Q * P := by
  have walk (k : ℕ) : Reach h (P * Q ^ k) (Q ^ k * P) := by
    induction k with
    | zero => simpa using Reach.refl h P
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, mul_assoc (Q ^ k)]
      exact ((ih.right hc Q).trans (by rw [mul_assoc]; exact e.left _))
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have r := (walk m).right hc Q
  rw [mul_assoc, ← pow_succ, ←(qc P).eq, pow_succ, mul_assoc, mul_assoc] at r
  exact e.antisymm hc hn up r.cl

end Seifert
