module

public import Order.Manifold.Order

/-! The two branches of the weighted tree associated to neighbouring fractions. -/

@[expose] public section

namespace Geo
variable {G : Type*} [Group G] {h x y : G}

/-- A rooted weighted tree. The indices are unspent weight minus one, number
of internal edges and the sum of the vertex exponents. A graft spends m + 1
units of capacity on the parent and on the attached child. -/
inductive Stem (h : G) : G → G → ℕ → ℕ → ℤ → Prop where
  | leaf {x y : G} {n : ℕ} {e : ℤ} (p : Below h (x ^ (n + 1)) (h ^ e)) :
      Stem h x y n 0 e
  | graft {x y : G} {n m i j : ℕ} {e f : ℤ}
      (a : Stem h x y (n + m + 1) i e) (b : Stem h y x m j f) :
      Stem h x y n (i + j + 1) (e + f)

lemma rot (x y : G) (n : ℕ) : x * (y * x) ^ n = (x * y) ^ n * x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ _ n, ← mul_assoc, ih]; group

lemma turn (ch : Center h) (p : Below h 1 (x * y)) : Below h 1 (y * x) := by
  simpa [mul_assoc] using (p.left x⁻¹).right ch x

lemma inv_bound (ch : Center h) (p : Below h 1 (x * y)) (m : ℕ) :
    Below h (y ^ m)⁻¹ (x ^ m) := by
  have r : Below h y⁻¹ x := by simpa using p.right ch y⁻¹
  rw [← inv_pow]
  exact r.pow ch m

theorem Stem.bound (ch : Center h) {n i : ℕ} {e : ℤ}
    (T : Stem h x y n i e) (p : Below h 1 (x * y)) :
    Below h ((x * y) ^ i * x) (h ^ e * (x ^ n)⁻¹) := by
  induction T with
  | @leaf x y n e q =>
    simpa [pow_succ'] using q.right ch (x ^ n)⁻¹
  | @graft x y n m i j e f _ _ ih ik =>
    have t := (ih p).mul ch ((ik (turn ch p)).trans
      ((inv_bound ch p m).left (h ^ f)))
    have q := t.right ch x
    have lhs : (x * y) ^ i * x * ((y * x) ^ j * y) * x = (x * y) ^ (i + j + 1) * x := by
      rw [mul_assoc ((x * y) ^ i) x, ← mul_assoc x _ y, rot x y j, pow_succ, pow_add]
      group
    have rhs : h ^ e * (x ^ (n + m + 1))⁻¹ * (h ^ f * x ^ m) * x = h ^ (e + f) * (x ^ n)⁻¹ := by
      rw [mul_assoc (h ^ e), ← mul_assoc (x ^ _)⁻¹, ((ch _).zpow_right f).eq, zpow_add]
      group
    rwa [lhs, rhs] at q

lemma retreat (ch : Center h) (p : Below h 1 (x * y)) (n : ℕ) :
    Below h 1 (y ^ n * x ^ n) := by
  induction n with
  | zero => simpa using Below.refl h (1 : G)
  | succ n ih =>
    rw [pow_succ', pow_succ x]
    have t := (ih.left y).right ch x
    rw [mul_one, mul_assoc, mul_assoc] at t
    rw [mul_assoc]
    exact (turn ch p).trans t

/-- The two rooted components on either side of a heavy edge. -/
theorem farey (ch : Center h) {m i j : ℕ} {e f : ℤ}
    (L : Stem h x y (m + 1) i e) (R : Stem h y x (m + 1) j f)
    (det : e + f = 1) (p : Below h 1 (x * y)) (q : Below h h ((x * y) ^ (i + j + 2)))
    (a : ℕ) (cx : Commute y (x ^ (a + 1))) (ne : y * x ≠ x * y) : ¬ UniqueProds G := by
  intro up
  have t := ((L.bound ch p).mul ch (R.bound ch (turn ch p))).right ch (x * y)
  have lhs : (x * y) ^ i * x * ((y * x) ^ j * y) * (x * y) = (x * y) ^ (i + j + 2) := by
    rw [mul_assoc ((x * y) ^ i) x, ← mul_assoc x _ y, rot x y j, pow_succ _ (i + j + 1),
      pow_succ _ (i + j), pow_add]
    group
  have rhs : h ^ e * (x ^ (m + 1))⁻¹ * (h ^ f * (y ^ (m + 1))⁻¹) * (x * y) =
      h * ((y ^ (m + 1) * x ^ (m + 1))⁻¹ * (x * y)) := by
    rw [mul_assoc (h ^ e), ← mul_assoc (x ^ _)⁻¹, ((ch _).zpow_right f).eq,
      ← mul_assoc _ _ (y ^ _)⁻¹,
      ← mul_assoc (h ^ e), ← zpow_add, det, zpow_one]; group
  rw [lhs, rhs] at t
  have l := (q.trans t).left h⁻¹
  rw [inv_mul_cancel, inv_mul_cancel_left] at l
  have g := l.left (y ^ (m + 1) * x ^ (m + 1))
  rw [mul_one, mul_inv_cancel_left] at g
  have r := ((retreat ch p m).left y).right ch x
  rw [mul_one, ← mul_assoc y, ← pow_succ', mul_assoc, ← pow_succ] at r
  exact ne ((r.trans g).exchange ch up a cx)

theorem endpoint (ch : Center h) {m : ℕ}
    (p : Below h 1 x) (q : Below h 1 y)
    (a : Below h ((x * y) ^ (m + 1)) (x ^ (m + 2)))
    (b : Below h ((x * y) ^ (m + 1)) (y ^ (m + 2)))
    (ne : x ≠ y) : ¬ UniqueProds G := by
  intro up
  have px : Below h x (x * y) := by simpa using q.left x
  have py : Below h y (x * y) := by simpa using p.right ch y
  have t := ((px.pow ch m).right ch (x * y))
  have u := ((py.pow ch m).left (x * y))
  rw [← pow_succ] at t
  rw [← pow_succ'] at u
  have l := (t.trans a).left (x ^ (m + 1))⁻¹
  have r := (u.trans b).right ch (y ^ (m + 1))⁻¹
  rw [← mul_assoc (x ^ m), ← pow_succ, inv_mul_cancel_left, pow_succ _ (m + 1),
    inv_mul_cancel_left] at l
  rw [mul_assoc x, ← pow_succ', mul_inv_cancel_right, pow_succ' _ (m + 1),
    mul_inv_cancel_right] at r
  exact ne (r.anti l ch up)

theorem overlap (ch : Center h) (n : ℕ) (p : Below h x y)
    (q : Below h (y ^ (n + 1)) (x ^ (n + 1))) (ne : x ≠ y) : ¬ UniqueProds G := by
  intro up
  have v := (p.pow ch n).left y
  rw [← pow_succ'] at v
  have e := (v.trans q).right ch (x ^ n)⁻¹
  rw [mul_inv_cancel_right, pow_succ', mul_inv_cancel_right] at e
  exact ne (p.anti e ch up)

end Geo
