module

public import Order.Sol.Directions

/-! A thin ellipsoid. The Heisenberg cross term is skew, which is used in
the lower bound on the length of the effective covector. -/

@[expose] public section
noncomputable section

namespace Retreat

def length₁ (x y z : ℝ) := |x| + |y| + |z|
def energy (e x y z : ℝ) := e * (x ^ 2 + y ^ 2) + (e * z) ^ 2

theorem qlower (x y w c : ℝ) :
    x ^ 2 + y ^ 2 + w ^ 2 ≤ (length₁ (x - c * y * w) (y + c * x * w) w) ^ 2 := by
  have sumsq (a b d : ℝ) : a ^ 2 + b ^ 2 + d ^ 2 ≤ (length₁ a b d) ^ 2 := by
    unfold length₁
    nlinarith [sq_abs a, sq_abs b, sq_abs d, mul_nonneg (abs_nonneg a) (abs_nonneg b),
      mul_nonneg (abs_nonneg a) (abs_nonneg d), mul_nonneg (abs_nonneg b) (abs_nonneg d)]
  apply le_trans _ (sumsq _ _ _)
  linarith [sq_nonneg (c * y * w), sq_nonneg (c * x * w)]

theorem quadratic (a b d x y c e K : ℝ)
    (base : a ^ 2 + b ^ 2 + d ^ 2 ≤ K) (hc : c ^ 2 ≤ 1) (he : 0 ≤ e) (e1 : e ≤ 1) :
    a ^ 2 + b ^ 2 + e * (d + c * (x * b - y * a)) ^ 2 ≤ 4 * K * (1 + e * (x ^ 2 + y ^ 2)) := by
  have kp : 0 ≤ K := le_trans (by positivity) base
  have cs (u v : ℝ) (vk : v ^ 2 ≤ K) : (c * u * v) ^ 2 ≤ K * u ^ 2 := by
    have f := mul_le_mul_of_nonneg_right hc (sq_nonneg v)
    linarith [mul_le_mul_of_nonneg_right (show c ^ 2 * v ^ 2 ≤ K by linarith) (sq_nonneg u)]
  have bnd : (d + c * (x * b - y * a)) ^ 2 ≤ 3 * (K + K * (x ^ 2 + y ^ 2)) := by
    linarith [sq_nonneg (d - c * x * b), sq_nonneg (d + c * y * a),
      sq_nonneg (c * x * b + c * y * a),
      cs x b (by nlinarith), cs y a (by nlinarith), sq_nonneg a, sq_nonneg b]
  linarith [mul_le_mul_of_nonneg_left bnd he, mul_le_mul_of_nonneg_left e1 kp,
    sq_nonneg d, show 0 ≤ K * e * (x ^ 2 + y ^ 2) by positivity]

/-- The thresholds depend on the bounded family of moves alone. -/
theorem thresholds (m K : ℝ) (hm : 0 < m) (hk : 0 < K) :
    ∃ e M : ℝ, 0 < e ∧ e ≤ 1 ∧ 0 < M ∧
    ∀ r w q E E' : ℝ, 0 ≤ r → 0 ≤ q → r + w ^ 2 ≤ q ^ 2 → E = e * r + w ^ 2 → E ≤ M →
      E' ≤ E + e * (K * (1 + e * r) - 2 * m * q) → E' ≤ M := by
  let M := (K / m) ^ 2 + K
  have pm : 0 < M := by unfold M; positivity
  let e := min 1 (m ^ 2 / (K ^ 2 * M))
  have ep : 0 < e := by unfold e; positivity
  have e1 : e ≤ 1 := min_le_left _ _
  have low : e * (K ^ 2 * M) ≤ m ^ 2 :=
    (le_div_iff₀ (by positivity : 0 < K ^ 2 * M)).mp (min_le_right _ _)
  refine ⟨e, M, ep, e1, pm, ?_⟩
  intro r w q E E' rp qp qb ee bound step
  have er : e * r ≤ M := by linarith [sq_nonneg w]
  have key : K * (e * r) ≤ m * q := by
    have p := mul_le_mul_of_nonneg_left er (show 0 ≤ e * K ^ 2 * r by positivity)
    have l := mul_le_mul_of_nonneg_right low rp
    have j := mul_le_mul_of_nonneg_left (show r ≤ q ^ 2 by nlinarith) (sq_nonneg m)
    have sq : (K * (e * r)) ^ 2 ≤ (m * q) ^ 2 := by linarith
    nlinarith [show 0 ≤ m * q by positivity]
  have cost : E' ≤ E + e * (K - m * q) := by
    linarith [mul_le_mul_of_nonneg_left key ep.le]
  rcases le_total K (m * q) with large|small
  · linarith [mul_nonpos_of_nonneg_of_nonpos ep.le (sub_nonpos.mpr large)]
  · have qq : q ≤ K / m := (le_div_iff₀ hm).mpr (by linarith)
    have se : E ≤ (K / m) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right e1 rp]
    unfold M
    linarith [mul_le_mul_of_nonneg_right e1 hk.le, show 0 ≤ e * m * q by positivity]

theorem trap (m K : ℝ) (hm : 0 < m) (hk : 0 < K) :
    ∃ e M : ℝ, 0 < e ∧ 0 < M ∧
    ∀ x y z a b d c : ℝ, c ^ 2 ≤ 1 → energy e x y z ≤ M → a ^ 2 + b ^ 2 + d ^ 2 ≤ K →
      let u := x - c * y * (e * z)
      let v := y + c * x * (e * z)
      u * a + v * b + e * z * d ≤ -(m * length₁ u v (e * z)) →
        energy e (x + a) (y + b) (z + (d + c * (x * b - y * a))) ≤ M := by
  obtain ⟨e, M, ep, e1, mp, rule⟩ := thresholds m (4 * K) hm (by positivity)
  refine ⟨e, M, ep, mp, ?_⟩
  intro x y z a b d c cs bound base u v linear
  apply rule (x ^ 2 + y ^ 2) (e * z) (length₁ u v (e * z)) (energy e x y z) _
    (by positivity) (by unfold length₁; positivity) (qlower x y (e * z) c) rfl bound
  have rem := quadratic a b d x y c e K base cs ep.le e1
  have p := mul_le_mul_of_nonneg_left linear ep.le
  have r := mul_le_mul_of_nonneg_left rem ep.le
  unfold energy
  dsimp only [u, v] at p ⊢
  linarith only [p, r]
end Retreat
