module

public import Order.Sol.Lattice
public import Order.Sol.Solvable
public import Mathlib.Data.Int.Interval

/-! A direct lattice interface with integer time and a single group law.
Solvability, both slopes, and the finite frame bound are derived. -/

@[expose] public section
noncomputable section

namespace Retreat
open scoped commutatorElement
variable {G : Type*} [Group G]

def block (l : ℝ) (hl : 1 < l) (n : ℤ) (swap : Bool) : Frame where
  swap := swap
  p := l ^ n
  q := l ^ (-n)
  r := if swap then -1 else 1
  np := zpow_ne_zero _ (zero_lt_one.trans hl).ne'
  nq := zpow_ne_zero _ (zero_lt_one.trans hl).ne'
  nr := by split <;> norm_num

/-- Coordinates of the inverse motion in the dihedral extension. -/
structure Affine (G : Type*) [Group G] where
  D : Coord G
  n : G → ℤ
  time : ∀ g, D.t g = (n g : ℝ)
  sign : G →* ℝ
  parity : ∀ g, sign g = 1 ∨ sign g = -1
  l : ℝ
  large : 1 < l
  c : ℝ
  skew : c ^ 2 ≤ 1
  origin : D.t 1 = 0 ∧ D.x 1 = 0 ∧ D.y 1 = 0 ∧ D.z 1 = 0
  proper : ∀ R, {g | |D.t g| ≤ R ∧ D.x g ^ 2 + D.y g ^ 2 ≤ R ∧ D.z g ^ 2 ≤ R}.Finite
  active : ∀ g, D.live ∨ D.z g = 0
  law : ∀ b, D.Law (decide (sign b = 1)) (block l large (n b) (decide (sign b ≠ 1))) c b
  layers : ∀ i : ℤ, ∃ R : ℝ, 0 ≤ R ∧ ∀ a b d : ℝ, ∃ g, sign g = -1 ∧ n g = i ∧
    |D.x g - a| ≤ R ∧ |D.y g - b| ≤ R ∧ (D.live → |D.z g - d| ≤ R)

namespace Affine
variable (M : Affine G)

def half : Half G where
  H := M.sign.ker
  other := by
    obtain ⟨_, _, h⟩ := M.layers 0
    obtain ⟨g, s, _⟩ := h 0 0 0
    exact ⟨g, by norm_num [MonoidHom.mem_ker, s]⟩
  twice := by
    intro x y hx hy
    rw [MonoidHom.mem_ker] at hx hy ⊢
    rw [map_mul, (M.parity x).resolve_left hx, (M.parity y).resolve_left hy]
    norm_num

theorem geometry : M.D.Geometry := by
  refine ⟨M.origin, M.proper, M.active, ?_⟩
  intro T
  obtain ⟨N, hn⟩ := exists_nat_ge T
  let W := Set.Icc (-(N : ℤ)) (N : ℤ) ×ˢ (Set.univ : Set Bool)
  let f (p : ℤ × Bool) := block M.l M.large p.1 p.2
  refine ⟨f '' W, ((Set.finite_Icc _ _).prod Set.finite_univ).image f, fun b hb => ?_⟩
  have i : M.n b ∈ Set.Icc (-(N : ℤ)) (N : ℤ) := by
    rw [M.time] at hb
    obtain ⟨l, r⟩ := abs_le.mp (hb.trans hn)
    exact ⟨by exact_mod_cast l, by exact_mod_cast r⟩
  let bit := decide (M.sign b ≠ 1)
  exact ⟨_, ⟨(M.n b, bit), ⟨i, Set.mem_univ _⟩, rfl⟩, _, _, M.skew, M.law b⟩

theorem even {h : G} (e : M.sign h = 1) (g : G) :
    M.D.t (g * h) = M.D.t h + M.D.t g ∧
    M.D.x (g * h) = M.D.x h + M.l ^ (M.n h) * M.D.x g ∧
    M.D.y (g * h) = M.D.y h + M.l ^ (-M.n h) * M.D.y g ∧
    M.D.z (g * h) = M.D.z h + (M.D.z g + M.c *
     (M.D.x h * (M.l ^ (-M.n h) * M.D.y g) - M.D.y h * (M.l ^ (M.n h) * M.D.x g))) := by
  simpa [e, block, Frame.a, Frame.b, Frame.d, sgn] using M.law h g

theorem diagonal : M.D.Diagonal M.half := by
  intro h hh
  have lp := zero_lt_one.trans M.large
  let p := M.l ^ (M.n h)
  let q := M.l ^ (-M.n h)
  let a := M.c * M.D.x h * q
  let b := M.c * M.D.y h * p
  refine ⟨p, q, |M.D.z h|+|a|+|b|, zpow_pos lp _, zpow_pos lp _, fun g => ?_⟩
  obtain ⟨t, x, y, z⟩ := M.even hh g
  refine ⟨t.trans (add_comm _ _), x.trans (add_comm _ _), y.trans (add_comm _ _), ?_⟩
  rw [show M.D.z (g * h) - M.D.z g = M.D.z h + a * M.D.y g - b * M.D.x g by
    dsimp [a, b, p, q]; rw [z]; ring]
  apply (abs_sub _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  simp only [abs_mul a, abs_mul b]
  linarith [show 0 ≤ |a| by positivity, show 0 ≤ |b| by positivity,
    mul_nonneg (abs_nonneg a) (abs_nonneg (M.D.x g)),
    mul_nonneg (abs_nonneg b) (abs_nonneg (M.D.y g)),
    mul_nonneg (abs_nonneg (M.D.z h)) (abs_nonneg (M.D.x g)),
    mul_nonneg (abs_nonneg (M.D.z h)) (abs_nonneg (M.D.y g))]

theorem inverse {g : G} (s : M.sign g = -1) :
    M.D.t g⁻¹ = M.D.t g ∧ M.D.x g⁻¹ = -(M.l ^ M.n g) * M.D.y g ∧
    M.l ^ M.n g * M.D.y g⁻¹ = -M.D.x g ∧ M.D.z g⁻¹ = M.D.z g := by
  obtain ⟨to', xo, yo, zo⟩ := M.origin
  have f := M.law g g⁻¹
  norm_num [-zpow_neg, s, block, Frame.a, Frame.b, Frame.d, sgn, to', xo, yo, zo] at f
  obtain ⟨t, x, y, z⟩ := f
  have yy : M.l ^ (-M.n g) * M.D.x g⁻¹ = -M.D.y g := by linarith
  have xx : M.l ^ M.n g * M.D.y g⁻¹ = -M.D.x g := by linarith
  have p := zpow_ne_zero (M.n g) (zero_lt_one.trans M.large).ne'
  have a := congrArg (M.l ^ M.n g * ·) yy
  rw [zpow_neg, mul_inv_cancel_left₀ p] at a
  refine ⟨by linarith, by linarith, xx, ?_⟩
  rw [yy, xx] at z
  linarith

theorem high (L : ℝ) : ∃ n : ℤ, L ≤ (n : ℝ) ∧ L ≤ M.l ^ n := by
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt L M.large
  obtain ⟨b, hb⟩ := exists_nat_ge L
  refine ⟨((max a b : ℕ) : ℤ), ?_, ?_⟩
  · push_cast
    exact hb.trans (by exact_mod_cast le_max_right a b)
  · rw [zpow_natCast]
    exact ha.le.trans (pow_le_pow_right₀ M.large.le (le_max_left _ _))

theorem plus : M.D.Reversers := by
  intro L _
  obtain ⟨n, t, p⟩ := M.high L
  obtain ⟨R, hR, net⟩ := M.layers n
  refine ⟨_, R, p, hR, fun a b d => ?_⟩
  obtain ⟨g, s, gn, x, y, z⟩ := net a b d
  obtain ⟨ti, xi, yi, zi⟩ := M.inverse s
  rw [gn] at xi yi
  exact ⟨g, by rwa [M.time, gn], ti, x, y, z, xi, yi, zi⟩

theorem minus : M.D.flip.Reversers := by
  intro L _
  obtain ⟨n, t, p⟩ := M.high L
  obtain ⟨R, hR, net⟩ := M.layers (-n)
  refine ⟨_, R, p, hR, fun a b d => ?_⟩
  obtain ⟨g, s, gn, y, x, z⟩ := net b a d
  obtain ⟨ti, xi, yi, zi⟩ := M.inverse s
  rw [gn, zpow_neg] at xi yi
  have nz := zpow_ne_zero n (zero_lt_one.trans M.large).ne'
  have u := congrArg (M.l ^ n * ·) xi
  have v := congrArg (M.l ^ n * ·) yi
  simp only [neg_mul, mul_neg, mul_inv_cancel_left₀ nz] at u v
  refine ⟨g, by simpa [Coord.flip, M.time, gn] using t,
    by simp [Coord.flip, ti], x, y, z, ?_, u, zi⟩
  simp only [Coord.flip, neg_mul, v]

theorem chart : M.D.Sol M.half := ⟨M.geometry, M.diagonal, M.plus, M.minus⟩

end Affine
end Retreat
