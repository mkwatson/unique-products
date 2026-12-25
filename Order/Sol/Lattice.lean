module

public import Order.Sol.Frames

/-! A coset of a lattice has finite covering radius. Here the radius is
allowed to depend on the chosen reversing height. -/

@[expose] public section
noncomputable section

namespace Retreat
namespace Coord
variable {G : Type*} [Group G] (D : Coord G)

/-- Horizontal interchange with reciprocal dilations. The last coordinate
of the inverse is unchanged, including for the Heisenberg model. -/
def Reversers : Prop :=
  ∀ L : ℝ, 0 < L → ∃ l R : ℝ, L ≤ l ∧ 0 ≤ R ∧
    ∀ a b d : ℝ, ∃ g : G,
      L ≤ D.t g ∧ D.t g⁻¹ = D.t g ∧
      |D.x g - a| ≤ R ∧ |D.y g - b| ≤ R ∧ (D.live → |D.z g - d| ≤ R) ∧
      D.x g⁻¹ = -l * D.y g ∧ l * D.y g⁻¹ = -D.x g ∧ D.z g⁻¹ = D.z g

def Diagonal (A : Half G) : Prop :=
  ∀ h ∈ A.H, ∃ p q c : ℝ, 0 < p ∧ 0 < q ∧
    ∀ g : G, D.t (g * h) = D.t g + D.t h ∧
      D.x (g * h) = p * D.x g + D.x h ∧ D.y (g * h) = q * D.y g + D.y h ∧
      |D.z (g * h) - D.z g| ≤ c * (1 + |D.x g| + |D.y g|)

theorem Diagonal.other {D : Coord G} {A : Half G} (d : D.Diagonal A) : D.flip.Diagonal A := by
  intro h hh
  obtain ⟨p, q, c, hp, hq, law⟩ := d h hh
  refine ⟨q, p, c, hq, hp, fun g => ?_⟩
  obtain ⟨t, x, y, z⟩ := law g
  exact ⟨by simp only [flip, t]; ring, y, x,
    by simpa only [flip, add_right_comm (1 : ℝ) |D.y g| |D.x g|] using z⟩

theorem signed (i : Bool) {a r v : ℝ} (h : |a - sgn i * v| ≤ r) :
    v - r ≤ sgn i * a ∧ sgn i * a ≤ v + r := by
  cases i <;> simp [sgn, abs_le] at h ⊢ <;> constructor <;> linarith

omit [Group G] in
theorem sector (i j : Bool) {B l u : ℝ} (bp : 0 < B) (lp : 4 * B + 1 ≤ l)
    (ub : 2 * B ≤ u) (g : G) (t : B ≤ D.t g)
    (x : l * u / 2 ≤ sgn i * D.x g ∧ sgn i * D.x g ≤ 2 * l * u)
    (y : u / 2 ≤ -sgn i * D.y g ∧ -sgn i * D.y g ≤ 2 * u)
    (z : D.live → B * (1 + 2 * l * u + 2 * u) ≤ sgn j * D.z g) : D.Ray i j B g := by
  have up : 0 < u := by linarith
  have lu : u ≤ l * u := by nlinarith
  have xa : |D.x g| = sgn i * D.x g := by
    rw [← signAbs i, abs_of_nonneg (by linarith : 0 ≤ sgn i * D.x g)]
  have ya : |D.y g| = -sgn i * D.y g := by
    rw [← signAbs i, abs_of_nonpos (by linarith : sgn i * D.y g ≤ 0), neg_mul]
  refine ⟨t, by linarith, by linarith, ?_, ?_⟩
  · rw [ya]
    linarith [mul_le_mul_of_nonneg_left y.2 bp.le, mul_le_mul_of_nonneg_right lp up.le]
  · intro live
    apply le_trans _ (z live)
    rw [xa, ya]
    exact mul_le_mul_of_nonneg_left (by linarith) bp.le

theorem oriented {A : Half G} (d : D.Diagonal A) (h : D.Reversers) : D.EndData A := by
  refine ⟨?_, d⟩
  intro i j B bp
  obtain ⟨l, R, lp, rp, net⟩ := h (4 * B + 1) (by positivity)
  let u := 2 * (R + B)
  have ub : 2 * B ≤ u := by unfold u; linarith
  have ru : 2 * R ≤ u := by unfold u; linarith
  have up : 0 < u := by linarith
  have pl : 0 < l := by linarith
  have lu : u ≤ l * u := by nlinarith
  let Z := B * (1 + 2 * l * u + 2 * u)
  obtain ⟨g, t, ti, hx, hy, hz, xi, yi, zi⟩ :=
    net (sgn i * (l * u)) (sgn i * (-u)) (sgn j * (Z + R))
  have ax := signed i hx
  have ay := signed i hy
  have x : l * u / 2 ≤ sgn i * D.x g ∧ sgn i * D.x g ≤ 2 * l * u := by constructor <;> linarith
  have y : u / 2 ≤ -sgn i * D.y g ∧ -sgn i * D.y g ≤ 2 * u := by constructor <;> linarith
  have z : D.live → Z ≤ sgn j * D.z g := fun v => by linarith [(signed j (hz v)).1]
  refine ⟨g, D.sector i j bp lp ub g (by linarith) x y z,
    D.sector i j bp lp ub g⁻¹ (by linarith) ?_ ?_ (by rw [zi]; exact z)⟩
  · rw [xi]
    constructor <;> linarith [mul_le_mul_of_nonneg_left y.1 pl.le,
      mul_le_mul_of_nonneg_left y.2 pl.le]
  · have mul := congrArg (sgn i * ·) yi
    constructor <;> apply le_of_mul_le_mul_left _ pl <;> linarith

/-- A Sol chart, expressed in inverse orbit coordinates. -/
structure Sol (A : Half G) : Prop where
  chart : D.Geometry
  even : D.Diagonal A
  plus : D.Reversers
  minus : D.flip.Reversers

theorem sol_nonUP {A : Half G} (am : Small G) (act : D.Sol A) : ¬UniqueProds G :=
  D.nonUP am act.chart (D.oriented act.even act.plus) (D.flip.oriented act.even.other act.minus)

end Coord
end Retreat
