module

public import Order.Sol.Replace
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-! In a Sol chart, a reversing element and its inverse can both point
almost parallel to one axis. The residual errors scale each axis positively. -/

@[expose] public section
noncomputable section

namespace Retreat
open scoped Pointwise
variable {G : Type*} [Group G]

structure Coord (G : Type*) where
  t : G → ℝ
  x : G → ℝ
  y : G → ℝ
  z : G → ℝ
  live : Prop

def sgn (i : Bool) : ℝ := if i then 1 else -1
theorem signAbs (i : Bool) (x : ℝ) : |sgn i * x| = |x| := by cases i <;> simp [sgn]

namespace Coord
variable (D : Coord G)

def flip : Coord G := ⟨fun g => - D.t g, D.y, D.x, D.z, D.live⟩

def Ray (i j : Bool) (B : ℝ) (g : G) : Prop :=
  B ≤ D.t g ∧ B ≤ sgn i * D.x g ∧ B ≤ -sgn i * D.y g ∧
  B * |D.y g| ≤ sgn i * D.x g ∧
  (D.live → B * (1 + |D.x g| + |D.y g|) ≤ sgn j * D.z g)

/-- These hypotheses concern just the orbit coordinates of individual elements. -/
structure EndData (A : Half G) : Prop where
  rays : ∀ i j B, 0 < B → ∃ k : G, D.Ray i j B k ∧ D.Ray i j B k⁻¹
  even : ∀ h ∈ A.H, ∃ p q c : ℝ, 0 < p ∧ 0 < q ∧
    ∀ g : G, D.t (g * h) = D.t g + D.t h ∧
      D.x (g * h) = p * D.x g + D.x h ∧ D.y (g * h) = q * D.y g + D.y h ∧
      |D.z (g * h) - D.z g| ≤ c * (1 + |D.x g| + |D.y g|)

def Hit (L : ℝ) (ij : Bool × Bool) (g : G) :=
  0 < D.t g ∧ 4 ≤ sgn ij.1 * D.x g ∧ 4 ≤ -sgn ij.1 * D.y g ∧
    L * (1 + |D.y g|) ≤ sgn ij.1 * D.x g ∧ (D.live → 1 ≤ sgn ij.2 * D.z g)

omit [Group G] in
theorem ray_mono {i j : Bool} {K B : ℝ} {g : G} (le : K ≤ B) (r : D.Ray i j B g) :
    D.Ray i j K g := by
  obtain ⟨t, x, y, a, b⟩ := r
  exact ⟨le.trans t, le.trans x, le.trans y,
    (mul_le_mul_of_nonneg_right le (abs_nonneg _)).trans a,
    fun h => (mul_le_mul_of_nonneg_right le (by positivity)).trans (b h)⟩

theorem stability {A : Half G} (e : D.EndData A) (L : ℝ) (pos : 0 < L) (ij : Bool × Bool)
    (h : G) (hh : h ∈ A.H) : ∃ K, ∀ g, D.Ray ij.1 ij.2 K g → D.Hit L ij (g * h) := by
  obtain ⟨p, q, c, hp, hq, m⟩ := e.even h hh
  let U := sgn ij.1 * D.x h
  let V := sgn ij.1 * D.y h
  let R := L * (1 + |D.y h|)
  let K := max (max (1 - D.t h) (c + 1))
    (max (max ((4 - U) / p) ((4 + V) / q)) (max (2 * (R - U) / p) (2 * L * q / p)))
  have kt : 1 - D.t h ≤ K := by unfold K; exact le_sup_of_le_left le_sup_left
  have kc : c + 1 ≤ K := by unfold K; exact le_sup_of_le_left le_sup_right
  have kx : 4 - U ≤ K * p := (div_le_iff₀ hp).mp
    (by unfold K; exact le_sup_of_le_right (le_sup_of_le_left le_sup_left))
  have ky : 4 + V ≤ K * q := (div_le_iff₀ hq).mp
    (by unfold K; exact le_sup_of_le_right (le_sup_of_le_left le_sup_right))
  have kr : 2 * (R - U) ≤ K * p := (div_le_iff₀ hp).mp
    (by unfold K; exact le_sup_of_le_right (le_sup_of_le_right le_sup_left))
  have kq : 2 * L * q ≤ K * p := (div_le_iff₀ hp).mp
    (by unfold K; exact le_sup_of_le_right (le_sup_of_le_right le_sup_right))
  refine ⟨K, fun g r => ?_⟩
  obtain ⟨t, x, y, z⟩ := m g
  obtain ⟨a, b, d, u, v⟩ := r
  have pb := mul_le_mul_of_nonneg_left b hp.le
  have qd := mul_le_mul_of_nonneg_left d hq.le
  refine ⟨by linarith, ?_, ?_, ?_, ?_⟩
  · rw [x]
    unfold U at kx
    linarith
  · rw [y]
    unfold V at ky
    linarith
  · rw [x, y]
    have f := mul_le_mul_of_nonneg_left (abs_add_le (q * D.y g) (D.y h)) pos.le
    rw [abs_mul, abs_of_pos hq] at f
    unfold R U at kr
    linarith [mul_le_mul_of_nonneg_left u hp.le, mul_le_mul_of_nonneg_right kq (abs_nonneg (D.y g))]
  · intro live
    have j := le_abs_self (-(sgn ij.2 * (D.z (g * h) - D.z g)))
    rw [abs_neg, signAbs] at j
    have nn : 0 ≤ |D.x g| + |D.y g| := by positivity
    linarith [v live, mul_le_mul_of_nonneg_right kc (show 0 ≤ 1 + |D.x g| + |D.y g| by positivity)]

theorem hits {A : Half G} (e : D.EndData A) (am : Small G) (up : UniqueProds G)
    {L : ℝ} (pos : 0 < L) : Supply (D.Hit L) := by
  apply A.supply am up
  intro ij E fe he S fs
  choose K good using fun h (hh : h ∈ E) => D.stability e L pos ij h (he hh)
  let _ : Finite E := fe
  obtain ⟨B, hB⟩ := Finite.exists_le (fun h : E => K _ h.property)
  obtain ⟨R, hR⟩ := (fs.image D.t).exists_le
  let M := max B (max 1 (R + 1))
  have mp : 0 < M := lt_of_lt_of_le zero_lt_one (le_sup_of_le_right le_sup_left)
  have mr : R < M := lt_of_lt_of_le (lt_add_one R) (le_sup_of_le_right le_sup_right)
  have notin (g) (r : D.Ray ij.1 ij.2 M g) : g ∉ S :=
    fun hg => (mr.trans_le r.1).not_ge (hR _ (Set.mem_image_of_mem _ hg))
  obtain ⟨k, r, s⟩ := e.rays ij.1 ij.2 M mp
  refine ⟨k, notin k r, notin k⁻¹ s, fun h hh => ?_⟩
  have le : K h hh ≤ M := (hB ⟨h, hh⟩).trans (le_max_left _ _)
  exact ⟨good h hh _ (D.ray_mono le r), good h hh _ (D.ray_mono le s)⟩
end Coord
end Retreat
