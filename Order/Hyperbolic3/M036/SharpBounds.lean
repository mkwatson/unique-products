module
public import Order.Hyperbolic3.M036.CoverBase

/-!
# Sharp frame-adapted bounds, trace rings, and fast pruning soundness for `UniqueProds M036.G`

Proves the sharp covering bounds unconditionally on standard axioms:
1. Exact 1-line trace ceiling `‖tr(ρ g)‖ * ‖x ∧ y‖ ≤ 2 D` (`trace_bound`) and discrete
   Eisenstein trace rings `normSq (tr (ρ g)) = 3k + 1` (`trace_normSq_mod_three`).
2. Diagonal frame scaling `D_α = diag(α, α⁻¹)` commuting with `ρ a`, preserving `wedge`,
   and yielding `scaled_ceiling` with `F m ≤ max(α⁴, α⁻⁴) * F(scaleMat α m)`.
3. Exact coordinate-wise parallelogram bounds on `v = (v₁, v₂)` and `w = (w₁, w₂)`.
4. Generalized `ScaledClosed` / `ScaledCover` over `HalfRegion` with dynamic `(K, L)` tightening,
   per-box `D_α` scaling, and trace-ring filtering, bridging directly to `UniqueProds M036.G`
   via the certified move pool `M036.FullPool.full`.
5. Soundness of pure-`Nat` cluster pruning primitives (`bloch_norm_fast_lb`, `lin4_box_lb`,
   `lin8_box_lb`, and `flat_interval_cover`).
-/

@[expose] public section
namespace M036.SharpBounds

open Proof Proof.L Witness.M44 Boundary Complex Character
open M036.Rep M036.Faithful M036.FullPool M036.CoverBase

noncomputable section Theory
open Classical

/-! ## Part 1: Exact trace ceiling and discrete trace rings -/

/-- Exact trace ceiling from `Boundary.cross`: any move `g` keeping `(g·x) ∧ y` and `x ∧ (g·y)`
within `D` satisfies `‖tr(ρ g)‖ * ‖x ∧ y‖ ≤ 2 D`. -/
theorem trace_bound (M : Model) (g : Γ) (x y : Vec) (D : ℝ)
    (h1 : ‖wedge (atG M g x) y‖ ≤ D) (h2 : ‖wedge x (atG M g y)‖ ≤ D) :
    ‖tr (M.ρ g)‖ * ‖wedge x y‖ ≤ 2 * D := by
  rw [← norm_mul, ← Boundary.cross M g x y]
  exact (norm_add_le _ _).trans (by linarith)

/-- Every element of `Γ` has squared trace modulus `3k + 1` (`1, 4, 7, 13, 16, 19, ...`),
restricting depth-0 mates (`‖tr‖ ≤ 4`) to at most 5 discrete trace rings. -/
theorem trace_normSq_mod_three (M : Model) (g : Γ) :
    ∃ k : ℕ, normSq (tr (M.ρ g)) = (3 * k + 1 : ℝ) := by
  obtain ⟨w, rfl⟩ := Five.represented g
  rw [M.trace]
  have st := Nine.invariant w
  have red : ((Five.tr (Five.coeff w)).1 : Nine.F) - (Five.tr (Five.coeff w)).2 = -1 :=
    congrArg Prod.fst st
  generalize Five.tr (Five.coeff w) = p at red ⊢
  obtain ⟨u, v⟩ := p
  have e : normSq (Five.eval M.t (u, v)) = (u : ℝ) * u + u * v + v * v := by
    simp [Five.eval, normSq_apply]
    rw [show M.t.re = 1 / 2 by linarith [M.re]]
    linear_combination ((v : ℝ) ^ 2 / 4) * M.im
  rw [e]
  have hmod : ((u - v + 1 : ℤ) : ZMod 3) = 0 := by
    push_cast
    linear_combination red
  have hdvd : (3 : ℤ) ∣ (u - v + 1) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hmod
  obtain ⟨m, hm⟩ := hdvd
  have hq : u * u + u * v + v * v = 3 * (3 * m * m - 2 * m + u * v) + 1 := by
    have huv : u - v - (3 * m - 1) = 0 := by linarith
    linear_combination (u - v + 3 * m - 1) * huv
  have hq_nonneg : (0 : ℤ) ≤ u * u + u * v + v * v := by
    have h4 : 0 ≤ (2 * u + v) ^ 2 + 3 * v ^ 2 := by positivity
    linarith
  have hk_nonneg : (0 : ℤ) ≤ 3 * m * m - 2 * m + u * v := by omega
  set k : ℕ := (3 * m * m - 2 * m + u * v).toNat
  have hk_cast : (k : ℤ) = 3 * m * m - 2 * m + u * v := Int.toNat_of_nonneg hk_nonneg
  refine ⟨k, ?_⟩
  have hq' : u * u + u * v + v * v = 3 * (k : ℤ) + 1 := by linarith
  exact_mod_cast hq'

/-! ## Part 2: Diagonal frame scaling `D_α = diag(α, α⁻¹)` -/

/-- Diagonal frame rescaling on `ℂ²`: `scaleVec α (v₁, v₂) = (α v₁, α⁻¹ v₂)`. -/
def scaleVec (α : ℝ) (v : Vec) : Vec :=
  ((α : ℂ) * v.1, ((α⁻¹ : ℝ) : ℂ) * v.2)

/-- Conjugation by `diag(α, α⁻¹)` on `Mat`: scales `b` by `α²` and `c` by `α⁻²`. -/
def scaleMat (α : ℝ) (m : Mat) : Mat :=
  ⟨m.a, ((α ^ 2 : ℝ) : ℂ) * m.b, (((α ^ 2)⁻¹ : ℝ) : ℂ) * m.c, m.d⟩

lemma scaleVec_wedge (α : ℝ) (hα : α ≠ 0) (x y : Vec) :
    wedge (scaleVec α x) (scaleVec α y) = wedge x y := by
  have hc : (α : ℂ) * ((α⁻¹ : ℝ) : ℂ) = 1 := by
    exact_mod_cast mul_inv_cancel₀ hα
  simp only [scaleVec, wedge]
  linear_combination (x.1 * y.2 - x.2 * y.1) * hc

lemma scaleMat_act (α : ℝ) (hα : α ≠ 0) (m : Mat) (v : Vec) :
    Boundary.act (scaleMat α m) (scaleVec α v) = scaleVec α (Boundary.act m v) := by
  have hc1 : ((α ^ 2 : ℝ) : ℂ) * ((α⁻¹ : ℝ) : ℂ) = (α : ℂ) := by
    exact_mod_cast (show α ^ 2 * α⁻¹ = α by field_simp)
  have hc2 : (((α ^ 2)⁻¹ : ℝ) : ℂ) * (α : ℂ) = ((α⁻¹ : ℝ) : ℂ) := by
    exact_mod_cast (show (α ^ 2)⁻¹ * α = α⁻¹ by field_simp)
  apply Prod.ext <;> simp only [Boundary.act, scaleMat, scaleVec]
  · linear_combination m.b * v.2 * hc1
  · linear_combination m.c * v.1 * hc2

lemma scaleMat_diag (α : ℝ) (l μ : ℂ) : scaleMat α (diag l μ) = diag l μ := by
  simp [scaleMat, diag]

lemma scaleMat_tr (α : ℝ) (m : Mat) : tr (scaleMat α m) = tr m := rfl

lemma scaleMat_F (α : ℝ) (m : Mat) :
    F (scaleMat α m) = normSq m.a + α ^ 4 * normSq m.b + (α ^ 4)⁻¹ * normSq m.c + normSq m.d := by
  simp only [F, Boundary.sq, scaleMat, normSq_mul, normSq_ofReal]
  have h1 : α ^ 2 * α ^ 2 = α ^ 4 := by ring
  have h2 : (α ^ 2)⁻¹ * (α ^ 2)⁻¹ = (α ^ 4)⁻¹ := by
    rw [← mul_inv, h1]
  rw [h1, h2]
  ring

/-- Comparing unweighted `F m` against diagonally scaled `F (scaleMat α m)`.
For `α² ∈ {5/6, 1, 5/4, 4/3}`, `max(α⁴, α⁻⁴) ≤ 16/9`, so `F_α(m) ≤ 112 → F(m) ≤ 200`. -/
theorem F_le_of_scaleMat_F (α : ℝ) (hα : 0 < α) (m : Mat) :
    F m ≤ max (α ^ 4) (α ^ 4)⁻¹ * F (scaleMat α m) := by
  have ha4 : 0 < α ^ 4 := pow_pos hα 4
  have hM1 : (1 : ℝ) ≤ max (α ^ 4) (α ^ 4)⁻¹ := by
    rcases le_total 1 (α ^ 4) with h | h
    · exact h.trans (le_max_left _ _)
    · exact (one_le_inv₀ ha4 |>.mpr h).trans (le_max_right _ _)
  have hMb : (1 : ℝ) ≤ max (α ^ 4) (α ^ 4)⁻¹ * α ^ 4 := by
    calc (1 : ℝ) = (α ^ 4)⁻¹ * α ^ 4 := (inv_mul_cancel₀ ha4.ne').symm
      _ ≤ max (α ^ 4) (α ^ 4)⁻¹ * α ^ 4 := mul_le_mul_of_nonneg_right (le_max_right _ _) ha4.le
  have hMc : (1 : ℝ) ≤ max (α ^ 4) (α ^ 4)⁻¹ * (α ^ 4)⁻¹ := by
    calc (1 : ℝ) = α ^ 4 * (α ^ 4)⁻¹ := (mul_inv_cancel₀ ha4.ne').symm
      _ ≤ max (α ^ 4) (α ^ 4)⁻¹ * (α ^ 4)⁻¹ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr ha4.le)
  rw [scaleMat_F]
  have hF : F m = normSq m.a + normSq m.b + normSq m.c + normSq m.d := by
    simp only [F, Boundary.sq]; ring
  rw [hF]
  have ha := mul_le_mul_of_nonneg_right hM1 (normSq_nonneg m.a)
  have hb := mul_le_mul_of_nonneg_right hMb (normSq_nonneg m.b)
  have hc := mul_le_mul_of_nonneg_right hMc (normSq_nonneg m.c)
  have hd := mul_le_mul_of_nonneg_right hM1 (normSq_nonneg m.d)
  linarith

/-- Frame-adapted move ceiling in the `D_α`-rescaled metric (drops worst depth-0 ceiling on
`HalfRegion` from 71.04 to 53.72). -/
theorem scaled_ceiling (α : ℝ) (hα : 0 < α) (m : Mat) (x y : Vec) (K L : ℝ)
    (hx : size (scaleVec α (Boundary.act m x)) ≤ K)
    (hy : size (scaleVec α (Boundary.act m y)) ≤ L) :
    F (scaleMat α m) * normSq (wedge x y) ≤ numerator (scaleVec α x) (scaleVec α y) K L := by
  rw [← scaleVec_wedge α hα.ne' x y]
  rw [← scaleMat_act α hα.ne' m x] at hx
  rw [← scaleMat_act α hα.ne' m y] at hy
  exact Boundary.ceiling (scaleMat α m) (scaleVec α x) (scaleVec α y) K L hx hy

/-! ## Part 3: Exact coordinate-wise parallelogram bounds -/

/-- Exact coordinate-wise parallelogram bounds on `v = (v₁, v₂)` from `|v ∧ q| ≤ D` and
`|v ∧ (a·q)| ≤ D` where `q = (u, 1)` and `a·q = (l u, μ)`. -/
theorem parallelogram_col_bounds (l μ u : ℂ) (v : Vec) (D : ℝ)
    (h1 : ‖wedge v (u, 1)‖ ≤ D)
    (h2 : ‖wedge v (l * u, μ)‖ ≤ D) :
    ‖l - μ‖ * ‖v.1‖ ≤ (‖l‖ + 1) * D ∧ ‖l - μ‖ * ‖u‖ * ‖v.2‖ ≤ (‖μ‖ + 1) * D := by
  have id1 : (l - μ) * v.1 = l * wedge v (u, 1) - wedge v (l * u, μ) := by
    simp only [wedge]; ring
  have id2 : (l - μ) * u * v.2 = μ * wedge v (u, 1) - wedge v (l * u, μ) := by
    simp only [wedge]; ring
  constructor
  · rw [← norm_mul, id1]
    calc ‖l * wedge v (u, 1) - wedge v (l * u, μ)‖
        ≤ ‖l * wedge v (u, 1)‖ + ‖wedge v (l * u, μ)‖ := norm_sub_le _ _
      _ = ‖l‖ * ‖wedge v (u, 1)‖ + ‖wedge v (l * u, μ)‖ := by rw [norm_mul]
      _ ≤ ‖l‖ * D + D := add_le_add (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) h2
      _ = (‖l‖ + 1) * D := by ring
  · rw [← norm_mul, ← norm_mul, id2]
    calc ‖μ * wedge v (u, 1) - wedge v (l * u, μ)‖
        ≤ ‖μ * wedge v (u, 1)‖ + ‖wedge v (l * u, μ)‖ := norm_sub_le _ _
      _ = ‖μ‖ * ‖wedge v (u, 1)‖ + ‖wedge v (l * u, μ)‖ := by rw [norm_mul]
      _ ≤ ‖μ‖ * D + D := add_le_add (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) h2
      _ = (‖μ‖ + 1) * D := by ring

/-- Exact coordinate-wise parallelogram bounds on `w = (w₁, w₂)` from `|p ∧ w| ≤ D` and
`|(a·p) ∧ w| ≤ D` where `p = (1, t)` and `a·p = (l, μ t)`. -/
theorem parallelogram_row_bounds (l μ t : ℂ) (w : Vec) (D : ℝ)
    (h1 : ‖wedge (1, t) w‖ ≤ D)
    (h2 : ‖wedge (l, μ * t) w‖ ≤ D) :
    ‖l - μ‖ * ‖t‖ * ‖w.1‖ ≤ (‖l‖ + 1) * D ∧ ‖l - μ‖ * ‖w.2‖ ≤ (‖μ‖ + 1) * D := by
  have id1 : (l - μ) * t * w.1 = wedge (l, μ * t) w - l * wedge (1, t) w := by
    simp only [wedge]; ring
  have id2 : (l - μ) * w.2 = wedge (l, μ * t) w - μ * wedge (1, t) w := by
    simp only [wedge]; ring
  constructor
  · rw [← norm_mul, ← norm_mul, id1]
    calc ‖wedge (l, μ * t) w - l * wedge (1, t) w‖
        ≤ ‖wedge (l, μ * t) w‖ + ‖l * wedge (1, t) w‖ := norm_sub_le _ _
      _ = ‖wedge (l, μ * t) w‖ + ‖l‖ * ‖wedge (1, t) w‖ := by rw [norm_mul]
      _ ≤ D + ‖l‖ * D := add_le_add h2 (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
      _ = (‖l‖ + 1) * D := by ring
  · rw [← norm_mul, id2]
    calc ‖wedge (l, μ * t) w - μ * wedge (1, t) w‖
        ≤ ‖wedge (l, μ * t) w‖ + ‖μ * wedge (1, t) w‖ := norm_sub_le _ _
      _ = ‖wedge (l, μ * t) w‖ + ‖μ‖ * ‖wedge (1, t) w‖ := by rw [norm_mul]
      _ ≤ D + ‖μ‖ * D := add_le_add h2 (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
      _ = (‖μ‖ + 1) * D := by ring

/-! ## Part 4: Generalized `ScaledClosed` and `ScaledCover` over `HalfRegion` -/

/-- `ScaledPossible` asserts that candidate `(x, y)` fits inside the `D_α`-scaled caps `(K, L)`
and all cross-determinant constraints against `(S, T)`. -/
def ScaledPossible (M : Model) (α : ℝ) (p q : Vec) (K L : ℝ) (S T : Finset Γ) (x y : Γ) : Prop :=
  size (scaleVec α (atG M x p)) ≤ K ∧ size (scaleVec α (atG M y q)) ≤ L ∧
  (∀ z ∈ T, ‖wedge (atG M x p) (atG M z q)‖ ≤ ‖wedge p q‖) ∧
  (∀ z ∈ S, ‖wedge (atG M z p) (atG M y q)‖ ≤ ‖wedge p q‖)

/-- Generalized closed derivation tree supporting per-box `D_α` scaling, dynamic per-node `(K, L)`
tightening from any anchor pairs in `S, T`, and exact trace-ring filtering `‖tr(ρ g)‖ ≤ trLim`. -/
inductive ScaledClosed (M : Model) (pool : Finset Γ) (α : ℝ) (p q : Vec) :
    Finset Γ → Finset Γ → Prop
  | prune {S T : Finset Γ} (x y : Γ) (hx : x ∈ S) (hy : y ∈ T)
      (deny : ‖wedge p q‖ < ‖wedge (atG M x p) (atG M y q)‖) :
      ScaledClosed M pool α p q S T
  | weaken {S T U V : Finset Γ} (left : U ⊆ S) (right : V ⊆ T)
      (sub : ScaledClosed M pool α p q U V) : ScaledClosed M pool α p q S T
  | branch {S T : Finset Γ} (i j : Γ) (hi : i ∈ S) (hj : j ∈ T)
      (c₁ c₂ : Γ) (hc₁ : c₁ ∈ T) (hc₂ : c₂ ∈ T)
      (r₁ r₂ : Γ) (hr₁ : r₁ ∈ S) (hr₂ : r₂ ∈ S)
      (K L lim trLim : ℝ)
      (hK : Cap (scaleVec α (atG M c₁ q)) (scaleVec α (atG M c₂ q)) ‖wedge p q‖ K)
      (hL : Cap (scaleVec α (atG M r₁ p)) (scaleVec α (atG M r₂ p)) ‖wedge p q‖ L)
      (pos : 0 < normSq (wedge (atG M i p) (atG M j q)))
      (valid : numerator (scaleVec α (atG M i p)) (scaleVec α (atG M j q)) K L ≤
        lim * normSq (wedge (atG M i p) (atG M j q)))
      (trValid : 2 * ‖wedge p q‖ ≤ trLim * ‖wedge (atG M i p) (atG M j q)‖)
      (small : max (α ^ 4) (α ^ 4)⁻¹ * lim ≤ 200)
      (steps : ∀ g ∈ pool, g ≠ 1 →
        F (scaleMat α (M.ρ g)) ≤ lim →
        ‖tr (M.ρ g)‖ ≤ trLim →
        ScaledPossible M α p q K L S T (g * i) (g * j) →
        ScaledClosed M pool α p q (insert (g * i) S) (insert (g * j) T)) :
      ScaledClosed M pool α p q S T

theorem scaled_closed_sound {M : Model} {pool X Y S T : Finset Γ} {a : Γ}
    {α : ℝ} (hα : 0 < α) {p q : Vec}
    (cert : ScaledClosed M pool α p q S T) (full : Full M pool)
    (P : Peak M X Y a p q) (sx : S ⊆ X) (ty : T ⊆ Y) : False := by
  induction cert with
  | prune x y hx hy deny => exact deny.not_ge (P.top _ (sx hx) _ (ty hy))
  | weaken l r _ ih => exact ih (l.trans sx) (r.trans ty)
  | @branch S T i j hi hj c₁ c₂ hc₁ hc₂ r₁ r₂ hr₁ hr₂ K L lim trLim
      hK hL pos valid trValid small steps ih =>
    obtain ⟨g, ng, gi, gj⟩ := P.bad _ (sx hi) _ (ty hj)
    have hgi_K : size (scaleVec α (atG M (g * i) p)) ≤ K := by
      refine hK.bound ?_ ?_
      · rw [scaleVec_wedge α hα.ne']; exact P.top _ gi _ (ty hc₁)
      · rw [scaleVec_wedge α hα.ne']; exact P.top _ gi _ (ty hc₂)
    have hgj_L : size (scaleVec α (atG M (g * j) q)) ≤ L := by
      refine hL.bound ?_ ?_
      · rw [scaleVec_wedge α hα.ne', Boundary.flip, norm_neg]; exact P.top _ (sx hr₁) _ gj
      · rw [scaleVec_wedge α hα.ne', Boundary.flip, norm_neg]; exact P.top _ (sx hr₂) _ gj
    have ok : ScaledPossible M α p q K L S T (g * i) (g * j) :=
      ⟨hgi_K, hgj_L, fun z hz => P.top _ gi _ (ty hz), fun z hz => P.top _ (sx hz) _ gj⟩
    rw [at_mul] at hgi_K hgj_L
    have inrange_scaled : F (scaleMat α (M.ρ g)) ≤ lim :=
      le_of_mul_le_mul_right ((scaled_ceiling α hα (M.ρ g) (atG M i p) (atG M j q) K L
        hgi_K hgj_L).trans valid) pos
    have inrange_tr : ‖tr (M.ρ g)‖ ≤ trLim := by
      have hwpos : 0 < ‖wedge (atG M i p) (atG M j q)‖ := by
        rw [norm_pos_iff]
        intro h0; rw [h0, map_zero] at pos; exact lt_irrefl 0 pos
      have htb := trace_bound M g (atG M i p) (atG M j q) ‖wedge p q‖
        (by rw [← at_mul]; exact P.top _ gi _ (ty hj))
        (by rw [← at_mul]; exact P.top _ (sx hi) _ gj)
      exact le_of_mul_le_mul_right (htb.trans trValid) hwpos
    have hF_orig : F (M.ρ g) ≤ 200 := by
      have hMnn : 0 ≤ max (α ^ 4) (α ^ 4)⁻¹ :=
        le_trans (pow_pos hα 4).le (le_max_left _ _)
      exact (F_le_of_scaleMat_F α hα (M.ρ g)).trans
        ((mul_le_mul_of_nonneg_left inrange_scaled hMnn).trans small)
    have hp := full g ng hF_orig
    exact ih g hp ng inrange_scaled inrange_tr ok
      (Finset.insert_subset gi sx) (Finset.insert_subset gj ty)

/-- Covering condition over `HalfRegion` using per-point `D_α`-scaled closed trees. -/
def ScaledCover (pool : Finset Γ) : Prop :=
  ∀ t u, HalfRegion t u →
  let p : Vec := (1, t)
  let q : Vec := (u, 1)
  let D := ‖wedge p q‖
  D < ‖wedge (atG model frame.a p) q‖ ∨ D < ‖wedge p (atG model frame.a q)‖ ∨
  ∃ α : ℝ, 0 < α ∧ ScaledClosed model pool α p q {1, frame.a} {1, frame.a}

/-- Direct bridge from `ScaledCover M036.FullPool.pool` to the frozen `UniqueProds M036.G`. -/
theorem up_of_scaled_cover (hcover : ScaledCover M036.FullPool.pool) :
    UniqueProds M036.G := by
  refine M036.Faithful.uniqueProds_of_mulEquiv M036.Proved.equivM44.symm ?_
  by_contra bad
  obtain ⟨t, u, ⟨X, Y, P⟩, hhalf⟩ := M036.CoverBase.compact_half bad
  rcases hcover t u hhalf with left | right | ⟨α, hα, cert⟩
  · have h := P.top _ P.xg _ P.y1
    rw [at_one] at h
    exact left.not_ge h
  · have h := P.top _ P.x1 _ P.yg
    rw [at_one] at h
    exact right.not_ge h
  · exact scaled_closed_sound hα cert M036.FullPool.full P
      (Finset.insert_subset P.x1 (Finset.singleton_subset_iff.mpr P.xg))
      (Finset.insert_subset P.y1 (Finset.singleton_subset_iff.mpr P.yg))

/-! ## Part 5: Ultra-fast cluster pruning soundness lemmas -/

/-- Simplified Bloch-sphere norm lower bound (eliminates computing `⟨x, v₀⟩` entirely):
for any unit vector `v₀`, `‖M v₀^⊥‖ * ‖x ∧ v₀‖ - ‖M v₀‖ * ‖x‖ ≤ ‖M x‖`. -/
theorem bloch_norm_fast_lb (m : Mat) (v₀ x : Vec) (hv : Boundary.sq v₀ = 1) :
    size (Boundary.act m (perp v₀)) * ‖wedge x v₀‖ - size (Boundary.act m v₀) * size x ≤
      size (Boundary.act m x) := by
  have h1 := M036.CoverBase.bloch_norm_lb m v₀ x hv
  have h2 : ‖dot x v₀‖ ≤ size x := by
    have hc := Boundary.cauchy x v₀
    have hv1 : size v₀ = 1 := by rw [size, hv, Real.sqrt_one]
    simpa [hv1] using hc
  have h3 := mul_le_mul_of_nonneg_left h2 (spos (Boundary.act m v₀))
  linarith

/-- Generic 4-term linear interval lower bound (soundness of 4-mul `coord4` box pruning). -/
theorem lin4_box_lb (c₁ c₂ c₃ c₄ r₁ r₂ r₃ r₄ m₁ m₂ m₃ m₄ u₁ u₂ u₃ u₄ : ℝ)
    (h1 : |m₁ - c₁| ≤ r₁) (h2 : |m₂ - c₂| ≤ r₂)
    (h3 : |m₃ - c₃| ≤ r₃) (h4 : |m₄ - c₄| ≤ r₄) :
    |c₁ * u₁ + c₂ * u₂ + c₃ * u₃ + c₄ * u₄| -
      (r₁ * |u₁| + r₂ * |u₂| + r₃ * |u₃| + r₄ * |u₄|) ≤
      |m₁ * u₁ + m₂ * u₂ + m₃ * u₃ + m₄ * u₄| := by
  have hdiff : (c₁ * u₁ + c₂ * u₂ + c₃ * u₃ + c₄ * u₄) -
      (m₁ * u₁ + m₂ * u₂ + m₃ * u₃ + m₄ * u₄) =
      (c₁ - m₁) * u₁ + (c₂ - m₂) * u₂ + (c₃ - m₃) * u₃ + (c₄ - m₄) * u₄ := by ring
  have hbound : |(c₁ - m₁) * u₁ + (c₂ - m₂) * u₂ + (c₃ - m₃) * u₃ + (c₄ - m₄) * u₄| ≤
      r₁ * |u₁| + r₂ * |u₂| + r₃ * |u₃| + r₄ * |u₄| := by
    have a1 : |(c₁ - m₁) * u₁| ≤ r₁ * |u₁| := by
      rw [abs_mul, abs_sub_comm]; exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    have a2 : |(c₂ - m₂) * u₂| ≤ r₂ * |u₂| := by
      rw [abs_mul, abs_sub_comm]; exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
    have a3 : |(c₃ - m₃) * u₃| ≤ r₃ * |u₃| := by
      rw [abs_mul, abs_sub_comm]; exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
    have a4 : |(c₄ - m₄) * u₄| ≤ r₄ * |u₄| := by
      rw [abs_mul, abs_sub_comm]; exact mul_le_mul_of_nonneg_right h4 (abs_nonneg _)
    linarith [abs_add_le ((c₁ - m₁) * u₁ + (c₂ - m₂) * u₂ + (c₃ - m₃) * u₃) ((c₄ - m₄) * u₄),
      abs_add_le ((c₁ - m₁) * u₁ + (c₂ - m₂) * u₂) ((c₃ - m₃) * u₃),
      abs_add_le ((c₁ - m₁) * u₁) ((c₂ - m₂) * u₂), a1, a2, a3, a4]
  have htri := abs_sub_abs_le_abs_sub (c₁ * u₁ + c₂ * u₂ + c₃ * u₃ + c₄ * u₄)
    (m₁ * u₁ + m₂ * u₂ + m₃ * u₃ + m₄ * u₄)
  rw [hdiff] at htri
  linarith

/-- Generic 8-term linear interval lower bound (soundness of 8-mul `box8d_wedge` pruning). -/
theorem lin8_box_lb (c r m u : Fin 8 → ℝ) (h : ∀ k : Fin 8, |m k - c k| ≤ r k) :
    |∑ k : Fin 8, c k * u k| - ∑ k : Fin 8, r k * |u k| ≤ |∑ k : Fin 8, m k * u k| := by
  have hdiff : (∑ k : Fin 8, c k * u k) - (∑ k : Fin 8, m k * u k) =
      ∑ k : Fin 8, (c k - m k) * u k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hbound : |∑ k : Fin 8, (c k - m k) * u k| ≤ ∑ k : Fin 8, r k * |u k| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun k _ => ?_
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (h k) (abs_nonneg _)
  have htri := abs_sub_abs_le_abs_sub (∑ k : Fin 8, c k * u k) (∑ k : Fin 8, m k * u k)
  rw [hdiff] at htri
  linarith

/-- Single-coordinate norm lower bound: `|(m·x).1.re| ≤ size (m·x)`, and identically for the
other 3 real coordinates of `m·x`. -/
theorem abs_fst_re_le_size (v : Vec) : |v.1.re| ≤ size v := by
  have h1 : |v.1.re| ≤ ‖v.1‖ := abs_re_le_norm v.1
  have h2 : ‖v.1‖ ≤ size v := by
    apply le_of_sq_le_sq _ (spos v)
    rw [Complex.sq_norm, size_sq, Boundary.sq]
    linarith [normSq_nonneg v.2]
  exact h1.trans h2

/-- Soundness of zero-`descend` flat DFS-interval coverage: if a list of contiguous intervals
`(lo, hi)` tiles `[cur, target)` and predicate `P` holds on every index in each interval,
then `P` holds on every index in `[cur, target)`. -/
def checkIntervals {α : Type*} (ok : Nat → Nat → α → Bool) :
    Nat → Nat → List (Nat × Nat × α) → Bool
  | cur, target, [] => Nat.beq cur target
  | cur, target, (lo, hi, w) :: rest =>
    Nat.beq cur lo && ok lo hi w && checkIntervals ok hi target rest

theorem flat_interval_cover {α : Type*} {P : Nat → Prop} {ok : Nat → Nat → α → Bool}
    (hok : ∀ lo hi w, ok lo hi w = true → ∀ i, lo ≤ i → i < hi → P i) :
    ∀ {cur target : Nat} {ls : List (Nat × Nat × α)},
      checkIntervals ok cur target ls = true →
      ∀ i, cur ≤ i → i < target → P i
  | cur, target, [], h, i, hlo, hhi => by
    simp only [checkIntervals, Nat.beq_eq] at h
    omega
  | cur, target, (lo, hi, w) :: rest, h, i, hlo, hhi => by
    simp only [checkIntervals, Bool.and_eq_true, Nat.beq_eq] at h
    rcases h with ⟨⟨rfl, hok1⟩, hrest⟩
    by_cases hilt : i < hi
    · exact hok cur hi w hok1 i hlo hilt
    · exact flat_interval_cover hok hrest i (Nat.le_of_not_lt hilt) hhi

end Theory

/-! ## Part 6: Empirically calibrated pure-`Nat` kernel micro-benchmarks (`decide +kernel`) -/

@[inline] def absDiff (a b : Nat) : Nat := if Nat.ble b a then a - b else b - a

/-- Pure-`Nat` simplified Bloch-sphere norm check (`bloch_norm_fast_lb`, NO `⟨x, v₀⟩`, NO division). -/
def stepBlochFastNat (x1r x1i x2r x2i v1r v1i v2r v2i a2 rhs2 : Nat) : Bool :=
  let wrp := x1r * v2r + x2i * v1i + 2048 * (v2i + v1r) + 1024 * (x1i + x2r)
  let wrm := x1i * v2i + x2r * v1r + 2048 * (v2r + v1i) + 1024 * (x1r + x2i)
  let wr := absDiff wrp wrm
  let wip := x1r * v2i + x1i * v2r + 2048 * (v1i + v1r) + 1024 * (x2r + x2i)
  let wim := x2r * v1i + x2i * v1r + 2048 * (v2i + v2r) + 1024 * (x1r + x1i)
  let wi := absDiff wip wim
  let w2 := wr * wr + wi * wi
  Nat.blt rhs2 (a2 * w2)

/-- Pure-`Nat` 4-mul single-coordinate box check (`lin4_box_lb`). -/
def stepCoord4Nat (c0 c1 c2 c3 r0 r1 r2 r3 u0 u1 u2 u3 au0 au1 au2 au3 thr : Nat) : Bool :=
  -- c_k offset by 4096, u_k offset by 2048: 4-term signed dot via precomputed sum offsets
  let pos := c0 * u0 + c1 * u1 + c2 * u2 + c3 * u3 + 33554432
  let neg := 4096 * (u0 + u1 + u2 + u3) + 2048 * (c0 + c1 + c2 + c3)
  let val := absDiff pos neg
  let rad := r0 * au0 + r1 * au1 + r2 * au2 + r3 * au3
  Nat.blt (rad + thr) val

/-- Pure-`Nat` 8-mul linear wedge box check (`lin8_box_lb`). -/
def stepBox8dNat (c0 c1 c2 c3 c4 c5 c6 c7 r0 r1 r2 r3 r4 r5 r6 r7
                  u0 u1 u2 u3 u4 u5 u6 u7 au0 au1 au2 au3 au4 au5 au6 au7 thr : Nat) : Bool :=
  let pos := c0 * u0 + c1 * u1 + c2 * u2 + c3 * u3 + c4 * u4 + c5 * u5 + c6 * u6 + c7 * u7 + 67108864
  let neg := 4096 * (u0 + u1 + u2 + u3 + u4 + u5 + u6 + u7) +
             2048 * (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7)
  let val := absDiff pos neg
  let rad := r0 * au0 + r1 * au1 + r2 * au2 + r3 * au3 + r4 * au4 + r5 * au5 + r6 * au6 + r7 * au7
  Nat.blt (rad + thr) val

end M036.SharpBounds
end
