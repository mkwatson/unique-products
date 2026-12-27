module
public import Order.Hyperbolic3.M036.FullPool
public import Order.Hyperbolic3.M036.Enclosure

/-!
# Geometric reductions and Bloch-sphere pruning soundness for `Boundary.Cover`

Proves two unconditional results on standard axioms toward the covering certificate:
1. Exact 2× symmetry of `Boundary.Rays M036.Faithful.frame` via `invAuto` + `sigmaAuto⁻²` + `Peak.swap`:
   `Rays frame t u → Rays frame (-u) (-t)`, reducing `UniqueProds M036.G` to `HalfRegion`.
2. Exact orthonormal-basis ("Bloch-sphere") cluster pruning inequalities (`bloch_norm_lb` and
   `bloch_wedge_lb`) proving soundness of hierarchical right/left singular-vector pruning over `pool`.
-/

@[expose] public section
namespace M036.CoverBase

open Proof Proof.L Witness.M44 Boundary Complex Character
open M036.Rep M036.Auto M036.Faithful M036.FullPool

/-! ## Part 1: Exact 2× symmetry of `Rays` and `HalfRegion` reduction -/

noncomputable section Symmetry
open Classical

/-- Right-shifting a `Peak` for `a` by `a⁻¹` produces a `Peak` for `a⁻¹` on `(a·p, a·q)`. -/
lemma peak_shift_inv {M : Model} {X Y : Finset Γ} {a : Γ} {p q : Vec}
    (P : Peak M X Y a p q) :
    Peak M (X.image (· * a⁻¹)) (Y.image (· * a⁻¹)) a⁻¹ (atG M a p) (atG M a q) := by
  have hmX : ∀ x : Γ, x ∈ X.image (· * a⁻¹) ↔ x * a ∈ X := by
    intro x; constructor
    · intro hx; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx; simpa using hz
    · intro hx; exact Finset.mem_image.mpr ⟨x * a, hx, by simp⟩
  have hmY : ∀ y : Γ, y ∈ Y.image (· * a⁻¹) ↔ y * a ∈ Y := by
    intro y; constructor
    · intro hy; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy; simpa using hz
    · intro hy; exact Finset.mem_image.mpr ⟨y * a, hy, by simp⟩
  refine ⟨(hmX 1).mpr (by simpa using P.xg),
          (hmY 1).mpr (by simpa using P.yg),
          (hmX a⁻¹).mpr (by simpa using P.x1),
          (hmY a⁻¹).mpr (by simpa using P.y1),
          by rw [preserve]; exact P.nz, ?_, ?_⟩
  · intro x hx y hy
    rw [← at_mul, ← at_mul, preserve]
    exact P.top _ ((hmX x).mp hx) _ ((hmY y).mp hy)
  · intro x hx y hy
    obtain ⟨k, hk, kx, ky⟩ := P.bad _ ((hmX x).mp hx) _ ((hmY y).mp hy)
    exact ⟨k, hk, (hmX _).mpr (by rwa [mul_assoc]), (hmY _).mpr (by rwa [mul_assoc])⟩

/-- `siginvChange` scales `(1, t), (u, 1)` to `(1, -μ * t), (-l * u, 1)`. -/
lemma rays_siginv {t u : ℂ} (h : Rays frame t u) :
    Rays frame (-μ * t) (-l * u) := by
  obtain ⟨X, Y, P⟩ := h
  have ha : (siginvChange model_ρ).σ frame.a = frame.a := by
    change siginvHom (gen r s false) = gen r s false
    simp [siginvHom, mkEndo_gen_a, val, ev, letter]
  let e : Change model frame.a frame.a := (siginvChange model_ρ).toChange ha
  have hQ := makeRays frame (P.transfer e)
  have hRp : e.R (1, t) = (1, -μ * t) := by
    change Boundary.act matSiginv (1, t) = (1, -μ * t)
    apply Prod.ext <;> simp [Boundary.act, matSiginv, diag]
  have hRq : e.R (u, 1) = (u, -μ) := by
    change Boundary.act matSiginv (u, 1) = (u, -μ)
    apply Prod.ext <;> simp [Boundary.act, matSiginv, diag]
  have hμ_ne : (-μ : ℂ) ≠ 0 := by
    intro h0
    have h1 : l * μ = 1 := l_mul_μ
    rw [neg_eq_zero.mp h0, mul_zero] at h1
    exact zero_ne_one h1
  have hu_eq : u / (-μ) = -l * u := by
    rw [div_eq_iff hμ_ne]
    linear_combination -u * l_mul_μ
  rw [hRp, hRq] at hQ
  simpa [div_one, hu_eq] using hQ

/-- Exact involution on `Rays frame`: `(t, u) ↦ (-u, -t)` via right-shift by `a⁻¹`, `invAuto`,
`Peak.swap`, and `siginvAuto²`. -/
theorem rays_neg_swap {t u : ℂ} (h : Rays frame t u) :
    Rays frame (-u) (-t) := by
  obtain ⟨X, Y, P⟩ := h
  have h1 := peak_shift_inv P
  have hinv_a : (invChange model_ρ).σ frame.a⁻¹ = frame.a := by
    change invAuto (gen r s false)⁻¹ = gen r s false
    rw [map_inv]
    have ha : invAuto (gen r s false) = (gen r s false)⁻¹ := by
      change invHom (gen r s false) = _
      simp [invHom, mkEndo_gen_a, val, ev, letter]
    rw [ha, inv_inv]
  let e : Change model frame.a⁻¹ frame.a := (invChange model_ρ).toChange hinv_a
  have hP2 := (h1.transfer e).swap
  have hAp : atG model frame.a (1, t) = (l, μ * t) := by
    change Boundary.act (Rep.ρ (gen r s false)) (1, t) = (l, μ * t)
    rw [ρ_gen_a]
    apply Prod.ext <;> simp [Boundary.act, matA, diag]
  have hAq : atG model frame.a (u, 1) = (l * u, μ) := by
    change Boundary.act (Rep.ρ (gen r s false)) (u, 1) = (l * u, μ)
    rw [ρ_gen_a]
    apply Prod.ext <;> simp [Boundary.act, matA, diag]
  have hRp : e.R (atG model frame.a (1, t)) = (μ * t, -l) := by
    rw [hAp]
    change Boundary.act matInv (l, μ * t) = (μ * t, -l)
    apply Prod.ext <;> simp [Boundary.act, matInv]
  have hRq : e.R (atG model frame.a (u, 1)) = (μ, -l * u) := by
    rw [hAq]
    change Boundary.act matInv (l * u, μ) = (μ, -l * u)
    apply Prod.ext <;> simp [Boundary.act, matInv]
  have hR := makeRays frame hP2
  rw [hRp, hRq] at hR
  have hl_ne : l ≠ 0 := by
    intro h0; have h1 := l_mul_μ; rw [h0, zero_mul] at h1; exact zero_ne_one h1
  have hμ_ne : μ ≠ 0 := by
    intro h0; have h1 := l_mul_μ; rw [h0, mul_zero] at h1; exact zero_ne_one h1
  have ht_eq : (-l * u) / μ = -(l ^ 2 * u) := by
    rw [div_eq_iff hμ_ne]; linear_combination l * u * l_mul_μ
  have hu_eq : (μ * t) / (-l) = -(μ ^ 2 * t) := by
    rw [div_eq_iff (neg_ne_zero.mpr hl_ne)]; linear_combination -μ * t * l_mul_μ
  rw [ht_eq, hu_eq] at hR
  have hR2 := rays_siginv (rays_siginv hR)
  have ht2 : -μ * (-μ * -(l ^ 2 * u)) = -u := by
    linear_combination -u * (l * μ + 1) * l_mul_μ
  have hu2 : -l * (-l * -(μ ^ 2 * t)) = -t := by
    linear_combination -t * (l * μ + 1) * l_mul_μ
  rwa [ht2, hu2] at hR2

/-- Half of `Region` modulo the exact `invAuto` + `siginvAuto` + `Peak.swap` symmetry. -/
def HalfRegion (t u : ℂ) : Prop :=
  Region t u ∧ (‖u‖ ≤ ‖t‖ ∨ (1 ≤ ‖u‖ ∧ ‖u‖ ≤ ‖l‖ * ‖t‖))

/-- Reduction of `¬ UniqueProds Γ` to the half-region `HalfRegion`. -/
theorem compact_half (bad : ¬ UniqueProds Γ) :
    ∃ t u, Rays frame t u ∧ HalfRegion t u := by
  obtain ⟨t, u, ⟨X, Y, P⟩, htu⟩ := firstRays frame bad
  have hp := norm_pos_iff.mpr (show t ≠ 0 from (frame.coords P).2)
  have hL : 1 < ‖frame.l‖ := by linarith [frame.big]
  obtain ⟨k, low, high⟩ := exists_mem_Ico_zpow (inv_pos.mpr hp) hL
  obtain ⟨e, d, hd, h⟩ := frame.powers k
  have ha : 0 < ‖d‖ := by rw [hd]; exact zpow_pos (by linarith) _
  have h' := makeRays frame (P.transfer e)
  rw [h, h] at h'
  simp only [mul_one, div_one] at h'
  set t0 := d * t
  set u0 := u / d
  have hlt0 : 1 ≤ ‖l‖ * ‖t0‖ := by
    change 1 ≤ ‖frame.l‖ * ‖d * t‖
    rw [norm_mul, hd]
    rw [zpow_add₀ (by linarith : ‖frame.l‖ ≠ 0), zpow_one] at high
    have key := (inv_lt_iff_one_lt_mul₀ hp).mp high
    linarith
  have ht0_le : ‖t0‖ ≤ 1 := by
    change ‖d * t‖ ≤ 1
    rw [norm_mul, hd]
    simpa [ne_of_gt hp] using mul_le_mul_of_nonneg_right low hp.le
  have htu0 : ‖t0 * u0‖ ≤ 1 := by
    change ‖d * t * (u / d)‖ ≤ 1
    rw [show d * t * (u / d) = t * u by field_simp [norm_pos_iff.mp ha]]
    exact htu
  have hreg0 : Region t0 u0 := restrict frame t0 u0 h' hlt0 ht0_le htu0
  by_cases h1 : ‖u0‖ ≤ ‖t0‖
  · exact ⟨t0, u0, h', ⟨hreg0, Or.inl h1⟩⟩
  · push Not at h1
    by_cases h2 : ‖u0‖ ≤ 1
    · have hswap := rays_neg_swap h'
      have hlt1 : 1 ≤ ‖frame.l‖ * ‖-u0‖ := by
        rw [norm_neg]; exact le_trans hlt0 (mul_le_mul_of_nonneg_left h1.le (norm_nonneg _))
      have ht1 : ‖-u0‖ ≤ 1 := by rw [norm_neg]; exact h2
      have htu1 : ‖(-u0) * (-t0)‖ ≤ 1 := by simpa [mul_comm] using htu0
      refine ⟨-u0, -t0, hswap, ⟨restrict frame _ _ hswap hlt1 ht1 htu1, Or.inl ?_⟩⟩
      rw [norm_neg, norm_neg]; exact h1.le
    · push Not at h2
      by_cases h3 : ‖u0‖ ≤ ‖l‖ * ‖t0‖
      · exact ⟨t0, u0, h', ⟨hreg0, Or.inr ⟨h2.le, h3⟩⟩⟩
      · push Not at h3
        have hstep := rays_siginv (rays_neg_swap h')
        have hμ_norm : ‖μ‖ * ‖l‖ = 1 := by
          rw [← norm_mul, mul_comm, l_mul_μ, norm_one]
        have hl_pos : 0 < ‖l‖ := lt_trans (by norm_num) l_norm_big
        have ht2_norm : ‖-μ * -u0‖ = ‖μ‖ * ‖u0‖ := by simp
        have hu2_norm : ‖-l * -t0‖ = ‖l‖ * ‖t0‖ := by simp
        have hlt2 : 1 ≤ ‖frame.l‖ * ‖-μ * -u0‖ := by
          change 1 ≤ ‖l‖ * ‖-μ * -u0‖
          rw [ht2_norm, ← mul_assoc, mul_comm ‖l‖ ‖μ‖, hμ_norm, one_mul]
          exact h2.le
        have hu0_le_l : ‖u0‖ ≤ ‖l‖ := by
          rw [norm_mul] at htu0
          have ht0_pos : 0 < ‖t0‖ := by linarith [hreg0.1]
          nlinarith [mul_le_mul_of_nonneg_left htu0 hl_pos.le,
                     mul_le_mul_of_nonneg_right hlt0 (norm_nonneg u0)]
        have ht2_le : ‖-μ * -u0‖ ≤ 1 := by
          rw [ht2_norm]
          have hmul := mul_le_mul_of_nonneg_left hu0_le_l (norm_nonneg μ)
          rwa [hμ_norm] at hmul
        have htu2 : ‖(-μ * -u0) * (-l * -t0)‖ ≤ 1 := by
          have heq : (-μ * -u0) * (-l * -t0) = t0 * u0 := by
            linear_combination t0 * u0 * l_mul_μ
          rw [heq]; exact htu0
        refine ⟨-μ * -u0, -l * -t0, hstep, ⟨restrict frame _ _ hstep hlt2 ht2_le htu2, Or.inr ⟨?_, ?_⟩⟩⟩
        · rw [hu2_norm]; exact hlt0
        · rw [hu2_norm, ht2_norm, ← mul_assoc, mul_comm ‖l‖ ‖μ‖, hμ_norm, one_mul]
          exact h3.le

/-! ## Part 2: Exact Bloch-sphere / orthonormal-basis cluster pruning inequalities -/

local notation "cc" => starRingEnd ℂ

/-- Orthonormal partner of a vector `v ∈ ℂ²`: `perp (a, b) = (b̄, -ā)`. -/
def perp (v : Vec) : Vec := (cc v.2, -cc v.1)

lemma sq_perp (v : Vec) : Boundary.sq (perp v) = Boundary.sq v := by
  simp only [perp, Boundary.sq, normSq_neg, normSq_conj]
  ring

lemma size_perp (v : Vec) : size (perp v) = size v := by
  simp only [size, sq_perp]

/-- Exact orthonormal expansion `x = ⟨x, v⟩ v + (x ∧ v) v^⊥` for any unit vector `v ∈ ℂ²`. -/
lemma ortho_expand (v x : Vec) (hv : Boundary.sq v = 1) :
    x = scale (dot x v) v + scale (wedge x v) (perp v) := by
  have h1 : v.1 * cc v.1 + v.2 * cc v.2 = 1 := by
    rw [mul_conj, mul_conj]
    have : ((normSq v.1 + normSq v.2 : ℝ) : ℂ) = (1 : ℂ) := by
      exact_mod_cast hv
    simpa [Boundary.sq] using this
  apply Prod.ext
  · simp only [Prod.fst_add, scale, dot, wedge, perp]
    linear_combination -x.1 * h1
  · simp only [Prod.snd_add, scale, dot, wedge, perp]
    linear_combination -x.2 * h1

lemma act_add (m : Mat) (x y : Vec) : Boundary.act m (x + y) = Boundary.act m x + Boundary.act m y := by
  apply Prod.ext <;> (simp only [Boundary.act, Prod.fst_add, Prod.snd_add]; ring)

lemma act_scale (m : Mat) (c : ℂ) (x : Vec) :
    Boundary.act m (scale c x) = scale c (Boundary.act m x) := by
  apply Prod.ext <;> (simp only [Boundary.act, scale]; ring)

/-- Right singular-vector ("Bloch-sphere") cluster lower bound on `‖M x‖`:
if `v₀` is a unit vector (`sq v₀ = 1`) and a cluster `C` satisfies `A ≤ ‖M v₀^⊥‖` and
`‖M v₀‖ ≤ B` for every `M ∈ C`, then `A * ‖x ∧ v₀‖ - B * ‖⟨x, v₀⟩‖ ≤ ‖M x‖` for all `M ∈ C`. -/
theorem bloch_norm_lb (m : Mat) (v₀ x : Vec) (hv : Boundary.sq v₀ = 1) :
    size (Boundary.act m (perp v₀)) * ‖wedge x v₀‖ - size (Boundary.act m v₀) * ‖dot x v₀‖ ≤
      size (Boundary.act m x) := by
  have hexp : Boundary.act m (scale (wedge x v₀) (perp v₀)) =
      Boundary.act m x + scale (-dot x v₀) (Boundary.act m v₀) := by
    have h := congrArg (Boundary.act m) (ortho_expand v₀ x hv)
    rw [act_add, act_scale, act_scale] at h
    rw [act_scale]
    apply Prod.ext
    · have h1 := congrArg Prod.fst h
      simp only [Prod.fst_add, scale] at h1 ⊢
      linear_combination -h1
    · have h2 := congrArg Prod.snd h
      simp only [Prod.snd_add, scale] at h2 ⊢
      linear_combination -h2
  have htri := Boundary.triangle (Boundary.act m x) (scale (-dot x v₀) (Boundary.act m v₀))
  rw [← hexp, act_scale, Boundary.size_scale, Boundary.size_scale, norm_neg] at htri
  linarith

/-- Dual left/right singular-vector cluster lower bound on `‖wedge (M x) c‖`:
for unit vectors `v₀, w₀ ∈ ℂ²`, every matrix `M` satisfies
`‖⟨M v₀^⊥, w₀⟩‖ * ‖x ∧ v₀‖ * ‖w₀ ∧ c‖ - (‖(M v₀^⊥) ∧ w₀‖ * ‖x ∧ v₀‖ + ‖M v₀‖ * ‖⟨x, v₀⟩‖) * ‖c‖ ≤ ‖(M x) ∧ c‖`. -/
theorem bloch_wedge_lb (m : Mat) (v₀ w₀ x c : Vec)
    (hv : Boundary.sq v₀ = 1) (hw : Boundary.sq w₀ = 1) :
    ‖dot (Boundary.act m (perp v₀)) w₀‖ * ‖wedge x v₀‖ * ‖wedge w₀ c‖ -
      (‖wedge (Boundary.act m (perp v₀)) w₀‖ * ‖wedge x v₀‖ + size (Boundary.act m v₀) * ‖dot x v₀‖) * size c ≤
      ‖wedge (Boundary.act m x) c‖ := by
  have hmx : Boundary.act m x =
      scale (dot x v₀) (Boundary.act m v₀) +
      scale (wedge x v₀) (scale (dot (Boundary.act m (perp v₀)) w₀) w₀ +
                          scale (wedge (Boundary.act m (perp v₀)) w₀) (perp w₀)) := by
    conv_lhs => rw [ortho_expand v₀ x hv]
    rw [act_add, act_scale, act_scale, ← ortho_expand w₀ (Boundary.act m (perp v₀)) hw]
  have hwedge : wedge (Boundary.act m x) c =
      dot x v₀ * wedge (Boundary.act m v₀) c +
      wedge x v₀ * (dot (Boundary.act m (perp v₀)) w₀ * wedge w₀ c +
                    wedge (Boundary.act m (perp v₀)) w₀ * wedge (perp w₀) c) := by
    rw [hmx]
    simp only [wedge, scale, Prod.fst_add, Prod.snd_add]
    ring
  set main := wedge x v₀ * (dot (Boundary.act m (perp v₀)) w₀ * wedge w₀ c)
  set err1 := dot x v₀ * wedge (Boundary.act m v₀) c
  set err2 := wedge x v₀ * (wedge (Boundary.act m (perp v₀)) w₀ * wedge (perp w₀) c)
  have hid : main = wedge (Boundary.act m x) c + (-err1) + (-err2) := by
    rw [hwedge]; dsimp [main, err1, err2]; ring
  have htri : ‖main‖ ≤ ‖wedge (Boundary.act m x) c‖ + ‖err1‖ + ‖err2‖ := by
    have h1 := norm_add_le (wedge (Boundary.act m x) c + -err1) (-err2)
    have h2 := norm_add_le (wedge (Boundary.act m x) c) (-err1)
    rw [← hid, norm_neg] at h1
    rw [norm_neg] at h2
    linarith
  have hmain : ‖main‖ = ‖dot (Boundary.act m (perp v₀)) w₀‖ * ‖wedge x v₀‖ * ‖wedge w₀ c‖ := by
    dsimp [main]; rw [norm_mul, norm_mul]; ring
  have herr1 : ‖err1‖ ≤ size (Boundary.act m v₀) * ‖dot x v₀‖ * size c := by
    dsimp [err1]; rw [norm_mul]
    have hdet := det_le (Boundary.act m v₀) c
    have := mul_le_mul_of_nonneg_left hdet (norm_nonneg (dot x v₀))
    linarith
  have herr2 : ‖err2‖ ≤ ‖wedge (Boundary.act m (perp v₀)) w₀‖ * ‖wedge x v₀‖ * size c := by
    dsimp [err2]; rw [norm_mul, norm_mul]
    have hdet : ‖wedge (perp w₀) c‖ ≤ size c := by
      have h1 := det_le (perp w₀) c
      have h2 : size (perp w₀) = 1 := by rw [size_perp, size, hw, Real.sqrt_one]
      simpa [h2] using h1
    have hnn : 0 ≤ ‖wedge x v₀‖ * ‖wedge (Boundary.act m (perp v₀)) w₀‖ :=
      mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have := mul_le_mul_of_nonneg_left hdet hnn
    linarith
  linarith

end Symmetry

end M036.CoverBase
end
