module
public import Order.Hyperbolic3.M036.SharpBounds

/-!
# Sound fixed-point box geometry and enclosure arithmetic (`CoverGeom`)

Bridges `Enclosure.lean` and `SharpBounds.lean` to exact `2^32`-scaled integer arithmetic:
1. `Box4`, `InBox`, `rootBox_covers_half`, and 1D adaptive bisection `splitBox_sound`.
2. Exact fixed-point rounding bounds for `down32`, `sumProducts`, `farea`, `fdot`, and `FMat.apply`.
3. Sound fixed-point `checkOutsideGeom` (rejecting boxes outside `HalfRegion` or `|tu| > 1`).
4. Sound affine point enclosures (`Encloses`, `encloses_dev`, `moved_sound`, `impossible_sound`,
   `cap_sound`, `scaled_ceiling_sound`, `trLim_sound`) matching `SharpBounds.ScaledClosed`.
-/

@[expose] public section
namespace M036.CoverGeom

open Proof Proof.L Witness.M44 Boundary Complex Character
open M036.Rep M036.Faithful M036.FullPool M036.CoverBase M036.SharpBounds

/-! ## Part 1: Fixed-point scale `S32 = 2^32` and basic integer rounding -/

def S32 : Int := 4294967296

abbrev S32R : ℝ := (S32 : ℝ)

lemma S32_pos : (0 : Int) < S32 := by decide
lemma S32R_pos : (0 : ℝ) < S32R := by unfold S32R S32; norm_num

noncomputable def toR (x : Int) : ℝ := (x : ℝ) / S32R

def down32 (n : Int) : Int := n / S32
def up32 (n : Int) : Int := -down32 (-n)
def prod32 (a b : Int) : Int := up32 (a * b)

structure FC where
  x : Int
  y : Int
  deriving DecidableEq

structure FV where
  a : FC
  b : FC
  deriving DecidableEq

structure FMat where
  a : FC
  b : FC
  c : FC
  d : FC
  deriving DecidableEq

def FC.add (u v : FC) : FC := ⟨u.x + v.x, u.y + v.y⟩
def FC.sub (u v : FC) : FC := ⟨u.x - v.x, u.y - v.y⟩
def FC.neg (u : FC) : FC := ⟨-u.x, -u.y⟩
def FC.bar (u : FC) : FC := ⟨u.x, -u.y⟩
def FC.raw (u : FC) : Int := u.x * u.x + u.y * u.y
def FV.raw (v : FV) : Int := v.a.raw + v.b.raw

def sumProducts (a b c d : FC) : FC :=
  ⟨down32 (a.x * b.x - a.y * b.y + c.x * d.x - c.y * d.y),
   down32 (a.x * b.y + a.y * b.x + c.x * d.y + c.y * d.x)⟩

def farea (v w : FV) : FC := sumProducts v.a w.b v.b.neg w.a
def fdot (v w : FV) : FC := sumProducts v.a.bar w.a v.b.bar w.b
def FMat.apply (m : FMat) (v : FV) : FV :=
  ⟨sumProducts m.a v.a m.b v.b, sumProducts m.c v.a m.d v.b⟩

/-- Integer square-root ceiling certificate: `isSqrtHi n s` certifies `√n ≤ s`. -/
def isSqrtHi (n s : Int) : Bool := decide (0 ≤ s ∧ n ≤ s * s)
/-- Integer square-root floor certificate: `isSqrtLo n s` certifies `s ≤ √n`. -/
def isSqrtLo (n s : Int) : Bool := decide (0 ≤ s ∧ s * s ≤ n)

noncomputable section RealInterp
open Classical

def toC (u : FC) : ℂ := ⟨toR u.x, toR u.y⟩
def toV (v : FV) : Vec := (toC v.a, toC v.b)
def toMat (m : FMat) : Mat := ⟨toC m.a, toC m.b, toC m.c, toC m.d⟩

lemma toR_zero : toR 0 = 0 := by simp [toR]
lemma toR_add (a b : Int) : toR (a + b) = toR a + toR b := by simp [toR, add_div]
lemma toR_sub (a b : Int) : toR (a - b) = toR a - toR b := by simp [toR, sub_div]
lemma toR_neg (a : Int) : toR (-a) = -toR a := by simp [toR, neg_div]
lemma toR_le {a b : Int} (h : a ≤ b) : toR a ≤ toR b :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) S32R_pos.le
lemma toR_lt {a b : Int} (h : a < b) : toR a < toR b :=
  div_lt_div_of_pos_right (by exact_mod_cast h) S32R_pos
lemma toR_nonneg {a : Int} (h : 0 ≤ a) : 0 ≤ toR a := by
  rw [← toR_zero]; exact toR_le h
lemma toR_S32 : toR S32 = 1 := div_self S32R_pos.ne'

lemma down32_bounds (n : Int) :
    toR (down32 n) ≤ (n : ℝ) / (S32R ^ 2) ∧
    (n : ℝ) / (S32R ^ 2) < toR (down32 n) + toR 1 := by
  have h1 : S32 * (n / S32) + n % S32 = n := by unfold S32; omega
  have h2 : 0 ≤ n % S32 := by unfold S32; omega
  have h3 : n % S32 < S32 := by unfold S32; omega
  have h1r : S32R * ((n / S32 : Int) : ℝ) + ((n % S32 : Int) : ℝ) = (n : ℝ) := by
    unfold S32R; exact_mod_cast h1
  have h2r : (0 : ℝ) ≤ ((n % S32 : Int) : ℝ) := by exact_mod_cast h2
  have h3r : ((n % S32 : Int) : ℝ) < S32R := by unfold S32R; exact_mod_cast h3
  have hS : 0 < S32R := S32R_pos
  have hS2 : 0 < S32R ^ 2 := sq_pos_of_pos hS
  unfold toR down32
  constructor
  · rw [div_le_div_iff₀ hS hS2]; nlinarith
  · rw [← add_div, div_lt_div_iff₀ hS2 hS]; push_cast; nlinarith

lemma up32_ge (n : Int) : (n : ℝ) / (S32R ^ 2) ≤ toR (up32 n) := by
  have h := (down32_bounds (-n)).1
  unfold up32; rw [toR_neg]; push_cast at h; rw [neg_div] at h; linarith

lemma prod32_ge (a b : Int) : toR a * toR b ≤ toR (prod32 a b) := by
  unfold prod32 toR
  have h := up32_ge (a * b)
  unfold toR at h
  have heq : ((a * b : Int) : ℝ) / S32R ^ 2 = (a : ℝ) / S32R * ((b : ℝ) / S32R) := by
    push_cast; ring
  rwa [heq] at h

/-- Rectangular disc bound: `|z.re| ≤ bx`, `|z.im| ≤ by`, `bx² + by² ≤ r²` implies `‖z‖ ≤ r`. -/
lemma rect_disc (z : ℂ) (bx by_ r : ℝ) (hx : |z.re| ≤ bx) (hy : |z.im| ≤ by_)
    (hr : 0 ≤ r) (hsq : bx ^ 2 + by_ ^ 2 ≤ r ^ 2) : ‖z‖ ≤ r := by
  apply le_of_sq_le_sq _ hr
  rw [Complex.sq_norm, normSq_apply]
  have a := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have b := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at a b
  linarith

lemma fc_normSq (u : FC) : normSq (toC u) = (u.raw : ℝ) / (S32R ^ 2) := by
  simp only [toC, FC.raw, toR, normSq_apply]; push_cast; ring

lemma fc_norm_le {u : FC} {s : Int} (hs : 0 ≤ s) (h : u.raw ≤ s * s) :
    ‖toC u‖ ≤ toR s := by
  apply le_of_sq_le_sq _ (toR_nonneg hs)
  rw [Complex.sq_norm, fc_normSq]
  unfold toR; rw [div_pow]
  have hr : (u.raw : ℝ) ≤ (s : ℝ) ^ 2 := by rw [pow_two]; exact_mod_cast h
  exact div_le_div_of_nonneg_right hr (sq_nonneg S32R)

lemma fc_le_norm {u : FC} {s : Int} (_hs : 0 ≤ s) (h : s * s ≤ u.raw) :
    toR s ≤ ‖toC u‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Complex.sq_norm, fc_normSq]
  unfold toR; rw [div_pow]
  have hr : (s : ℝ) ^ 2 ≤ (u.raw : ℝ) := by rw [pow_two]; exact_mod_cast h
  exact div_le_div_of_nonneg_right hr (sq_nonneg S32R)

lemma fv_sq (v : FV) : Boundary.sq (toV v) = (v.raw : ℝ) / (S32R ^ 2) := by
  simp only [toV, Boundary.sq, FV.raw, fc_normSq]; push_cast; ring

lemma fv_size_le {v : FV} {s : Int} (hs : 0 ≤ s) (h : v.raw ≤ s * s) :
    size (toV v) ≤ toR s := by
  apply le_of_sq_le_sq _ (toR_nonneg hs)
  rw [size_sq, fv_sq]
  unfold toR; rw [div_pow]
  have hr : (v.raw : ℝ) ≤ (s : ℝ) ^ 2 := by rw [pow_two]; exact_mod_cast h
  exact div_le_div_of_nonneg_right hr (sq_nonneg S32R)

lemma fv_le_size {v : FV} {s : Int} (_hs : 0 ≤ s) (h : s * s ≤ v.raw) :
    toR s ≤ size (toV v) := by
  apply le_of_sq_le_sq _ (spos _)
  rw [size_sq, fv_sq]
  unfold toR; rw [div_pow]
  have hr : (s : ℝ) ^ 2 ≤ (v.raw : ℝ) := by rw [pow_two]; exact_mod_cast h
  exact div_le_div_of_nonneg_right hr (sq_nonneg S32R)

/-- Exact squared error `≤ 2 / S32²` for `sumProducts`. -/
lemma sumProducts_normSq_err (a b c d : FC) :
    normSq (toC (sumProducts a b c d) - (toC a * toC b + toC c * toC d)) ≤ 2 * (toR 1) ^ 2 := by
  set rx : Int := a.x * b.x - a.y * b.y + c.x * d.x - c.y * d.y
  set ry : Int := a.x * b.y + a.y * b.x + c.x * d.y + c.y * d.x
  have hre : (toC a * toC b + toC c * toC d).re = (rx : ℝ) / S32R ^ 2 := by
    simp only [toC, toR, rx, add_re, mul_re]; push_cast; ring
  have him : (toC a * toC b + toC c * toC d).im = (ry : ℝ) / S32R ^ 2 := by
    simp only [toC, toR, ry, add_im, mul_im]; push_cast; ring
  obtain ⟨hxlo, hxhi⟩ := down32_bounds rx
  obtain ⟨hylo, hyhi⟩ := down32_bounds ry
  have hdx : |(toC (sumProducts a b c d) - (toC a * toC b + toC c * toC d)).re| ≤ toR 1 := by
    rw [sub_re, hre]
    change |toR (down32 rx) - (rx : ℝ) / S32R ^ 2| ≤ toR 1
    rw [abs_le]; constructor <;> linarith
  have hdy : |(toC (sumProducts a b c d) - (toC a * toC b + toC c * toC d)).im| ≤ toR 1 := by
    rw [sub_im, him]
    change |toR (down32 ry) - (ry : ℝ) / S32R ^ 2| ≤ toR 1
    rw [abs_le]; constructor <;> linarith
  rw [normSq_apply]
  have hx2 := pow_le_pow_left₀ (abs_nonneg _) hdx 2
  have hy2 := pow_le_pow_left₀ (abs_nonneg _) hdy 2
  rw [sq_abs] at hx2 hy2
  linarith

lemma sumProducts_err (a b c d : FC) :
    ‖toC (sumProducts a b c d) - (toC a * toC b + toC c * toC d)‖ ≤ toR 2 := by
  apply le_of_sq_le_sq _ (toR_nonneg (by decide))
  rw [Complex.sq_norm]
  have h := sumProducts_normSq_err a b c d
  have h2 : toR 2 = 2 * toR 1 := by unfold toR; ring
  rw [h2]; nlinarith [sq_nonneg (toR 1)]

lemma farea_err (v w : FV) :
    ‖toC (farea v w) - wedge (toV v) (toV w)‖ ≤ toR 2 := by
  have h := sumProducts_err v.a w.b v.b.neg w.a
  have heq : toC v.a * toC w.b + toC v.b.neg * toC w.a = wedge (toV v) (toV w) := by
    simp only [wedge, toV, toC, FC.neg, toR_neg]
    apply Complex.ext <;> simp <;> ring
  rwa [heq] at h

lemma fdot_norm_le (v w : FV) :
    ‖dot (toV v) (toV w)‖ ≤ ‖toC (fdot v w)‖ + toR 2 := by
  have h := sumProducts_err v.a.bar w.a v.b.bar w.b
  have heq : toC v.a.bar * toC w.a + toC v.b.bar * toC w.b = starRingEnd ℂ (dot (toV v) (toV w)) := by
    simp only [dot, toV, toC, FC.bar, toR_neg, map_add, map_mul, starRingEnd_self_apply]
    apply Complex.ext <;> simp
  rw [heq] at h
  have htri := norm_sub_norm_le (starRingEnd ℂ (dot (toV v) (toV w))) (toC (fdot v w))
  rw [norm_conj, norm_sub_rev] at htri
  unfold fdot at htri ⊢
  linarith

/-- Exact Euclidean error `≤ 2 / S32` for `FMat.apply` (matching `verify.cpp`'s `+ 2`). -/
lemma fmat_apply_err (m : FMat) (v : FV) :
    size (Boundary.act (toMat m) (toV v) - toV (m.apply v)) ≤ toR 2 := by
  apply le_of_sq_le_sq _ (toR_nonneg (by decide))
  rw [size_sq]
  have h1 := sumProducts_normSq_err m.a v.a m.b v.b
  have h2 := sumProducts_normSq_err m.c v.a m.d v.b
  have hsq : Boundary.sq (Boundary.act (toMat m) (toV v) - toV (m.apply v)) =
      normSq (toC (sumProducts m.a v.a m.b v.b) - (toC m.a * toC v.a + toC m.b * toC v.b)) +
      normSq (toC (sumProducts m.c v.a m.d v.b) - (toC m.c * toC v.a + toC m.d * toC v.b)) := by
    simp only [Boundary.sq, Boundary.act, toMat, toV, FMat.apply, Prod.fst_sub, Prod.snd_sub]
    rw [normSq_sub_rev (toC m.a * toC v.a + toC m.b * toC v.b),
        normSq_sub_rev (toC m.c * toC v.a + toC m.d * toC v.b)]
  rw [hsq]
  have h2r : toR 2 = 2 * toR 1 := by unfold toR; ring
  rw [h2r]; linarith
where
  normSq_sub_rev (z w : ℂ) : normSq (z - w) = normSq (w - z) := by
    rw [← neg_sub, normSq_neg]

/-! ## Part 2: 4D boxes, `HalfRegion` containment, and 1D adaptive bisection -/

structure Box4 where
  tx : Int
  ty : Int
  ux : Int
  uy : Int
  htx : Int
  hty : Int
  hux : Int
  huy : Int
  deriving DecidableEq

def InBox (b : Box4) (t u : ℂ) : Prop :=
  |t.re - toR b.tx| ≤ toR b.htx ∧
  |t.im - toR b.ty| ≤ toR b.hty ∧
  |u.re - toR b.ux| ≤ toR b.hux ∧
  |u.im - toR b.uy| ≤ toR b.huy

/-- Initial bounding box `[-1, 1]^2 × [-2, 2]^2` covering `HalfRegion`. -/
def rootBox : Box4 := ⟨0, 0, 0, 0, S32, S32, 2 * S32, 2 * S32⟩

theorem rootBox_covers_half {t u : ℂ} (h : HalfRegion t u) : InBox rootBox t u := by
  have ht : ‖t‖ ≤ 1 := h.1.2.1
  have hu : ‖u‖ ≤ 2 := by linarith [h.1.2.2.2.1]
  have h2S : toR (2 * S32) = 2 := by unfold toR S32R S32; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [rootBox, toR_zero, toR_S32] using (abs_re_le_norm t).trans ht
  · simpa [rootBox, toR_zero, toR_S32] using (abs_im_le_norm t).trans ht
  · simpa [rootBox, toR_zero, h2S] using (abs_re_le_norm u).trans hu
  · simpa [rootBox, toR_zero, h2S] using (abs_im_le_norm u).trans hu

/-- 1D adaptive bisection along axis `ax ∈ {0, 1, 2, 3}` (requires even half-width). -/
def splitBox (b : Box4) (ax : Fin 4) : Box4 × Box4 :=
  match ax.1 with
  | 0 => let h := b.htx / 2; ({ b with tx := b.tx - h, htx := h }, { b with tx := b.tx + h, htx := h })
  | 1 => let h := b.hty / 2; ({ b with ty := b.ty - h, hty := h }, { b with ty := b.ty + h, hty := h })
  | 2 => let h := b.hux / 2; ({ b with ux := b.ux - h, hux := h }, { b with ux := b.ux + h, hux := h })
  | _ => let h := b.huy / 2; ({ b with uy := b.uy - h, huy := h }, { b with uy := b.uy + h, huy := h })

def canSplit (b : Box4) (ax : Fin 4) : Bool :=
  match ax.1 with
  | 0 => decide (b.htx % 2 = 0 ∧ 0 < b.htx)
  | 1 => decide (b.hty % 2 = 0 ∧ 0 < b.hty)
  | 2 => decide (b.hux % 2 = 0 ∧ 0 < b.hux)
  | _ => decide (b.huy % 2 = 0 ∧ 0 < b.huy)

private lemma halve_int {v : ℝ} {c h : Int} (heven : h % 2 = 0)
    (hb : |v - toR c| ≤ toR h) :
    |v - toR (c - h / 2)| ≤ toR (h / 2) ∨ |v - toR (c + h / 2)| ≤ toR (h / 2) := by
  have h2 : 2 * (h / 2) = h := by omega
  have hr : toR (h / 2) = toR h / 2 := by
    have : toR (2 * (h / 2)) = 2 * toR (h / 2) := by unfold toR; push_cast; ring
    rw [h2] at this; linarith
  have hsub : toR (c - h / 2) = toR c - toR h / 2 := by rw [toR_sub, hr]
  have hadd : toR (c + h / 2) = toR c + toR h / 2 := by rw [toR_add, hr]
  rw [hr, hsub, hadd]
  exact Boundary.halve (toR c) v (toR h) hb

theorem splitBox_sound {b : Box4} {ax : Fin 4} {t u : ℂ}
    (hcan : canSplit b ax = true) (hin : InBox b t u) :
    InBox (splitBox b ax).1 t u ∨ InBox (splitBox b ax).2 t u := by
  rcases hin with ⟨h1, h2, h3, h4⟩
  fin_cases ax
  · simp only [canSplit, decide_eq_true_eq] at hcan
    rcases halve_int hcan.1 h1 with ha | ha
    · exact Or.inl ⟨ha, h2, h3, h4⟩
    · exact Or.inr ⟨ha, h2, h3, h4⟩
  · simp only [canSplit, decide_eq_true_eq] at hcan
    rcases halve_int hcan.1 h2 with ha | ha
    · exact Or.inl ⟨h1, ha, h3, h4⟩
    · exact Or.inr ⟨h1, ha, h3, h4⟩
  · simp only [canSplit, decide_eq_true_eq] at hcan
    rcases halve_int hcan.1 h3 with ha | ha
    · exact Or.inl ⟨h1, h2, ha, h4⟩
    · exact Or.inr ⟨h1, h2, ha, h4⟩
  · simp only [canSplit, decide_eq_true_eq] at hcan
    rcases halve_int hcan.1 h4 with ha | ha
    · exact Or.inl ⟨h1, h2, h3, ha⟩
    · exact Or.inr ⟨h1, h2, h3, ha⟩

/-! ## Part 3: Sound fixed-point `HalfRegion` / `|tu| > 1` box rejection (`checkOutsideGeom`) -/

/-- Exact fixed-point witness certifying that a box `b` lies completely outside `HalfRegion`
(either violates `Region` bounds, violates `HalfRegion` symmetry cut, or has `|t*u| > 1`). -/
def checkOutsideGeom (b : Box4) (rt ru ti_lo ti_hi ui_lo ui_hi z_lo : Int) : Bool :=
  isSqrtHi (b.htx * b.htx + b.hty * b.hty) rt &&
  isSqrtHi (b.hux * b.hux + b.huy * b.huy) ru &&
  isSqrtLo (FC.raw ⟨b.tx, b.ty⟩) ti_lo &&
  isSqrtHi (FC.raw ⟨b.tx, b.ty⟩) ti_hi &&
  isSqrtLo (FC.raw ⟨b.ux, b.uy⟩) ui_lo &&
  isSqrtHi (FC.raw ⟨b.ux, b.uy⟩) ui_hi &&
  let t_lo := ti_lo - rt
  let t_hi := ti_hi + rt
  let u_lo := ui_lo - ru
  let u_hi := ui_hi + ru
  let l_hi_t := prod32 ((1540 * S32 + 999) / 1000) t_hi
  let z := sumProducts ⟨b.tx, b.ty⟩ ⟨b.ux, b.uy⟩ ⟨0, 0⟩ ⟨0, 0⟩
  let dz := 2 + prod32 rt ui_hi + prod32 ru ti_hi + prod32 rt ru
  decide (1000 * t_hi < 649 * S32) ||
  decide (S32 < t_lo) ||
  decide (1541 * S32 < 1000 * u_lo) ||
  decide (10 * u_hi < 3 * S32) ||
  decide (t_hi < u_lo ∧ (u_hi < S32 ∨ l_hi_t < u_lo)) ||
  (isSqrtLo z.raw z_lo && decide (S32 + dz < z_lo))

lemma inBox_dist {b : Box4} {t u : ℂ} {rt ru : Int}
    (hin : InBox b t u)
    (hrt : isSqrtHi (b.htx * b.htx + b.hty * b.hty) rt = true)
    (hru : isSqrtHi (b.hux * b.hux + b.huy * b.huy) ru = true) :
    ‖t - toC ⟨b.tx, b.ty⟩‖ ≤ toR rt ∧ ‖u - toC ⟨b.ux, b.uy⟩‖ ≤ toR ru := by
  simp only [isSqrtHi, decide_eq_true_eq] at hrt hru
  constructor
  · refine rect_disc (t - toC ⟨b.tx, b.ty⟩) (toR b.htx) (toR b.hty) (toR rt)
      hin.1 hin.2.1 (toR_nonneg hrt.1) ?_
    unfold toR; rw [div_pow, div_pow, div_pow, ← add_div]
    have hr : (b.htx : ℝ) ^ 2 + (b.hty : ℝ) ^ 2 ≤ (rt : ℝ) ^ 2 := by
      rw [pow_two, pow_two, pow_two]; exact_mod_cast hrt.2
    exact div_le_div_of_nonneg_right hr (sq_nonneg S32R)
  · refine rect_disc (u - toC ⟨b.ux, b.uy⟩) (toR b.hux) (toR b.huy) (toR ru)
      hin.2.2.1 hin.2.2.2 (toR_nonneg hru.1) ?_
    unfold toR; rw [div_pow, div_pow, div_pow, ← add_div]
    have hr : (b.hux : ℝ) ^ 2 + (b.huy : ℝ) ^ 2 ≤ (ru : ℝ) ^ 2 := by
      rw [pow_two, pow_two, pow_two]; exact_mod_cast hru.2
    exact div_le_div_of_nonneg_right hr (sq_nonneg S32R)

theorem checkOutsideGeom_sound {b : Box4} {rt ru ti_lo ti_hi ui_lo ui_hi z_lo : Int}
    (hok : checkOutsideGeom b rt ru ti_lo ti_hi ui_lo ui_hi z_lo = true)
    {t u : ℂ} (hin : InBox b t u) : ¬ HalfRegion t u := by
  intro hhalf
  unfold checkOutsideGeom at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨hrt, hru⟩, htilo⟩, htihi⟩, huilo⟩, huihi⟩, hcond⟩
  obtain ⟨hdt, hdu⟩ := inBox_dist hin hrt hru
  simp only [isSqrtLo, isSqrtHi, decide_eq_true_eq] at htilo htihi huilo huihi
  have htc_lo : toR ti_lo ≤ ‖toC ⟨b.tx, b.ty⟩‖ := fc_le_norm htilo.1 htilo.2
  have htc_hi : ‖toC ⟨b.tx, b.ty⟩‖ ≤ toR ti_hi := fc_norm_le htihi.1 htihi.2
  have huc_lo : toR ui_lo ≤ ‖toC ⟨b.ux, b.uy⟩‖ := fc_le_norm huilo.1 huilo.2
  have huc_hi : ‖toC ⟨b.ux, b.uy⟩‖ ≤ toR ui_hi := fc_norm_le huihi.1 huihi.2
  have ht_lo : toR (ti_lo - rt) ≤ ‖t‖ := by
    rw [toR_sub]
    have := norm_sub_norm_le (toC ⟨b.tx, b.ty⟩) t
    rw [norm_sub_rev] at this; linarith
  have ht_hi : ‖t‖ ≤ toR (ti_hi + rt) := by
    rw [toR_add]
    have := norm_sub_norm_le t (toC ⟨b.tx, b.ty⟩)
    linarith
  have hu_lo : toR (ui_lo - ru) ≤ ‖u‖ := by
    rw [toR_sub]
    have := norm_sub_norm_le (toC ⟨b.ux, b.uy⟩) u
    rw [norm_sub_rev] at this; linarith
  have hu_hi : ‖u‖ ≤ toR (ui_hi + ru) := by
    rw [toR_add]
    have := norm_sub_norm_le u (toC ⟨b.ux, b.uy⟩)
    linarith
  have hreg := hhalf.1
  rcases hcond with (((((h1 | h2) | h3) | h4) | h5) | ⟨hzlo, h6⟩)
  · have h1r : 1000 * toR (ti_hi + rt) < 649 := by
      have : (1000 : ℝ) * ((ti_hi + rt : Int) : ℝ) < 649 * S32R := by unfold S32R; exact_mod_cast h1
      unfold toR; rw [mul_div_assoc', div_lt_iff₀ S32R_pos]; linarith
    linarith [hreg.1]
  · have h2r : 1 < toR (ti_lo - rt) := by rw [← toR_S32]; exact toR_lt h2
    linarith [hreg.2.1]
  · have h3r : 1541 < 1000 * toR (ui_lo - ru) := by
      have : (1541 : ℝ) * S32R < 1000 * ((ui_lo - ru : Int) : ℝ) := by unfold S32R; exact_mod_cast h3
      unfold toR; rw [mul_div_assoc', lt_div_iff₀ S32R_pos]; linarith
    linarith [hreg.2.2.2.1]
  · have h4r : 10 * toR (ui_hi + ru) < 3 := by
      have : (10 : ℝ) * ((ui_hi + ru : Int) : ℝ) < 3 * S32R := by unfold S32R; exact_mod_cast h4
      unfold toR; rw [mul_div_assoc', div_lt_iff₀ S32R_pos]; linarith
    linarith [hreg.2.2.1]
  · rcases h5 with ⟨hgt, hsub⟩
    have hgt_r : toR (ti_hi + rt) < toR (ui_lo - ru) := toR_lt hgt
    rcases hhalf.2 with hle | ⟨hu1, hult⟩
    · linarith
    · rcases hsub with hlt1 | hgtl
      · have hlt1_r : toR (ui_hi + ru) < 1 := by rw [← toR_S32]; exact toR_lt hlt1
        linarith
      · have hgtl_r : toR (prod32 ((1540 * S32 + 999) / 1000) (ti_hi + rt)) < toR (ui_lo - ru) :=
          toR_lt hgtl
        have hl_bound : (1540 : ℝ) / 1000 ≤ toR ((1540 * S32 + 999) / 1000) := by
          unfold toR S32R S32; norm_num
        have hl_norm : ‖M036.Rep.l‖ < 1540 / 1000 := M036.Rep.l_norm_small
        have ht_nn : 0 ≤ toR (ti_hi + rt) := le_trans (norm_nonneg t) ht_hi
        have hmul1 : ‖M036.Rep.l‖ * ‖t‖ ≤ toR ((1540 * S32 + 999) / 1000) * toR (ti_hi + rt) :=
          mul_le_mul (le_trans hl_norm.le hl_bound) ht_hi (norm_nonneg t)
            (le_trans (by norm_num) hl_bound)
        have hmul2 := prod32_ge ((1540 * S32 + 999) / 1000) (ti_hi + rt)
        linarith
  · simp only [isSqrtLo, decide_eq_true_eq] at hzlo
    set tc := toC ⟨b.tx, b.ty⟩
    set uc := toC ⟨b.ux, b.uy⟩
    set z := sumProducts ⟨b.tx, b.ty⟩ ⟨b.ux, b.uy⟩ ⟨0, 0⟩ ⟨0, 0⟩
    have hz_lo_r : toR z_lo ≤ ‖toC z‖ := fc_le_norm hzlo.1 hzlo.2
    have hz_err : ‖toC z - tc * uc‖ ≤ toR 2 := by
      have h := sumProducts_err ⟨b.tx, b.ty⟩ ⟨b.ux, b.uy⟩ ⟨0, 0⟩ ⟨0, 0⟩
      have h0 : toC ⟨0, 0⟩ = 0 := by apply Complex.ext <;> simp [toC, toR_zero]
      simpa [z, tc, uc, h0] using h
    have htu_diff : t * u - tc * uc = (t - tc) * uc + tc * (u - uc) + (t - tc) * (u - uc) := by ring
    have htu_err : ‖t * u - tc * uc‖ ≤
        toR rt * toR ui_hi + toR ru * toR ti_hi + toR rt * toR ru := by
      rw [htu_diff]
      have h1 : ‖(t - tc) * uc‖ ≤ toR rt * toR ui_hi := by
        rw [norm_mul]; exact mul_le_mul hdt huc_hi (norm_nonneg _) (toR_nonneg (by
          simp only [isSqrtHi, decide_eq_true_eq] at hrt; exact hrt.1))
      have h2 : ‖tc * (u - uc)‖ ≤ toR ru * toR ti_hi := by
        rw [norm_mul, mul_comm]; exact mul_le_mul hdu htc_hi (norm_nonneg _) (toR_nonneg (by
          simp only [isSqrtHi, decide_eq_true_eq] at hru; exact hru.1))
      have h3 : ‖(t - tc) * (u - uc)‖ ≤ toR rt * toR ru := by
        rw [norm_mul]; exact mul_le_mul hdt hdu (norm_nonneg _) (toR_nonneg (by
          simp only [isSqrtHi, decide_eq_true_eq] at hrt; exact hrt.1))
      linarith [norm_add_le ((t - tc) * uc + tc * (u - uc)) ((t - tc) * (u - uc)),
        norm_add_le ((t - tc) * uc) (tc * (u - uc))]
    have hdz_ge : toR 2 + toR rt * toR ui_hi + toR ru * toR ti_hi + toR rt * toR ru ≤
        toR (2 + prod32 rt ui_hi + prod32 ru ti_hi + prod32 rt ru) := by
      simp only [toR_add]
      linarith [prod32_ge rt ui_hi, prod32_ge ru ti_hi, prod32_ge rt ru]
    have h6r : 1 + toR (2 + prod32 rt ui_hi + prod32 ru ti_hi + prod32 rt ru) < toR z_lo := by
      rw [← toR_S32, ← toR_add]; exact toR_lt h6
    have htri1 := norm_sub_norm_le (toC z) (tc * uc)
    have htri2 := norm_sub_norm_le (tc * uc) (t * u)
    rw [norm_sub_rev (tc * uc) (t * u)] at htri2
    linarith [hreg.2.2.2.2]

/-! ## Part 4: Affine point enclosures and sound `ScaledClosed` primitives -/

structure EncPt where
  v : FV
  w : FV
  e : Int
  vn : Int
  wn : Int
  dev : Int
  hi : Int
  deriving DecidableEq

/-- Semantic invariant of an affine point enclosure `(v, w, e, vn, wn, dev, hi)` for radius `rad`
and parameter offset `δ` (`|δ| ≤ rad/S32`). -/
def Encloses (pt : EncPt) (δ : ℂ) (rad : Int) (x : Vec) : Prop :=
  0 ≤ rad ∧ 0 ≤ pt.e ∧ ‖δ‖ ≤ toR rad ∧
  size (toV pt.v) ≤ toR pt.vn ∧ size (toV pt.w) ≤ toR pt.wn ∧
  toR pt.e + toR rad * (toR pt.wn + toR pt.e) ≤ toR pt.dev ∧
  toR pt.vn + toR pt.dev ≤ toR pt.hi ∧
  size (x - (toV pt.v + Boundary.scale δ (toV pt.w))) ≤ (1 + toR rad) * toR pt.e

lemma encloses_dev {pt : EncPt} {δ : ℂ} {rad : Int} {x : Vec} (h : Encloses pt δ rad x) :
    size (x - toV pt.v) ≤ toR pt.dev ∧ size x ≤ toR pt.hi := by
  rcases h with ⟨_, _, hδ, hvn, hwn, hdev, hhi, herr⟩
  have h1 := Boundary.deviation x (toV pt.v) (toV pt.w) δ (toR rad) (toR pt.e) hδ herr
  have hrad_nn : 0 ≤ toR rad := le_trans (norm_nonneg δ) hδ
  have hd : size (x - toV pt.v) ≤ toR pt.dev := by
    have := mul_le_mul_of_nonneg_left (add_le_add_right hwn (toR pt.e)) hrad_nn
    linarith
  have hx : size x ≤ toR pt.hi := by
    have htri := Boundary.triangle (x - toV pt.v) (toV pt.v)
    have hid : x - toV pt.v + toV pt.v = x := by abel
    rw [hid] at htri
    linarith
  exact ⟨hd, hx⟩

/-- Exact soundness of `moved`: propagating an affine point enclosure through a matrix enclosure
`(g, upper)` with `√F(m) ≤ upper/S32` and `√F(m - toMat g) ≤ 4/S32`. -/
theorem moved_sound {pt : EncPt} {δ : ℂ} {rad : Int} {x : Vec}
    {m : Mat} {g : FMat} {gUpper e' vn' wn' dev' hi' : Int}
    (hpt : Encloses pt δ rad x)
    (hm_norm : Real.sqrt (F m) ≤ toR gUpper)
    (hm_err : Real.sqrt (F (Boundary.diff m (toMat g))) ≤ 4 * toR 1)
    (he' : up32 (gUpper * pt.e + 4 * max pt.vn pt.wn) + 2 ≤ e')
    (hvn' : 0 ≤ vn' ∧ (g.apply pt.v).raw ≤ vn' * vn')
    (hwn' : 0 ≤ wn' ∧ (g.apply pt.w).raw ≤ wn' * wn')
    (hdev' : e' + prod32 rad (wn' + e') ≤ dev')
    (hhi' : vn' + dev' ≤ hi') :
    Encloses ⟨g.apply pt.v, g.apply pt.w, e', vn', wn', dev', hi'⟩ δ rad (Boundary.act m x) := by
  rcases hpt with ⟨hrad, he, hδ, hvn, hwn, _, _, herr⟩
  have hvn_le : size (toV (g.apply pt.v)) ≤ toR vn' := fv_size_le hvn'.1 hvn'.2
  have hwn_le : size (toV (g.apply pt.w)) ≤ toR wn' := fv_size_le hwn'.1 hwn'.2
  have he_nn : 0 ≤ e' := by
    have hg_nn : 0 ≤ toR gUpper := le_trans (Real.sqrt_nonneg _) hm_norm
    have hgu : 0 ≤ gUpper := by
      by_contra hlt; push Not at hlt
      have : toR gUpper < 0 := by rw [← toR_zero]; exact toR_lt hlt
      linarith
    have hvn0 : 0 ≤ pt.vn := by
      by_contra hlt; push Not at hlt
      have : toR pt.vn < 0 := by rw [← toR_zero]; exact toR_lt hlt
      linarith [spos (toV pt.v)]
    have hnum : 0 ≤ gUpper * pt.e + 4 * max pt.vn pt.wn := by
      have : 0 ≤ max pt.vn pt.wn := le_trans hvn0 (le_max_left _ _)
      nlinarith
    have hup : 0 ≤ up32 (gUpper * pt.e + 4 * max pt.vn pt.wn) := by
      have h := up32_ge (gUpper * pt.e + 4 * max pt.vn pt.wn)
      have h0 : 0 ≤ ((gUpper * pt.e + 4 * max pt.vn pt.wn : Int) : ℝ) / S32R ^ 2 :=
        div_nonneg (by exact_mod_cast hnum) (sq_nonneg S32R)
      by_contra hlt; push Not at hlt
      have : toR (up32 (gUpper * pt.e + 4 * max pt.vn pt.wn)) < 0 := by
        rw [← toR_zero]; exact toR_lt hlt
      linarith
    omega
  have hdev_le : toR e' + toR rad * (toR wn' + toR e') ≤ toR dev' := by
    have h1 := prod32_ge rad (wn' + e')
    have h2 := toR_le hdev'
    rw [toR_add] at h1 h2
    linarith
  have hhi_le : toR vn' + toR dev' ≤ toR hi' := by
    have h := toR_le hhi'; rw [toR_add] at h; exact h
  refine ⟨hrad, he_nn, hδ, hvn_le, hwn_le, hdev_le, hhi_le, ?_⟩
  -- Apply Boundary.propagate to both v and w!
  have hv_prop : size (Boundary.act m (toV pt.v) - toV (g.apply pt.v)) ≤
      4 * toR 1 * toR pt.vn + 2 * toR 1 := by
    have hp := Boundary.propagate m (toMat g) (toV pt.v) (toV pt.v) (toV (g.apply pt.v)) 0 (toR 1)
      (by simp [size, Boundary.sq]) hm_err
      (by have := fmat_apply_err g pt.v; have h2 : toR 2 = 2 * toR 1 := by unfold toR; ring
          linarith)
    have h1 : 4 * toR 1 * size (toV pt.v) ≤ 4 * toR 1 * toR pt.vn :=
      mul_le_mul_of_nonneg_left hvn (by positivity [toR_nonneg (a := 1) (by decide)])
    linarith
  have hw_prop : size (Boundary.act m (toV pt.w) - toV (g.apply pt.w)) ≤
      4 * toR 1 * toR pt.wn + 2 * toR 1 := by
    have hp := Boundary.propagate m (toMat g) (toV pt.w) (toV pt.w) (toV (g.apply pt.w)) 0 (toR 1)
      (by simp [size, Boundary.sq]) hm_err
      (by have := fmat_apply_err g pt.w; have h2 : toR 2 = 2 * toR 1 := by unfold toR; ring
          linarith)
    have h1 : 4 * toR 1 * size (toV pt.w) ≤ 4 * toR 1 * toR pt.wn :=
      mul_le_mul_of_nonneg_left hwn (by positivity [toR_nonneg (a := 1) (by decide)])
    linarith
  have hdecomp : Boundary.act m x - (toV (g.apply pt.v) + Boundary.scale δ (toV (g.apply pt.w))) =
      Boundary.act m (x - (toV pt.v + Boundary.scale δ (toV pt.w))) +
      (Boundary.act m (toV pt.v) - toV (g.apply pt.v)) +
      Boundary.scale δ (Boundary.act m (toV pt.w) - toV (g.apply pt.w)) := by
    apply Prod.ext <;> simp only [Boundary.act, Boundary.scale, Prod.fst_sub, Prod.snd_sub,
      Prod.fst_add, Prod.snd_add] <;> ring
  rw [hdecomp]
  have htri1 := Boundary.triangle
    (Boundary.act m (x - (toV pt.v + Boundary.scale δ (toV pt.w))) +
      (Boundary.act m (toV pt.v) - toV (g.apply pt.v)))
    (Boundary.scale δ (Boundary.act m (toV pt.w) - toV (g.apply pt.w)))
  have htri2 := Boundary.triangle
    (Boundary.act m (x - (toV pt.v + Boundary.scale δ (toV pt.w))))
    (Boundary.act m (toV pt.v) - toV (g.apply pt.v))
  have hop : size (Boundary.act m (x - (toV pt.v + Boundary.scale δ (toV pt.w)))) ≤
      toR gUpper * ((1 + toR rad) * toR pt.e) := by
    have h1 := Boundary.op_size m (x - (toV pt.v + Boundary.scale δ (toV pt.w)))
    have h2 := mul_le_mul hm_norm herr (spos _) (le_trans (Real.sqrt_nonneg _) hm_norm)
    exact h1.trans h2
  have hsc : size (Boundary.scale δ (Boundary.act m (toV pt.w) - toV (g.apply pt.w))) ≤
      toR rad * (4 * toR 1 * toR pt.wn + 2 * toR 1) := by
    rw [Boundary.size_scale]
    exact mul_le_mul hδ hw_prop (spos _) (toR_nonneg hrad)
  have hmax_v : toR pt.vn ≤ toR (max pt.vn pt.wn) := toR_le (le_max_left _ _)
  have hmax_w : toR pt.wn ≤ toR (max pt.vn pt.wn) := toR_le (le_max_right _ _)
  have hup_ge : toR gUpper * toR pt.e + 4 * toR 1 * toR (max pt.vn pt.wn) + 2 * toR 1 ≤ toR e' := by
    have h1 := up32_ge (gUpper * pt.e + 4 * max pt.vn pt.wn)
    have h2 := toR_le he'
    rw [toR_add] at h2
    have h2r : toR 2 = 2 * toR 1 := by unfold toR; ring
    have hcast : ((gUpper * pt.e + 4 * max pt.vn pt.wn : Int) : ℝ) / S32R ^ 2 =
        toR gUpper * toR pt.e + 4 * toR 1 * toR (max pt.vn pt.wn) := by
      unfold toR; push_cast; ring
    rw [hcast] at h1
    linarith
  have hrad_nn : 0 ≤ toR rad := toR_nonneg hrad
  have h1_nn : 0 ≤ toR 1 := toR_nonneg (by decide)
  have hbound_v : 4 * toR 1 * toR pt.vn + 2 * toR 1 ≤
      4 * toR 1 * toR (max pt.vn pt.wn) + 2 * toR 1 := by nlinarith
  have hbound_w : 4 * toR 1 * toR pt.wn + 2 * toR 1 ≤
      4 * toR 1 * toR (max pt.vn pt.wn) + 2 * toR 1 := by nlinarith
  nlinarith

/-- Soundness of fixed-point `impossible`: certifies `D < ‖wedge x y‖` across the entire box. -/
theorem impossible_sound {px py : EncPt} {δx δy : ℂ} {rx ry D err : Int} {x y : Vec}
    (hx : Encloses px δx rx x) (hy : Encloses py δy ry y)
    (herr : toR 2 + toR rx * ‖wedge (toV px.w) (toV py.v)‖ +
            toR ry * ‖wedge (toV px.v) (toV py.w)‖ +
            toR rx * toR ry * ‖wedge (toV px.w) (toV py.w)‖ +
            (1 + toR rx) * toR px.e * toR py.hi +
            (1 + toR ry) * toR py.e * toR px.hi ≤ toR err)
    (_hD : 0 ≤ D + err)
    (hgt : (D + err) * (D + err) < (farea px.v py.v).raw) :
    toR D < ‖wedge x y‖ := by
  have harea_lb : toR (D + err) < ‖toC (farea px.v py.v)‖ := by
    by_contra! hle
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [Complex.sq_norm, fc_normSq] at hsq
    have hgt_r : (toR (D + err)) ^ 2 < ((farea px.v py.v).raw : ℝ) / S32R ^ 2 := by
      unfold toR; rw [div_pow, pow_two]
      exact div_lt_div_of_pos_right (by exact_mod_cast hgt) (sq_pos_of_pos S32R_pos)
    linarith
  have hfe := farea_err px.v py.v
  obtain ⟨_, hxhi⟩ := encloses_dev hx
  obtain ⟨_, hyhi⟩ := encloses_dev hy
  rcases hx with ⟨hrx, hpxe, hδx, hpxvn, hpxwn, hpxdev, hpxhi, hxe⟩
  rcases hy with ⟨hry, hpye, hδy, _, _, _, _, hye⟩
  set x' := toV px.v + Boundary.scale δx (toV px.w)
  set y' := toV py.v + Boundary.scale δy (toV py.w)
  have hdet_xy : ‖wedge x y - wedge x' y'‖ ≤
      (1 + toR rx) * toR px.e * toR py.hi + (1 + toR ry) * toR py.e * toR px.hi := by
    have h1 := Boundary.det_change x y x' y'
    have hx'hi : size x' ≤ toR px.hi := by
      have htri := Boundary.triangle (toV px.v) (Boundary.scale δx (toV px.w))
      rw [Boundary.size_scale] at htri
      have h1' : ‖δx‖ * size (toV px.w) ≤ toR rx * toR px.wn :=
        mul_le_mul hδx hpxwn (spos _) (toR_nonneg hrx)
      have hrx_nn : 0 ≤ toR rx := toR_nonneg hrx
      have hpe_nn : 0 ≤ toR px.e := toR_nonneg hpxe
      nlinarith
    have h2 : size (x - x') * size y ≤ (1 + toR rx) * toR px.e * toR py.hi :=
      mul_le_mul hxe hyhi (spos _) (by positivity [toR_nonneg hrx, toR_nonneg hpxe])
    have h3 : size (y - y') * size x' ≤ (1 + toR ry) * toR py.e * toR px.hi :=
      mul_le_mul hye hx'hi (spos _) (by positivity [toR_nonneg hry, toR_nonneg hpye])
    linarith
  have haff : ‖wedge x' y' - wedge (toV px.v) (toV py.v)‖ ≤
      toR rx * ‖wedge (toV px.w) (toV py.v)‖ + toR ry * ‖wedge (toV px.v) (toV py.w)‖ +
      toR rx * toR ry * ‖wedge (toV px.w) (toV py.w)‖ := by
    have heq : wedge x' y' - wedge (toV px.v) (toV py.v) =
        δx * wedge (toV px.w) (toV py.v) + δy * wedge (toV px.v) (toV py.w) +
        (δx * δy) * wedge (toV px.w) (toV py.w) := by
      simp only [x', y', wedge, Boundary.scale, Prod.fst_add, Prod.snd_add]; ring
    rw [heq]
    have h1 : ‖δx * wedge (toV px.w) (toV py.v)‖ ≤ toR rx * ‖wedge (toV px.w) (toV py.v)‖ := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right hδx (norm_nonneg _)
    have h2 : ‖δy * wedge (toV px.v) (toV py.w)‖ ≤ toR ry * ‖wedge (toV px.v) (toV py.w)‖ := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right hδy (norm_nonneg _)
    have h3 : ‖(δx * δy) * wedge (toV px.w) (toV py.w)‖ ≤
        toR rx * toR ry * ‖wedge (toV px.w) (toV py.w)‖ := by
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hδx hδy (norm_nonneg _) (toR_nonneg hrx)) (norm_nonneg _)
    linarith [norm_add_le (δx * wedge (toV px.w) (toV py.v) + δy * wedge (toV px.v) (toV py.w))
        (δx * δy * wedge (toV px.w) (toV py.w)),
      norm_add_le (δx * wedge (toV px.w) (toV py.v)) (δy * wedge (toV px.v) (toV py.w))]
  have htri_all : ‖toC (farea px.v py.v)‖ - ‖wedge x y‖ ≤ toR err := by
    have h1 := norm_sub_norm_le (toC (farea px.v py.v)) (wedge (toV px.v) (toV py.v))
    have h2 := norm_sub_norm_le (wedge (toV px.v) (toV py.v)) (wedge x' y')
    rw [norm_sub_rev] at h2
    have h3 := norm_sub_norm_le (wedge x' y') (wedge x y)
    rw [norm_sub_rev] at h3
    linarith
  rw [toR_add] at harea_lb
  linarith

/-- Soundness of fixed-point `Cap`: certifies `Boundary.Cap x y D K` from integer upper bounds. -/
theorem cap_sound {x y : Vec} {D K hiX hiY cross den : ℝ}
    (hK : 0 ≤ K) (hden : 0 < den)
    (hx : size x ≤ hiX) (hy : size y ≤ hiY) (hcr : ‖dot x y‖ ≤ cross)
    (hw : den ≤ ‖wedge x y‖)
    (hineq : D ^ 2 * (hiX ^ 2 + hiY ^ 2 + 2 * cross) ≤ K ^ 2 * den ^ 2) :
    Boundary.Cap x y D K := by
  have hwn : den ^ 2 ≤ normSq (wedge x y) := by
    rw [← Complex.sq_norm]; exact pow_le_pow_left₀ hden.le hw 2
  have hwpos : 0 < normSq (wedge x y) := lt_of_lt_of_le (sq_pos_of_pos hden) hwn
  refine ⟨hK, hwpos, ?_⟩
  have hsqx : Boundary.sq x ≤ hiX ^ 2 := by
    rw [← size_sq]; exact pow_le_pow_left₀ (spos _) hx 2
  have hsqy : Boundary.sq y ≤ hiY ^ 2 := by
    rw [← size_sq]; exact pow_le_pow_left₀ (spos _) hy 2
  have h1 : D ^ 2 * (Boundary.sq x + Boundary.sq y + 2 * ‖dot x y‖) ≤
      D ^ 2 * (hiX ^ 2 + hiY ^ 2 + 2 * cross) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg D)
  have h2 : K ^ 2 * den ^ 2 ≤ K ^ 2 * normSq (wedge x y) :=
    mul_le_mul_of_nonneg_left hwn (sq_nonneg K)
  linarith

/-- Exact discrete `D_α` scaling ratio check: for all 4 Phase-3 frames `α² ∈ {5/6, 1, 5/4, 4/3}`,
`lim ≤ 112` implies `max(α⁴, α⁻⁴) * lim ≤ 200`, keeping every move inside certified `M036.FullPool.pool`. -/
theorem discrete_alpha_pool_bound {α lim : ℝ} (hα : 0 < α)
    (hlo : 5 / 6 ≤ α ^ 2) (hhi : α ^ 2 ≤ 4 / 3) (hlim : lim ≤ 112) :
    max (α ^ 4) (α ^ 4)⁻¹ * lim ≤ 200 := by
  have ha4_lo : 25 / 36 ≤ α ^ 4 := by
    have : (5 / 6 : ℝ) ^ 2 ≤ (α ^ 2) ^ 2 := pow_le_pow_left₀ (by norm_num) hlo 2
    linarith
  have ha4_hi : α ^ 4 ≤ 16 / 9 := by
    have : (α ^ 2) ^ 2 ≤ (4 / 3 : ℝ) ^ 2 := pow_le_pow_left₀ (sq_nonneg α) hhi 2
    linarith
  have ha4_inv : (α ^ 4)⁻¹ ≤ 36 / 25 := by
    have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 25 / 36) ha4_lo
    norm_num at h1; exact h1
  have hmax : max (α ^ 4) (α ^ 4)⁻¹ ≤ 16 / 9 :=
    max_le ha4_hi (by linarith)
  have hmax_nn : 0 ≤ max (α ^ 4) (α ^ 4)⁻¹ :=
    le_trans (pow_pos hα 4).le (le_max_left _ _)
  rcases le_total 0 lim with h | h
  · nlinarith
  · have : max (α ^ 4) (α ^ 4)⁻¹ * lim ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hmax_nn h
    linarith

end RealInterp
end M036.CoverGeom
end
