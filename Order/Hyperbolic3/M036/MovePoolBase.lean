module
public import Order.Hyperbolic3.M036.CoverPrune

/-!
# Exact `2^48` diagonal-frame basis enclosures, trace rings, and pure-`Nat` leaf/cluster pruning (`MovePoolBase`)

Provides the unconditional algebraic and bit-level foundation connecting `M036.FullPool.pool`
(the certified 95,173-element `V₄`-orbit of `fullRoot`) to the 4 `D_α`-scaled move pools:
1. Exact bridge `ρ_eq_evalDiag_of_ρSym_eq_evalSym` and exact integer trace-squared `trSq`.
2. 56-bit rational interval proofs for `√3, √6, √21, pRe, pIm` certifying the 8×8 `2^48`-scaled
   basis table `basis48` of `evalDiag` to within `1 / 2^48` per entry.
3. Exact `2^32`-scaled `FMat` evaluator `evalMat32` with `√F(diff) ≤ 4 / S32` for all `∑ |v_k| ≤ 80`,
   exact `F`-lower-bound filter `F_lower_ok`, and `upper32` Frobenius norm ceiling.
4. Sub-unit Bloch-sphere norm bounds (`bloch_norm_lb_le_one`, `bloch_norm_fast_lb_le_one`) and
   bit-level soundness of the zero-hint pure-`Nat` cluster and single-move pruning primitives
   (`checkBlochClusterNat`, `checkLeafNormNat`, `checkWedge10Nat`).
-/

@[expose] public section
namespace M036.MovePoolBase

open Proof Proof.L Witness.M44 Boundary Complex Character
open M036.Rep M036.Sym M036.Faithful M036.FullBase M036.FullPool M036.CoverBase
open M036.SharpBounds M036.CoverGeom M036.CoverPrune

/-! ## Part 1: `evalDiag` bridge and exact integer `trSq` -/

noncomputable def evalDiag (v : Five.Four ℤ) : Mat :=
  Character.eval Rep.t matA matB v

lemma ρ_eq_evalDiag_of_ρSym_eq_evalSym {g : Γ} {v : Five.Four ℤ}
    (h : ρSym g = evalSym v) : Rep.ρ g = evalDiag v := by
  obtain ⟨w, rfl⟩ := Five.represented g
  rw [ρSym_val_eq_eval] at h
  rw [ρ_val_eq_eval, evalSym_inj h]
  rfl

/-- Exact integer squared trace norm `|tr(evalDiag v)|² = u² + u w + w²`. -/
def trSq (v : Five.Four ℤ) : ℤ :=
  let (u, w) := Five.tr v
  u * u + u * w + w * w

lemma normSq_tr_of_ρSym_eq_evalSym {g : Γ} {v : Five.Four ℤ}
    (h : ρSym g = evalSym v) : normSq (tr (Rep.ρ g)) = (trSq v : ℝ) := by
  obtain ⟨w, rfl⟩ := Five.represented g
  rw [ρSym_val_eq_eval] at h
  have hv : Five.coeff w = v := evalSym_inj h
  rw [ρ_trace w, hv]
  unfold trSq
  rcases Five.tr v with ⟨u, y⟩
  simp only [Five.eval, normSq_apply, add_re, add_im, mul_re, mul_im, intCast_re, intCast_im,
    Rep.t, zero_add, add_zero, zero_mul]
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  push_cast
  nlinarith

/-- Exact lower bound `214 / 100 < ‖l - μ‖` (since `2.14^4 = 20.9727... < 21`). -/
lemma l_sub_μ_norm_gt : (214 : ℝ) / 100 < ‖l - μ‖ := by
  rw [l_sub_μ]
  have hnsq : normSq w0 = Real.sqrt 21 := by
    simp only [w0, normSq_apply]
    linarith [pRe_sq, pIm_sq]
  have hsq : ‖w0‖ ^ 2 = Real.sqrt 21 := by rw [Complex.sq_norm, hnsq]
  have h21 : ((214 : ℝ) / 100) ^ 4 < 21 := by norm_num
  have hsqrt : ((214 : ℝ) / 100) ^ 2 < Real.sqrt 21 := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ ((214 : ℝ) / 100) ^ 2 by positivity)]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  nlinarith [norm_nonneg w0]

/-! ## Part 2: 56-bit rational interval arithmetic certifying `basis48` -/

def Q56 : Int := 72057594037927936 -- 2^56
def S48 : Int := 281474976710656   -- 2^48

structure Ivl where
  lo : Int
  hi : Int
  deriving DecidableEq

def idivFloor (a b : Int) : Int := a / b
def idivCeil (a b : Int) : Int := -((-a) / b)

def Ivl.add (a b : Ivl) : Ivl := ⟨a.lo + b.lo, a.hi + b.hi⟩
def Ivl.neg (a : Ivl) : Ivl := ⟨-a.hi, -a.lo⟩
def Ivl.sub (a b : Ivl) : Ivl := a.add b.neg
def Ivl.half (a : Ivl) : Ivl := ⟨idivFloor a.lo 2, idivCeil a.hi 2⟩

def Ivl.mul (a b : Ivl) : Ivl :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  let mn := min (min p1 p2) (min p3 p4)
  let mx := max (max p1 p2) (max p3 p4)
  ⟨idivFloor mn Q56, idivCeil mx Q56⟩

/-- Interval division `a / b` when `0 < b.lo`. -/
def Ivl.divPos (a b : Ivl) : Ivl :=
  let invLo := idivFloor (Q56 * Q56) b.hi
  let invHi := idivCeil (Q56 * Q56) b.lo
  a.mul ⟨invLo, invHi⟩

structure CIvl where
  re : Ivl
  im : Ivl
  deriving DecidableEq

def CIvl.add (x y : CIvl) : CIvl := ⟨x.re.add y.re, x.im.add y.im⟩
def CIvl.sub (x y : CIvl) : CIvl := ⟨x.re.sub y.re, x.im.sub y.im⟩
def CIvl.mul (x y : CIvl) : CIvl :=
  ⟨(x.re.mul y.re).sub (x.im.mul y.im), (x.re.mul y.im).add (x.im.mul y.re)⟩
def CIvl.half (x : CIvl) : CIvl := ⟨x.re.half, x.im.half⟩

def ivlS3  : Ivl := ⟨124807413944863399, 124807413944863400⟩
def ivlS6  : Ivl := ⟨176504337485538767, 176504337485538768⟩
def ivlS21 : Ivl := ⟨330209379075203404, 330209379075203405⟩
def ivlPRe : Ivl := ⟨14641678891277089,  14641678891277092⟩
def ivlPIm : Ivl := ⟨153556877488968215, 153556877488968216⟩

def civlOne  : CIvl := ⟨⟨Q56, Q56⟩, ⟨0, 0⟩⟩
def civlZero : CIvl := ⟨⟨0, 0⟩, ⟨0, 0⟩⟩
def civlT    : CIvl := ⟨⟨Q56 / 2, Q56 / 2⟩, ivlS3.half⟩
def civlW0   : CIvl := ⟨ivlPRe, ivlPIm⟩
def civlL    : CIvl := (civlT.add civlW0).half
def civlMu   : CIvl := (civlT.sub civlW0).half
def civlW0Inv : CIvl := ⟨ivlPRe.divPos ivlS21, ivlPIm.neg.divPos ivlS21⟩
def civlB0   : CIvl := ((civlOne.sub civlT).sub (civlMu.mul civlT)).mul civlW0Inv
def civlTmB0 : CIvl := civlT.sub civlB0
def civlC0   : CIvl := ⟨ivlS6.mul civlW0Inv.re, ivlS6.mul civlW0Inv.im⟩

structure MatIvl where
  a : CIvl
  b : CIvl
  c : CIvl
  d : CIvl
  deriving DecidableEq

def MatIvl.scale (z : CIvl) (m : MatIvl) : MatIvl :=
  ⟨z.mul m.a, z.mul m.b, z.mul m.c, z.mul m.d⟩

def matIvlI  : MatIvl := ⟨civlOne, civlZero, civlZero, civlOne⟩
def matIvlA  : MatIvl := ⟨civlL, civlZero, civlZero, civlMu⟩
def matIvlB  : MatIvl := ⟨civlB0, civlC0, civlC0, civlTmB0⟩
def matIvlAB : MatIvl :=
  ⟨civlL.mul civlB0, civlL.mul civlC0, civlMu.mul civlC0, civlMu.mul civlTmB0⟩

def basisIvlMat : Fin 8 → MatIvl
  | ⟨0, _⟩ => matIvlI
  | ⟨1, _⟩ => matIvlI.scale civlT
  | ⟨2, _⟩ => matIvlA
  | ⟨3, _⟩ => matIvlA.scale civlT
  | ⟨4, _⟩ => matIvlB
  | ⟨5, _⟩ => matIvlB.scale civlT
  | ⟨6, _⟩ => matIvlAB
  | ⟨7, _⟩ => matIvlAB.scale civlT

def MatIvl.entry (m : MatIvl) : Fin 8 → Ivl
  | ⟨0, _⟩ => m.a.re | ⟨1, _⟩ => m.a.im | ⟨2, _⟩ => m.b.re | ⟨3, _⟩ => m.b.im
  | ⟨4, _⟩ => m.c.re | ⟨5, _⟩ => m.c.im | ⟨6, _⟩ => m.d.re | ⟨7, _⟩ => m.d.im

/-- Certified `2^48`-scaled integer basis table for `evalDiag` (`8` basis matrices × `8` real entries). -/
def basis48 : Fin 8 → Fin 8 → Int
  | ⟨0, _⟩ => fun
      | ⟨0, _⟩ => 281474976710656 | ⟨6, _⟩ => 281474976710656 | _ => 0
  | ⟨1, _⟩ => fun
      | ⟨0, _⟩ => 140737488355328 | ⟨1, _⟩ => 243764480361061
      | ⟨6, _⟩ => 140737488355328 | ⟨7, _⟩ => 243764480361061 | _ => 0
  | ⟨2, _⟩ => fun
      | ⟨0, _⟩ => 98965773262190 | ⟨1, _⟩ => 421798016526172
      | ⟨6, _⟩ => 41771715093138 | ⟨7, _⟩ => -178033536165110 | _ => 0
  | ⟨3, _⟩ => fun
      | ⟨0, _⟩ => -315804910946458 | ⟨1, _⟩ => 296605882013313
      | ⟨6, _⟩ => 175067422591130 | ⟨7, _⟩ => -52841401652251 | _ => 0
  | ⟨4, _⟩ => fun
      | ⟨0, _⟩ => -90306943322022 | ⟨1, _⟩ => 7498766695234
      | ⟨2, _⟩ => 30571510032544  | ⟨3, _⟩ => -320623451421060
      | ⟨4, _⟩ => 30571510032544  | ⟨5, _⟩ => -320623451421060
      | ⟨6, _⟩ => 231044431677350 | ⟨7, _⟩ => 236265713665827
  | ⟨5, _⟩ => fun
      | ⟨0, _⟩ => -51647594116137 | ⟨1, _⟩ => -74458723707376
      | ⟨2, _⟩ => 292953808995956 | ⟨3, _⟩ => -133836021390296
      | ⟨4, _⟩ => 292953808995956 | ⟨5, _⟩ => -133836021390296
      | ⟨6, _⟩ => -89089894239191 | ⟨7, _⟩ => 318223204068437
  | ⟨6, _⟩ => fun
      | ⟨0, _⟩ => -42988764175969 | ⟨1, _⟩ => -132690901208093
      | ⟨2, _⟩ => 491211938649421 | ⟨3, _⟩ => -66918010695148
      | ⟨4, _⟩ => -198258129653465 | ⟨5, _⟩ => -66918010695148
      | ⟨6, _⟩ => 183726252531297 | ⟨7, _⟩ => -111073579152968
  | ⟨7, _⟩ => fun
      | ⟨0, _⟩ => 93419309209275  | ⟨1, _⟩ => -103574812457734
      | ⟨2, _⟩ => 303558666557427 | ⟨3, _⟩ => 391943012165028
      | ⟨4, _⟩ => -41176367594016 | ⟨5, _⟩ => -205155582134264
      | ⟨6, _⟩ => 188055667501381 | ⟨7, _⟩ => 103574812457734

def checkBasis48 : Bool :=
  (List.finRange 8).all fun k =>
    (List.finRange 8).all fun j =>
      let iv := (basisIvlMat k).entry j
      let m := basis48 k j
      decide ((m - 1) * 256 ≤ iv.lo ∧ iv.hi ≤ (m + 1) * 256)

theorem checkBasis48_ok : checkBasis48 = true := by decide +kernel

noncomputable section IvlSound
open Classical

abbrev Q56R : ℝ := (Q56 : ℝ)
abbrev S48R : ℝ := (S48 : ℝ)
lemma Q56R_pos : (0 : ℝ) < Q56R := by unfold Q56R Q56; norm_num
lemma S48R_pos : (0 : ℝ) < S48R := by unfold S48R S48; norm_num

def InIvl (iv : Ivl) (x : ℝ) : Prop :=
  (iv.lo : ℝ) / Q56R ≤ x ∧ x ≤ (iv.hi : ℝ) / Q56R

def InCIvl (iv : CIvl) (z : ℂ) : Prop :=
  InIvl iv.re z.re ∧ InIvl iv.im z.im

def InMatIvl (iv : MatIvl) (m : Mat) : Prop :=
  InCIvl iv.a m.a ∧ InCIvl iv.b m.b ∧ InCIvl iv.c m.c ∧ InCIvl iv.d m.d

private lemma idivFloor_le (a b : Int) (hb : 0 < b) : ((idivFloor a b : Int) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  unfold idivFloor
  have h1 : b * (a / b) + a % b = a := by rw [Int.emod_def]; omega
  have h2 : 0 ≤ a % b := Int.emod_nonneg a (by omega)
  have h1r : (b : ℝ) * ((a / b : Int) : ℝ) + ((a % b : Int) : ℝ) = (a : ℝ) := by exact_mod_cast h1
  have h2r : (0 : ℝ) ≤ ((a % b : Int) : ℝ) := by exact_mod_cast h2
  have hbr : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbr]; nlinarith

private lemma le_idivCeil (a b : Int) (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ ((idivCeil a b : Int) : ℝ) := by
  unfold idivCeil
  have h := idivFloor_le (-a) b hb
  unfold idivFloor at h
  push_cast at h ⊢
  rw [neg_div] at h
  linarith

lemma InIvl.add {a b : Ivl} {x y : ℝ} (hx : InIvl a x) (hy : InIvl b y) :
    InIvl (a.add b) (x + y) := by
  refine ⟨?_, ?_⟩ <;> simp only [Ivl.add, Int.cast_add, add_div] <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma InIvl.neg {a : Ivl} {x : ℝ} (hx : InIvl a x) : InIvl a.neg (-x) := by
  refine ⟨?_, ?_⟩ <;> simp only [Ivl.neg, Int.cast_neg, neg_div] <;> linarith [hx.1, hx.2]

lemma InIvl.sub {a b : Ivl} {x y : ℝ} (hx : InIvl a x) (hy : InIvl b y) :
    InIvl (a.sub b) (x - y) := by
  simpa [Ivl.sub, sub_eq_add_neg] using hx.add hy.neg

lemma InIvl.half {a : Ivl} {x : ℝ} (hx : InIvl a x) : InIvl a.half (x / 2) := by
  have hlo : ((idivFloor a.lo 2 : Int) : ℝ) ≤ (a.lo : ℝ) / 2 := by
    simpa using idivFloor_le a.lo 2 (by decide)
  have hhi : (a.hi : ℝ) / 2 ≤ ((idivCeil a.hi 2 : Int) : ℝ) := by
    simpa using le_idivCeil a.hi 2 (by decide)
  have hQ := Q56R_pos
  refine ⟨?_, ?_⟩ <;> simp only [Ivl.half]
  · have h1 := div_le_div_of_nonneg_right hlo hQ.le
    rw [div_div, mul_comm (2 : ℝ) Q56R, ← div_div] at h1
    linarith [hx.1]
  · have h2 := div_le_div_of_nonneg_right hhi hQ.le
    rw [div_div, mul_comm (2 : ℝ) Q56R, ← div_div] at h2
    linarith [hx.2]

private lemma mul_in_corners {a b c d x y : ℝ} (hax : a ≤ x) (hxb : x ≤ b)
    (hcy : c ≤ y) (hyd : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
    x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have hlin : ∀ (u v t s : ℝ), u ≤ t → t ≤ v → min (u * s) (v * s) ≤ t * s ∧ t * s ≤ max (u * s) (v * s) := by
    intro u v t s hut htv
    rcases le_total 0 s with hs | hs
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hut hs),
             (mul_le_mul_of_nonneg_right htv hs).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right htv hs),
             (mul_le_mul_of_nonpos_right hut hs).trans (le_max_left _ _)⟩
  have hxy := hlin a b x y hax hxb
  have hay := hlin c d y a hcy hyd
  have hby := hlin c d y b hcy hyd
  rw [mul_comm c a, mul_comm d a, mul_comm y a] at hay
  rw [mul_comm c b, mul_comm d b, mul_comm y b] at hby
  exact ⟨(min_le_min hay.1 hby.1).trans hxy.1, hxy.2.trans (max_le_max hay.2 hby.2)⟩

private lemma min_div_nn (a b c : ℝ) (hc : 0 ≤ c) : min a b / c = min (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hc)]
  · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h hc)]

private lemma max_div_nn (a b c : ℝ) (hc : 0 ≤ c) : max a b / c = max (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hc)]
  · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hc)]

lemma InIvl.mul {a b : Ivl} {x y : ℝ} (hx : InIvl a x) (hy : InIvl b y) :
    InIvl (a.mul b) (x * y) := by
  have hQ := Q56R_pos
  have hQ_int : (0 : Int) < Q56 := by decide
  have hcor := mul_in_corners hx.1 hx.2 hy.1 hy.2
  have h1 := idivFloor_le (min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi))) Q56 hQ_int
  have h2 := le_idivCeil (max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))) Q56 hQ_int
  have hcast_min : ((min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) : Int) : ℝ) / Q56R ^ 2 =
      min (min ((a.lo : ℝ) / Q56R * ((b.lo : ℝ) / Q56R)) ((a.lo : ℝ) / Q56R * ((b.hi : ℝ) / Q56R)))
          (min ((a.hi : ℝ) / Q56R * ((b.lo : ℝ) / Q56R)) ((a.hi : ℝ) / Q56R * ((b.hi : ℝ) / Q56R))) := by
    simp only [Int.cast_min, Int.cast_mul, min_div_nn _ _ _ (sq_nonneg Q56R)]
    congr 1 <;> congr 1 <;> ring
  have hcast_max : ((max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) : Int) : ℝ) / Q56R ^ 2 =
      max (max ((a.lo : ℝ) / Q56R * ((b.lo : ℝ) / Q56R)) ((a.lo : ℝ) / Q56R * ((b.hi : ℝ) / Q56R)))
          (max ((a.hi : ℝ) / Q56R * ((b.lo : ℝ) / Q56R)) ((a.hi : ℝ) / Q56R * ((b.hi : ℝ) / Q56R))) := by
    simp only [Int.cast_max, Int.cast_mul, max_div_nn _ _ _ (sq_nonneg Q56R)]
    congr 1 <;> congr 1 <;> ring
  refine ⟨?_, ?_⟩ <;> simp only [Ivl.mul]
  · have h1' := div_le_div_of_nonneg_right h1 hQ.le
    rw [div_div, ← pow_two] at h1'
    change _ ≤ x * y
    rw [hcast_min] at h1'
    exact h1'.trans hcor.1
  · have h2' := div_le_div_of_nonneg_right h2 hQ.le
    rw [div_div, ← pow_two] at h2'
    rw [hcast_max] at h2'
    exact hcor.2.trans h2'

lemma InIvl.divPos {a b : Ivl} {x y : ℝ} (hx : InIvl a x) (hy : InIvl b y)
    (hb : 0 < b.lo) : InIvl (a.divPos b) (x / y) := by
  have hQ := Q56R_pos
  have hblo : (0 : ℝ) < (b.lo : ℝ) := by exact_mod_cast hb
  have hypos : 0 < y := lt_of_lt_of_le (div_pos hblo hQ) hy.1
  have hbhi : 0 < b.hi := by
    have : (b.lo : ℝ) / Q56R ≤ (b.hi : ℝ) / Q56R := hy.1.trans hy.2
    have hlt : (0 : ℝ) < (b.hi : ℝ) := by
      have := (div_le_div_iff_of_pos_right hQ).mp this
      linarith
    exact_mod_cast hlt
  have hinv : InIvl ⟨idivFloor (Q56 * Q56) b.hi, idivCeil (Q56 * Q56) b.lo⟩ y⁻¹ := by
    constructor
    · have h1 := idivFloor_le (Q56 * Q56) b.hi hbhi
      have h1' := div_le_div_of_nonneg_right h1 hQ.le
      have hsimpl : (((Q56 * Q56 : Int) : ℝ) / (b.hi : ℝ)) / Q56R = ((b.hi : ℝ) / Q56R)⁻¹ := by
        unfold Q56R; push_cast; field_simp
      rw [hsimpl] at h1'
      exact h1'.trans (inv_anti₀ hypos hy.2)
    · have h2 := le_idivCeil (Q56 * Q56) b.lo hb
      have h2' := div_le_div_of_nonneg_right h2 hQ.le
      have hsimpl : (((Q56 * Q56 : Int) : ℝ) / (b.lo : ℝ)) / Q56R = ((b.lo : ℝ) / Q56R)⁻¹ := by
        unfold Q56R; push_cast; field_simp
      rw [hsimpl] at h2'
      exact (inv_anti₀ (div_pos hblo hQ) hy.1).trans h2'
  simpa [Ivl.divPos, div_eq_mul_inv] using hx.mul hinv

lemma InCIvl.add {a b : CIvl} {x y : ℂ} (hx : InCIvl a x) (hy : InCIvl b y) :
    InCIvl (a.add b) (x + y) := ⟨hx.1.add hy.1, hx.2.add hy.2⟩

lemma InCIvl.sub {a b : CIvl} {x y : ℂ} (hx : InCIvl a x) (hy : InCIvl b y) :
    InCIvl (a.sub b) (x - y) := ⟨hx.1.sub hy.1, hx.2.sub hy.2⟩

lemma InCIvl.mul {a b : CIvl} {x y : ℂ} (hx : InCIvl a x) (hy : InCIvl b y) :
    InCIvl (a.mul b) (x * y) := by
  simp only [InCIvl, CIvl.mul, mul_re, mul_im]
  exact ⟨(hx.1.mul hy.1).sub (hx.2.mul hy.2), (hx.1.mul hy.2).add (hx.2.mul hy.1)⟩

lemma InCIvl.half {a : CIvl} {x : ℂ} (hx : InCIvl a x) : InCIvl a.half (x / 2) := by
  simp only [InCIvl, CIvl.half, div_ofNat_re, div_ofNat_im]
  exact ⟨hx.1.half, hx.2.half⟩

lemma InMatIvl.scale {z : CIvl} {m : MatIvl} {zc : ℂ} {mc : Mat}
    (hz : InCIvl z zc) (hm : InMatIvl m mc) :
    InMatIvl (m.scale z) ⟨zc * mc.a, zc * mc.b, zc * mc.c, zc * mc.d⟩ :=
  ⟨hz.mul hm.1, hz.mul hm.2.1, hz.mul hm.2.2.1, hz.mul hm.2.2.2⟩

private lemma sqrt_in_ivl {n : ℝ} {lo hi : Int} (hlo0 : 0 ≤ lo) (hhi0 : 0 ≤ hi)
    (h1 : ((lo : ℝ) / Q56R) ^ 2 ≤ n) (h2 : n ≤ ((hi : ℝ) / Q56R) ^ 2) :
    InIvl ⟨lo, hi⟩ (Real.sqrt n) := by
  have hQ := Q56R_pos
  have hloR : 0 ≤ (lo : ℝ) / Q56R := div_nonneg (by exact_mod_cast hlo0) hQ.le
  have hhiR : 0 ≤ (hi : ℝ) / Q56R := div_nonneg (by exact_mod_cast hhi0) hQ.le
  constructor
  · rw [← Real.sqrt_sq hloR]; exact Real.sqrt_le_sqrt h1
  · rw [← Real.sqrt_sq hhiR]; exact Real.sqrt_le_sqrt h2

lemma s3_in_ivl : InIvl ivlS3 (Real.sqrt 3) :=
  sqrt_in_ivl (by decide) (by decide)
    (by unfold Q56R Q56; norm_num) (by unfold Q56R Q56; norm_num)

lemma s6_in_ivl : InIvl ivlS6 (Real.sqrt 6) :=
  sqrt_in_ivl (by decide) (by decide)
    (by unfold Q56R Q56; norm_num) (by unfold Q56R Q56; norm_num)

lemma s21_in_ivl : InIvl ivlS21 (Real.sqrt 21) :=
  sqrt_in_ivl (by decide) (by decide)
    (by unfold Q56R Q56; norm_num) (by unfold Q56R Q56; norm_num)

lemma pRe_in_ivl : InIvl ivlPRe pRe := by
  have h21 := s21_in_ivl
  have hsq := pRe_sq
  have hnn : 0 ≤ pRe := Real.sqrt_nonneg _
  have hlo : ((ivlPRe.lo : ℝ) / Q56R) ^ 2 ≤ pRe ^ 2 := by
    rw [hsq]; unfold InIvl ivlS21 Q56R Q56 at h21; unfold ivlPRe Q56R Q56; norm_num at h21 ⊢; linarith [h21.1]
  have hhi : pRe ^ 2 ≤ ((ivlPRe.hi : ℝ) / Q56R) ^ 2 := by
    rw [hsq]; unfold InIvl ivlS21 Q56R Q56 at h21; unfold ivlPRe Q56R Q56; norm_num at h21 ⊢; linarith [h21.2]
  constructor
  · nlinarith [show (0 : ℝ) ≤ (ivlPRe.lo : ℝ) / Q56R by unfold ivlPRe Q56R Q56; norm_num]
  · nlinarith [show (0 : ℝ) ≤ (ivlPRe.hi : ℝ) / Q56R by unfold ivlPRe Q56R Q56; norm_num]

lemma pIm_in_ivl : InIvl ivlPIm pIm := by
  have h21 := s21_in_ivl
  have hsq := pIm_sq
  have hnn : 0 ≤ pIm := Real.sqrt_nonneg _
  have hlo : ((ivlPIm.lo : ℝ) / Q56R) ^ 2 ≤ pIm ^ 2 := by
    rw [hsq]; unfold InIvl ivlS21 Q56R Q56 at h21; unfold ivlPIm Q56R Q56; norm_num at h21 ⊢; linarith [h21.1]
  have hhi : pIm ^ 2 ≤ ((ivlPIm.hi : ℝ) / Q56R) ^ 2 := by
    rw [hsq]; unfold InIvl ivlS21 Q56R Q56 at h21; unfold ivlPIm Q56R Q56; norm_num at h21 ⊢; linarith [h21.2]
  constructor
  · nlinarith [show (0 : ℝ) ≤ (ivlPIm.lo : ℝ) / Q56R by unfold ivlPIm Q56R Q56; norm_num]
  · nlinarith [show (0 : ℝ) ≤ (ivlPIm.hi : ℝ) / Q56R by unfold ivlPIm Q56R Q56; norm_num]

lemma one_in_civl : InCIvl civlOne 1 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [civlOne, Q56R, Q56]

lemma zero_in_civl : InCIvl civlZero 0 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [civlZero]

lemma t_in_civl : InCIvl civlT Rep.t := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp [civlT, Rep.t, Q56R, Q56]; norm_num
  · simp [civlT, Rep.t, Q56R, Q56]; norm_num
  · simpa [civlT, Rep.t] using s3_in_ivl.half

lemma w0_in_civl : InCIvl civlW0 w0 := ⟨pRe_in_ivl, pIm_in_ivl⟩
lemma l_in_civl : InCIvl civlL l := by simpa [l, civlL] using (t_in_civl.add w0_in_civl).half
lemma mu_in_civl : InCIvl civlMu μ := by simpa [μ, civlMu] using (t_in_civl.sub w0_in_civl).half

lemma w0_inv_eq : w0⁻¹ = ⟨pRe / Real.sqrt 21, -pIm / Real.sqrt 21⟩ := by
  have hnsq : normSq w0 = Real.sqrt 21 := by
    simp only [w0, normSq_apply]; linarith [pRe_sq, pIm_sq]
  apply Complex.ext
  · rw [Complex.inv_re, hnsq]; rfl
  · rw [Complex.inv_im, hnsq]; rfl

lemma w0Inv_in_civl : InCIvl civlW0Inv w0⁻¹ := by
  rw [w0_inv_eq]
  exact ⟨pRe_in_ivl.divPos s21_in_ivl (by decide), pIm_in_ivl.neg.divPos s21_in_ivl (by decide)⟩

lemma b0_in_civl : InCIvl civlB0 b0 := by
  have heq : b0 = (1 - Rep.t - μ * Rep.t) * w0⁻¹ := by
    rw [b0, l_sub_μ, div_eq_mul_inv]
  rw [heq]
  exact ((one_in_civl.sub t_in_civl).sub (mu_in_civl.mul t_in_civl)).mul w0Inv_in_civl

lemma tmb0_in_civl : InCIvl civlTmB0 (Rep.t - b0) := t_in_civl.sub b0_in_civl

lemma c0_in_civl : InCIvl civlC0 c0 := by
  have heq : c0 = (Real.sqrt 6 : ℂ) * w0⁻¹ := by rw [c0, l_sub_μ, div_eq_mul_inv]
  rw [heq]
  refine ⟨?_, ?_⟩
  · simpa [civlC0] using s6_in_ivl.mul w0Inv_in_civl.1
  · simpa [civlC0] using s6_in_ivl.mul w0Inv_in_civl.2

def basisMatReal : Fin 8 → Mat
  | ⟨0, _⟩ => idM
  | ⟨1, _⟩ => ⟨Rep.t * idM.a, Rep.t * idM.b, Rep.t * idM.c, Rep.t * idM.d⟩
  | ⟨2, _⟩ => matA
  | ⟨3, _⟩ => ⟨Rep.t * matA.a, Rep.t * matA.b, Rep.t * matA.c, Rep.t * matA.d⟩
  | ⟨4, _⟩ => matB
  | ⟨5, _⟩ => ⟨Rep.t * matB.a, Rep.t * matB.b, Rep.t * matB.c, Rep.t * matB.d⟩
  | ⟨6, _⟩ => Character.mul matA matB
  | ⟨7, _⟩ => ⟨Rep.t * (Character.mul matA matB).a, Rep.t * (Character.mul matA matB).b,
               Rep.t * (Character.mul matA matB).c, Rep.t * (Character.mul matA matB).d⟩

def matEntry (m : Mat) : Fin 8 → ℝ
  | ⟨0, _⟩ => m.a.re | ⟨1, _⟩ => m.a.im | ⟨2, _⟩ => m.b.re | ⟨3, _⟩ => m.b.im
  | ⟨4, _⟩ => m.c.re | ⟨5, _⟩ => m.c.im | ⟨6, _⟩ => m.d.re | ⟨7, _⟩ => m.d.im

lemma matIvlI_mem : InMatIvl matIvlI idM :=
  ⟨one_in_civl, zero_in_civl, zero_in_civl, one_in_civl⟩

lemma matIvlA_mem : InMatIvl matIvlA matA :=
  ⟨l_in_civl, zero_in_civl, zero_in_civl, mu_in_civl⟩

lemma matIvlB_mem : InMatIvl matIvlB matB :=
  ⟨b0_in_civl, c0_in_civl, c0_in_civl, tmb0_in_civl⟩

lemma matIvlAB_mem : InMatIvl matIvlAB (Character.mul matA matB) := by
  have heq : Character.mul matA matB = ⟨l * b0, l * c0, μ * c0, μ * (Rep.t - b0)⟩ := by
    apply same <;> simp [Character.mul, matA, matB, diag]
  rw [heq]
  exact ⟨l_in_civl.mul b0_in_civl, l_in_civl.mul c0_in_civl,
         mu_in_civl.mul c0_in_civl, mu_in_civl.mul tmb0_in_civl⟩

lemma basisIvlMat_mem (k : Fin 8) : InMatIvl (basisIvlMat k) (basisMatReal k) := by
  fin_cases k
  · exact matIvlI_mem
  · exact matIvlI_mem.scale t_in_civl
  · exact matIvlA_mem
  · exact matIvlA_mem.scale t_in_civl
  · exact matIvlB_mem
  · exact matIvlB_mem.scale t_in_civl
  · exact matIvlAB_mem
  · exact matIvlAB_mem.scale t_in_civl

/-- Every entry of `basis48` approximates `basisMatReal` to within `1 / 2^48`. -/
theorem basis48_err (k j : Fin 8) :
    |matEntry (basisMatReal k) j - (basis48 k j : ℝ) / S48R| ≤ 1 / S48R := by
  have hchk := checkBasis48_ok
  unfold checkBasis48 at hchk
  rw [List.all_eq_true] at hchk
  have hk := hchk k (List.mem_finRange k)
  rw [List.all_eq_true] at hk
  have hj := hk j (List.mem_finRange j)
  simp only [decide_eq_true_eq] at hj
  have hmem : InIvl ((basisIvlMat k).entry j) (matEntry (basisMatReal k) j) := by
    have hm := basisIvlMat_mem k
    fin_cases j
    · exact hm.1.1
    · exact hm.1.2
    · exact hm.2.1.1
    · exact hm.2.1.2
    · exact hm.2.2.1.1
    · exact hm.2.2.1.2
    · exact hm.2.2.2.1
    · exact hm.2.2.2.2
  have hQS : Q56R = 256 * S48R := by unfold Q56R S48R Q56 S48; norm_num
  have hlo : (((basis48 k j : ℝ) - 1) * 256) ≤ ((basisIvlMat k).entry j).lo := by
    have h : (((basis48 k j - 1 : Int) : ℝ) * 256) ≤ ((basisIvlMat k).entry j).lo := by exact_mod_cast hj.1
    push_cast at h; exact h
  have hhi : (((basisIvlMat k).entry j).hi : ℝ) ≤ ((basis48 k j : ℝ) + 1) * 256 := by
    have h : (((basisIvlMat k).entry j).hi : ℝ) ≤ ((basis48 k j + 1 : Int) : ℝ) * 256 := by exact_mod_cast hj.2
    push_cast at h; exact h
  have hS := S48R_pos
  rw [abs_le]
  constructor
  · have h1 : ((basis48 k j : ℝ) - 1) / S48R ≤ ((basisIvlMat k).entry j).lo / Q56R := by
      rw [hQS, div_le_div_iff₀ hS (by positivity)]; nlinarith
    rw [sub_div] at h1; linarith [hmem.1]
  · have h2 : (((basisIvlMat k).entry j).hi : ℝ) / Q56R ≤ ((basis48 k j : ℝ) + 1) / S48R := by
      rw [hQS, div_le_div_iff₀ (by positivity) hS]; nlinarith
    rw [add_div] at h2; linarith [hmem.2]

end IvlSound

/-! ## Part 3: Exact `evalDiag` linear combination and `evalMat32` error bounds -/

def vec8OfFour (v : Five.Four ℤ) : Fin 8 → Int
  | ⟨0, _⟩ => v.1.1   | ⟨1, _⟩ => v.1.2
  | ⟨2, _⟩ => v.2.1.1 | ⟨3, _⟩ => v.2.1.2
  | ⟨4, _⟩ => v.2.2.1.1 | ⟨5, _⟩ => v.2.2.1.2
  | ⟨6, _⟩ => v.2.2.2.1 | ⟨7, _⟩ => v.2.2.2.2

def l1NormFour (v : Five.Four ℤ) : Int :=
  |v.1.1| + |v.1.2| + |v.2.1.1| + |v.2.1.2| +
  |v.2.2.1.1| + |v.2.2.1.2| + |v.2.2.2.1| + |v.2.2.2.2|

/-- Exact `2^48`-scaled integer linear combination for coordinate `j` of `evalDiag v`. -/
def eval48 (v : Five.Four ℤ) (j : Fin 8) : Int :=
  v.1.1 * basis48 0 j + v.1.2 * basis48 1 j +
  v.2.1.1 * basis48 2 j + v.2.1.2 * basis48 3 j +
  v.2.2.1.1 * basis48 4 j + v.2.2.1.2 * basis48 5 j +
  v.2.2.2.1 * basis48 6 j + v.2.2.2.2 * basis48 7 j

/-- `2^32`-scaled `FMat` for `scaleMat √(num/den) (evalDiag v)` directly from `eval48`. -/
def evalMat32 (num den : Int) (v : Five.Four ℤ) : FMat :=
  let s16 : Int := 65536
  ⟨⟨eval48 v 0 / s16, eval48 v 1 / s16⟩,
   ⟨(eval48 v 2 * num) / (den * s16), (eval48 v 3 * num) / (den * s16)⟩,
   ⟨(eval48 v 4 * den) / (num * s16), (eval48 v 5 * den) / (num * s16)⟩,
   ⟨eval48 v 6 / s16, eval48 v 7 / s16⟩⟩

/-- Fast `F > 200` lower-bound filter on `eval48` (used to filter all 95,173 elements of `V₄(fullRoot)`). -/
def fExceeds200 (v : Five.Four ℤ) : Bool :=
  let err : Int := l1NormFour v
  let sq := fun j : Fin 8 =>
    let a := |eval48 v j|
    let b := if err < a then a - err else 0
    b * b
  let sumSq := sq 0 + sq 1 + sq 2 + sq 3 + sq 4 + sq 5 + sq 6 + sq 7
  decide (200 * S48 * S48 < sumSq)

/-- Fast `F_α > 112` lower-bound filter on `eval48` for `α² = num / den` (`num, den > 0`). -/
def fScaledExceeds112 (num den : Int) (v : Five.Four ℤ) : Bool :=
  let err : Int := l1NormFour v
  let lo := fun j : Fin 8 =>
    let a := |eval48 v j|
    if err < a then a - err else 0
  let sA := lo 0 * lo 0 + lo 1 * lo 1 + lo 6 * lo 6 + lo 7 * lo 7
  let sB := lo 2 * lo 2 + lo 3 * lo 3
  let sC := lo 4 * lo 4 + lo 5 * lo 5
  let n2 := num * num
  let d2 := den * den
  -- F_α = sA + (num/den)^2 sB + (den/num)^2 sC; multiply by num^2 * den^2:
  decide (112 * S48 * S48 * n2 * d2 < sA * n2 * d2 + sB * n2 * n2 + sC * d2 * d2)

noncomputable section EvalSound
open Classical

lemma matEntry_evalDiag (v : Five.Four ℤ) (j : Fin 8) :
    matEntry (evalDiag v) j = ∑ k : Fin 8, (vec8OfFour v k : ℝ) * matEntry (basisMatReal k) j := by
  rw [Fin.sum_univ_eight]
  rcases v with ⟨⟨u0, u1⟩, ⟨v0, v1⟩, ⟨w0, w1⟩, ⟨h0, h1⟩⟩
  fin_cases j <;>
    simp [evalDiag, Character.eval, combine, Five.eval, vec8OfFour, matEntry, basisMatReal] <;> ring

lemma eval48_err (v : Five.Four ℤ) (j : Fin 8) :
    |matEntry (evalDiag v) j - (eval48 v j : ℝ) / S48R| ≤ (l1NormFour v : ℝ) / S48R := by
  have heq : (eval48 v j : ℝ) / S48R = ∑ k : Fin 8, (vec8OfFour v k : ℝ) * ((basis48 k j : ℝ) / S48R) := by
    rw [Fin.sum_univ_eight]
    simp only [eval48, vec8OfFour, Int.cast_add, Int.cast_mul, add_div, mul_div_assoc]
  rw [matEntry_evalDiag, heq, ← Finset.sum_sub_distrib]
  have h1 : |∑ k : Fin 8, ((vec8OfFour v k : ℝ) * matEntry (basisMatReal k) j -
      (vec8OfFour v k : ℝ) * ((basis48 k j : ℝ) / S48R))| ≤
      ∑ k : Fin 8, |(vec8OfFour v k : ℝ)| * (1 / S48R) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (basis48_err k j) (abs_nonneg _)
  have h2 : ∑ k : Fin 8, |(vec8OfFour v k : ℝ)| * (1 / S48R) = (l1NormFour v : ℝ) / S48R := by
    rw [← Finset.sum_mul, Fin.sum_univ_eight]
    simp only [vec8OfFour, l1NormFour, Int.cast_add, Int.cast_abs]; ring
  linarith

theorem fExceeds200_sound {v : Five.Four ℤ} (h : fExceeds200 v = true) :
    200 < F (evalDiag v) := by
  unfold fExceeds200 at h
  simp only [decide_eq_true_eq] at h
  have hcoord : ∀ j : Fin 8,
      ((if l1NormFour v < |eval48 v j| then |eval48 v j| - l1NormFour v else 0 : Int) : ℝ) / S48R ≤
      |matEntry (evalDiag v) j| := by
    intro j
    have he := eval48_err v j
    have htri := abs_sub_abs_le_abs_sub ((eval48 v j : ℝ) / S48R) (matEntry (evalDiag v) j)
    rw [abs_sub_comm] at htri
    split_ifs with hlt
    · have hS := S48R_pos
      have habs : |(eval48 v j : ℝ) / S48R| = (|eval48 v j| : ℝ) / S48R := by
        rw [abs_div, abs_of_pos hS]
      rw [habs] at htri
      push_cast; rw [sub_div]; linarith
    · simp only [Int.cast_zero, zero_div, abs_nonneg]
  have hsq : ∀ j : Fin 8,
      (((if l1NormFour v < |eval48 v j| then |eval48 v j| - l1NormFour v else 0 : Int) *
        (if l1NormFour v < |eval48 v j| then |eval48 v j| - l1NormFour v else 0 : Int) : Int) : ℝ) / S48R ^ 2 ≤
      (matEntry (evalDiag v) j) ^ 2 := by
    intro j
    have hc := hcoord j
    have hnn : (0 : ℝ) ≤ ((if l1NormFour v < |eval48 v j| then |eval48 v j| - l1NormFour v else 0 : Int) : ℝ) / S48R := by
      split_ifs with hlt
      · exact div_nonneg (by have : (l1NormFour v : ℝ) < (|eval48 v j| : ℝ) := by exact_mod_cast hlt
                             push_cast; linarith) S48R_pos.le
      · simp
    have hp := pow_le_pow_left₀ hnn hc 2
    rw [sq_abs, div_pow, pow_two] at hp
    simpa [Int.cast_mul, pow_two] using hp
  have hF : F (evalDiag v) = ∑ j : Fin 8, (matEntry (evalDiag v) j) ^ 2 := by
    rw [Fin.sum_univ_eight]
    simp only [F, Boundary.sq, normSq_apply, matEntry]; ring
  have hlt_r : (200 : ℝ) * S48R ^ 2 <
      ∑ j : Fin 8, (((if l1NormFour v < |eval48 v j| then |eval48 v j| - l1NormFour v else 0 : Int) *
        (if l1NormFour v < |eval48 v j| then |eval48 v j| - l1NormFour v else 0 : Int) : Int) : ℝ) := by
    rw [Fin.sum_univ_eight]
    have hr := (Int.cast_lt (R := ℝ)).mpr h
    convert hr using 1
    · unfold S48R; push_cast; ring
    · simp only [Int.cast_add]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) => hsq j
  simp only [div_eq_mul_inv, ← Finset.sum_mul] at hsum
  rw [← hF, ← div_eq_mul_inv] at hsum
  have hS2 : 0 < S48R ^ 2 := sq_pos_of_pos S48R_pos
  have hdiv : (200 : ℝ) < (∑ j : Fin 8, (((if l1NormFour v < |eval48 v j| then |eval48 v j| - l1NormFour v else 0 : Int) *
      (if l1NormFour v < |eval48 v j| then |eval48 v j| - l1NormFour v else 0 : Int) : Int) : ℝ)) / S48R ^ 2 :=
    (lt_div_iff₀ hS2).mpr hlt_r
  linarith

theorem fScaledExceeds112_sound {num den : Int} {α : ℝ} {v : Five.Four ℤ}
    (hnum : 0 < num) (hden : 0 < den) (hα : α ^ 2 = (num : ℝ) / (den : ℝ))
    (h : fScaledExceeds112 num den v = true) :
    112 < F (scaleMat α (evalDiag v)) := by
  unfold fScaledExceeds112 at h
  simp only [decide_eq_true_eq] at h
  have hcoord : ∀ j : Fin 8,
      ((if l1NormFour v < |eval48 v j| then |eval48 v j| - l1NormFour v else 0 : Int) : ℝ) / S48R ≤
      |matEntry (evalDiag v) j| := by
    intro j
    have he := eval48_err v j
    have htri := abs_sub_abs_le_abs_sub ((eval48 v j : ℝ) / S48R) (matEntry (evalDiag v) j)
    rw [abs_sub_comm] at htri
    split_ifs with hlt
    · have hS := S48R_pos
      have habs : |(eval48 v j : ℝ) / S48R| = (|eval48 v j| : ℝ) / S48R := by
        rw [abs_div, abs_of_pos hS]
      rw [habs] at htri; push_cast; rw [sub_div]; linarith
    · simp only [Int.cast_zero, zero_div, abs_nonneg]
  have hsq : ∀ j : Fin 8,
      (((if l1NormFour v < |eval48 v j| then |eval48 v j| - l1NormFour v else 0 : Int) : ℝ)) ^ 2 ≤
      S48R ^ 2 * (matEntry (evalDiag v) j) ^ 2 := by
    intro j
    have hc := hcoord j
    have hnn : (0 : ℝ) ≤ ((if l1NormFour v < |eval48 v j| then |eval48 v j| - l1NormFour v else 0 : Int) : ℝ) / S48R := by
      split_ifs with hlt
      · exact div_nonneg (by have : (l1NormFour v : ℝ) < (|eval48 v j| : ℝ) := by exact_mod_cast hlt
                             push_cast; linarith) S48R_pos.le
      · simp
    have hp := pow_le_pow_left₀ hnn hc 2
    rw [sq_abs, div_pow, div_le_iff₀ (sq_pos_of_pos S48R_pos)] at hp
    linarith
  have hnumr : (0 : ℝ) < (num : ℝ) := by exact_mod_cast hnum
  have hdenr : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hα4 : α ^ 4 = (num : ℝ) ^ 2 / (den : ℝ) ^ 2 := by
    have : α ^ 4 = (α ^ 2) ^ 2 := by ring
    rw [this, hα, div_pow]
  have hα4i : (α ^ 4)⁻¹ = (den : ℝ) ^ 2 / (num : ℝ) ^ 2 := by rw [hα4, inv_div]
  have hF : F (scaleMat α (evalDiag v)) =
      ((matEntry (evalDiag v) 0) ^ 2 + (matEntry (evalDiag v) 1) ^ 2 +
       (matEntry (evalDiag v) 6) ^ 2 + (matEntry (evalDiag v) 7) ^ 2) +
      ((num : ℝ) ^ 2 / (den : ℝ) ^ 2) * ((matEntry (evalDiag v) 2) ^ 2 + (matEntry (evalDiag v) 3) ^ 2) +
      ((den : ℝ) ^ 2 / (num : ℝ) ^ 2) * ((matEntry (evalDiag v) 4) ^ 2 + (matEntry (evalDiag v) 5) ^ 2) := by
    rw [scaleMat_F, hα4i, hα4]
    simp only [normSq_apply, matEntry]; ring
  let lo : Fin 8 → ℝ := fun j =>
    ((if l1NormFour v < |eval48 v j| then |eval48 v j| - l1NormFour v else 0 : Int) : ℝ)
  have hlt_r : (112 : ℝ) * S48R ^ 2 * (num : ℝ) ^ 2 * (den : ℝ) ^ 2 <
      (lo 0 ^ 2 + lo 1 ^ 2 + lo 6 ^ 2 + lo 7 ^ 2) * (num : ℝ) ^ 2 * (den : ℝ) ^ 2 +
      (lo 2 ^ 2 + lo 3 ^ 2) * (num : ℝ) ^ 4 +
      (lo 4 ^ 2 + lo 5 ^ 2) * (den : ℝ) ^ 4 := by
    have hr := (Int.cast_lt (R := ℝ)).mpr h
    convert hr using 1 <;> (simp only [lo, S48R]; push_cast; ring)
  have hS2 : 0 < S48R ^ 2 := sq_pos_of_pos S48R_pos
  have hnd2 : 0 < (num : ℝ) ^ 2 * (den : ℝ) ^ 2 := by positivity
  have hmul : (112 : ℝ) * S48R ^ 2 * (num : ℝ) ^ 2 * (den : ℝ) ^ 2 <
      S48R ^ 2 * (num : ℝ) ^ 2 * (den : ℝ) ^ 2 * F (scaleMat α (evalDiag v)) := by
    rw [hF]
    have hsimp : S48R ^ 2 * (num : ℝ) ^ 2 * (den : ℝ) ^ 2 *
        (((matEntry (evalDiag v) 0) ^ 2 + (matEntry (evalDiag v) 1) ^ 2 +
          (matEntry (evalDiag v) 6) ^ 2 + (matEntry (evalDiag v) 7) ^ 2) +
         ((num : ℝ) ^ 2 / (den : ℝ) ^ 2) * ((matEntry (evalDiag v) 2) ^ 2 + (matEntry (evalDiag v) 3) ^ 2) +
         ((den : ℝ) ^ 2 / (num : ℝ) ^ 2) * ((matEntry (evalDiag v) 4) ^ 2 + (matEntry (evalDiag v) 5) ^ 2)) =
        (num : ℝ) ^ 2 * (den : ℝ) ^ 2 * (S48R ^ 2 * (matEntry (evalDiag v) 0) ^ 2 +
          S48R ^ 2 * (matEntry (evalDiag v) 1) ^ 2 + S48R ^ 2 * (matEntry (evalDiag v) 6) ^ 2 +
          S48R ^ 2 * (matEntry (evalDiag v) 7) ^ 2) +
        (num : ℝ) ^ 4 * (S48R ^ 2 * (matEntry (evalDiag v) 2) ^ 2 + S48R ^ 2 * (matEntry (evalDiag v) 3) ^ 2) +
        (den : ℝ) ^ 4 * (S48R ^ 2 * (matEntry (evalDiag v) 4) ^ 2 + S48R ^ 2 * (matEntry (evalDiag v) 5) ^ 2) := by
      field_simp
    rw [hsimp]
    have h0 : lo 0 ^ 2 ≤ S48R ^ 2 * (matEntry (evalDiag v) 0) ^ 2 := hsq 0
    have h1 : lo 1 ^ 2 ≤ S48R ^ 2 * (matEntry (evalDiag v) 1) ^ 2 := hsq 1
    have h2 : lo 2 ^ 2 ≤ S48R ^ 2 * (matEntry (evalDiag v) 2) ^ 2 := hsq 2
    have h3 : lo 3 ^ 2 ≤ S48R ^ 2 * (matEntry (evalDiag v) 3) ^ 2 := hsq 3
    have h4 : lo 4 ^ 2 ≤ S48R ^ 2 * (matEntry (evalDiag v) 4) ^ 2 := hsq 4
    have h5 : lo 5 ^ 2 ≤ S48R ^ 2 * (matEntry (evalDiag v) 5) ^ 2 := hsq 5
    have h6 : lo 6 ^ 2 ≤ S48R ^ 2 * (matEntry (evalDiag v) 6) ^ 2 := hsq 6
    have h7 : lo 7 ^ 2 ≤ S48R ^ 2 * (matEntry (evalDiag v) 7) ^ 2 := hsq 7
    have hn4 : 0 ≤ (num : ℝ) ^ 4 := by positivity
    have hd4 : 0 ≤ (den : ℝ) ^ 4 := by positivity
    have m1 := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (add_le_add h0 h1) h6) h7) hnd2.le
    have m2 := mul_le_mul_of_nonneg_left (add_le_add h2 h3) hn4
    have m3 := mul_le_mul_of_nonneg_left (add_le_add h4 h5) hd4
    linarith
  have hc : 0 < S48R ^ 2 * (num : ℝ) ^ 2 * (den : ℝ) ^ 2 := by positivity
  nlinarith only [hmul, hc]

private lemma div_round_err (a d : Int) (hd : 0 < d) :
    |(a : ℝ) / (d : ℝ) - ((a / d : Int) : ℝ)| ≤ 1 := by
  have h1 : d * (a / d) + a % d = a := by rw [Int.emod_def]; omega
  have h2 : 0 ≤ a % d := Int.emod_nonneg a (by omega)
  have h3 : a % d < d := Int.emod_lt_of_pos a hd
  have h1r : (d : ℝ) * ((a / d : Int) : ℝ) + ((a % d : Int) : ℝ) = (a : ℝ) := by exact_mod_cast h1
  have h2r : (0 : ℝ) ≤ ((a % d : Int) : ℝ) := by exact_mod_cast h2
  have h3r : ((a % d : Int) : ℝ) < (d : ℝ) := by exact_mod_cast h3
  have hdr : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have heq : (a : ℝ) / (d : ℝ) - ((a / d : Int) : ℝ) = ((a % d : Int) : ℝ) / (d : ℝ) := by
    field_simp; linarith
  rw [heq, abs_of_nonneg (div_nonneg h2r hdr.le), div_le_one hdr]
  linarith

/-- For any `v` with `l1NormFour v ≤ 100` and `α² = num/den ∈ [1/2, 2]`, `evalMat32 num den v`
approximates `scaleMat α (evalDiag v)` with `√F(diff) ≤ 4 / S32` (matching `CoverGeom.moved_sound`). -/
theorem evalMat32_err {num den : Int} {α : ℝ} {v : Five.Four ℤ}
    (hnum : 0 < num) (hden : 0 < den) (hα : α ^ 2 = (num : ℝ) / (den : ℝ))
    (hratio1 : (num : ℝ) ≤ 2 * (den : ℝ)) (hratio2 : (den : ℝ) ≤ 2 * (num : ℝ))
    (hl1 : l1NormFour v ≤ 100) :
    Real.sqrt (F (Boundary.diff (scaleMat α (evalDiag v)) (toMat (evalMat32 num den v)))) ≤ 4 * toR 1 := by
  have hS32 := S32R_pos
  have hS48 : S48R = 65536 * S32R := by unfold S48R S32R S48 S32; norm_num
  have hl1r : (l1NormFour v : ℝ) ≤ 100 := by exact_mod_cast hl1
  have hnumr : (0 : ℝ) < (num : ℝ) := by exact_mod_cast hnum
  have hdenr : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hplain : ∀ j : Fin 8,
      |matEntry (evalDiag v) j - toR (eval48 v j / 65536)| ≤ 11 / 10 * toR 1 := by
    intro j
    have he := eval48_err v j
    have hr := div_round_err (eval48 v j) 65536 (by decide)
    have hdiv : |(eval48 v j : ℝ) / S48R - toR (eval48 v j / 65536)| ≤ toR 1 := by
      have heq : (eval48 v j : ℝ) / S48R - toR (eval48 v j / 65536) =
          ((eval48 v j : ℝ) / 65536 - ((eval48 v j / 65536 : Int) : ℝ)) / S32R := by
        unfold toR; rw [hS48]; field_simp
      rw [heq, abs_div, abs_of_pos hS32]
      simp only [toR, Int.cast_one]
      exact div_le_div_of_nonneg_right (by simpa using hr) hS32.le
    have htri := abs_add_le (matEntry (evalDiag v) j - (eval48 v j : ℝ) / S48R)
      ((eval48 v j : ℝ) / S48R - toR (eval48 v j / 65536))
    have hsub : (matEntry (evalDiag v) j - (eval48 v j : ℝ) / S48R) +
        ((eval48 v j : ℝ) / S48R - toR (eval48 v j / 65536)) =
        matEntry (evalDiag v) j - toR (eval48 v j / 65536) := by ring
    rw [hsub] at htri
    have h100 : (l1NormFour v : ℝ) / S48R ≤ 1 / 10 * toR 1 := by
      simp only [toR, Int.cast_one]; rw [hS48]; field_simp; nlinarith
    linarith
  have hsc : ∀ (j : Fin 8) (p q : Int), 0 < p → 0 < q → (p : ℝ) ≤ 2 * (q : ℝ) →
      |(p : ℝ) / (q : ℝ) * matEntry (evalDiag v) j - toR ((eval48 v j * p) / (q * 65536))| ≤
      11 / 10 * toR 1 := by
    intro j p q hp hq hpq
    have hpr : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have he := eval48_err v j
    have hr := div_round_err (eval48 v j * p) (q * 65536) (by positivity)
    have hdiv : |(p : ℝ) / (q : ℝ) * ((eval48 v j : ℝ) / S48R) -
        toR ((eval48 v j * p) / (q * 65536))| ≤ toR 1 := by
      have heq : (p : ℝ) / (q : ℝ) * ((eval48 v j : ℝ) / S48R) -
          toR ((eval48 v j * p) / (q * 65536)) =
          (((eval48 v j * p : Int) : ℝ) / ((q * 65536 : Int) : ℝ) -
            (((eval48 v j * p) / (q * 65536) : Int) : ℝ)) / S32R := by
        unfold toR; rw [hS48]; push_cast; field_simp
      rw [heq, abs_div, abs_of_pos hS32]
      simp only [toR, Int.cast_one]
      exact div_le_div_of_nonneg_right hr hS32.le
    have hmul : |(p : ℝ) / (q : ℝ) * matEntry (evalDiag v) j -
        (p : ℝ) / (q : ℝ) * ((eval48 v j : ℝ) / S48R)| ≤ 2 * ((l1NormFour v : ℝ) / S48R) := by
      rw [← mul_sub, abs_mul, abs_of_pos (div_pos hpr hqr)]
      have h2 : (p : ℝ) / (q : ℝ) ≤ 2 := (div_le_iff₀ hqr).mpr hpq
      exact mul_le_mul h2 he (abs_nonneg _) (by norm_num)
    have htri := abs_add_le
      ((p : ℝ) / (q : ℝ) * matEntry (evalDiag v) j - (p : ℝ) / (q : ℝ) * ((eval48 v j : ℝ) / S48R))
      ((p : ℝ) / (q : ℝ) * ((eval48 v j : ℝ) / S48R) - toR ((eval48 v j * p) / (q * 65536)))
    have hsub : ((p : ℝ) / (q : ℝ) * matEntry (evalDiag v) j - (p : ℝ) / (q : ℝ) * ((eval48 v j : ℝ) / S48R)) +
        ((p : ℝ) / (q : ℝ) * ((eval48 v j : ℝ) / S48R) - toR ((eval48 v j * p) / (q * 65536))) =
        (p : ℝ) / (q : ℝ) * matEntry (evalDiag v) j - toR ((eval48 v j * p) / (q * 65536)) := by ring
    rw [hsub] at htri
    have h100 : 2 * ((l1NormFour v : ℝ) / S48R) ≤ 1 / 10 * toR 1 := by
      simp only [toR, Int.cast_one]; rw [hS48]; field_simp; nlinarith
    linarith
  have hsq : F (Boundary.diff (scaleMat α (evalDiag v)) (toMat (evalMat32 num den v))) ≤ (4 * toR 1) ^ 2 := by
    have h11 : (11 / 10 * toR 1) ^ 2 * 8 ≤ (4 * toR 1) ^ 2 := by
      have hnn := sq_nonneg (toR 1); nlinarith
    have hb := fun j => pow_le_pow_left₀ (abs_nonneg _) (hplain j) 2
    have hsc1 := fun j => pow_le_pow_left₀ (abs_nonneg _) (hsc j num den hnum hden hratio1) 2
    have hsc2 := fun j => pow_le_pow_left₀ (abs_nonneg _) (hsc j den num hden hnum hratio2) 2
    have hαi : (α ^ 2)⁻¹ = (den : ℝ) / (num : ℝ) := by rw [hα, inv_div]
    simp only [F, Boundary.sq, Boundary.diff, scaleMat, toMat, toC, evalMat32, normSq_apply,
      sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero, hα, inv_div, ← pow_two]
    have e0 := hb 0; have e1 := hb 1; have e2 := hsc1 2; have e3 := hsc1 3
    have e4 := hsc2 4; have e5 := hsc2 5; have e6 := hb 6; have e7 := hb 7
    simp only [sq_abs, matEntry] at e0 e1 e2 e3 e4 e5 e6 e7
    linarith
  rw [← Real.sqrt_sq (show 0 ≤ 4 * toR 1 by positivity [toR_nonneg (a := 1) (by decide)])]
  exact Real.sqrt_le_sqrt hsq

/-- `F` and `√F` bounds directly from `evalMat32`: if `√F(m - toMat g) ≤ 4/S32`, then
`size_F(m) ≤ size_F(g) + 4/S32` and `size_F(g) - 4/S32 ≤ size_F(m)`. -/
lemma sqrt_F_bounds_of_diff {m : Mat} {g : FMat}
    (herr : Real.sqrt (F (Boundary.diff m (toMat g))) ≤ 4 * toR 1) :
    Real.sqrt (F m) ≤ Real.sqrt (F (toMat g)) + 4 * toR 1 ∧
    Real.sqrt (F (toMat g)) - 4 * toR 1 ≤ Real.sqrt (F m) := by
  have hFnn : ∀ x : Mat, 0 ≤ F x := fun x => add_nonneg (positive _) (positive _)
  have htri : ∀ x y : Mat, Real.sqrt (F ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩) ≤
      Real.sqrt (F x) + Real.sqrt (F y) := by
    intro x y
    have h1 := Boundary.triangle (x.a, x.b) (y.a, y.b)
    have h2 := Boundary.triangle (x.c, x.d) (y.c, y.d)
    apply le_of_sq_le_sq _ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [Real.sq_sqrt (hFnn _), add_sq, Real.sq_sqrt (hFnn _), Real.sq_sqrt (hFnn _)]
    have hcs : size (x.a, x.b) * size (y.a, y.b) + size (x.c, x.d) * size (y.c, y.d) ≤
        Real.sqrt (F x) * Real.sqrt (F y) := by
      apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      rw [mul_pow, Real.sq_sqrt (hFnn _), Real.sq_sqrt (hFnn _)]
      have s1 := size_sq (x.a, x.b); have s2 := size_sq (y.a, y.b)
      have s3 := size_sq (x.c, x.d); have s4 := size_sq (y.c, y.d)
      have hFx : F x = size (x.a, x.b) ^ 2 + size (x.c, x.d) ^ 2 := by
        rw [s1, s3]; unfold F; rfl
      have hFy : F y = size (y.a, y.b) ^ 2 + size (y.c, y.d) ^ 2 := by
        rw [s2, s4]; unfold F; rfl
      rw [hFx, hFy]
      nlinarith [sq_nonneg (size (x.a, x.b) * size (y.c, y.d) - size (x.c, x.d) * size (y.a, y.b))]
    have h1sq := pow_le_pow_left₀ (spos _) h1 2
    have h2sq := pow_le_pow_left₀ (spos _) h2 2
    rw [size_sq, add_sq, size_sq, size_sq] at h1sq h2sq
    have hFxy : F ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩ =
        Boundary.sq ((x.a, x.b) + (y.a, y.b)) + Boundary.sq ((x.c, x.d) + (y.c, y.d)) := rfl
    rw [hFxy]; unfold F at hcs ⊢; linarith
  constructor
  · have hm : m = ⟨(toMat g).a + (Boundary.diff m (toMat g)).a,
                    (toMat g).b + (Boundary.diff m (toMat g)).b,
                    (toMat g).c + (Boundary.diff m (toMat g)).c,
                    (toMat g).d + (Boundary.diff m (toMat g)).d⟩ := by
      apply same <;> simp [Boundary.diff]
    have h := htri (toMat g) (Boundary.diff m (toMat g))
    rw [← hm] at h; linarith
  · have hneg : F (Boundary.diff (toMat g) m) = F (Boundary.diff m (toMat g)) := by
      simp only [F, Boundary.sq, Boundary.diff]
      have f : ∀ u w : ℂ, normSq (u - w) = normSq (w - u) := fun u w => by
        rw [← neg_sub, normSq_neg]
      simp only [f]
    have hg : toMat g = ⟨m.a + (Boundary.diff (toMat g) m).a,
                         m.b + (Boundary.diff (toMat g) m).b,
                         m.c + (Boundary.diff (toMat g) m).c,
                         m.d + (Boundary.diff (toMat g) m).d⟩ := by
      apply same <;> simp [Boundary.diff]
    have h := htri m (Boundary.diff (toMat g) m)
    rw [← hg, hneg] at h; linarith

end EvalSound

/-! ## Part 4: Sub-unit Bloch-sphere norm bounds and pure-`Nat` pruning primitives -/

noncomputable section BlochSubUnit
open Classical

/-- For ANY nonzero vector `u₀` with `Boundary.sq u₀ ≤ 1` (no exact unit length needed!):
`size (m · perp u₀) * ‖x ∧ u₀‖ - size (m · u₀) * ‖⟨x, u₀⟩‖ ≤ size (m · x)`. -/
theorem bloch_norm_lb_le_one (m : Mat) (u₀ x : Vec)
    (hpos : 0 < Boundary.sq u₀) (hle : Boundary.sq u₀ ≤ 1) :
    size (Boundary.act m (perp u₀)) * ‖wedge x u₀‖ -
      size (Boundary.act m u₀) * ‖dot x u₀‖ ≤ size (Boundary.act m x) := by
  set s : ℝ := size u₀
  have hs_pos : 0 < s := by
    have hsq : s ^ 2 = Boundary.sq u₀ := size_sq u₀
    have hnn : 0 ≤ s := spos u₀
    nlinarith
  have hs_le : s ≤ 1 := by
    have hsq : s ^ 2 = Boundary.sq u₀ := size_sq u₀
    nlinarith [spos u₀]
  let invS : ℂ := ((s⁻¹ : ℝ) : ℂ)
  let v₀ : Vec := Boundary.scale invS u₀
  have hv_sq : Boundary.sq v₀ = 1 := by
    rw [Boundary.scaled]
    simp only [invS, Complex.normSq_ofReal, ← pow_two, inv_pow, ← size_sq u₀]
    exact inv_mul_cancel₀ (pow_ne_zero 2 hs_pos.ne')
  have hbl := M036.CoverBase.bloch_norm_lb m v₀ x hv_sq
  have hperp : perp v₀ = Boundary.scale invS (perp u₀) := by
    apply Prod.ext <;> simp [perp, v₀, Boundary.scale, invS]
  have hact_p : Boundary.act m (perp v₀) = Boundary.scale invS (Boundary.act m (perp u₀)) := by
    rw [hperp]; apply Prod.ext <;> simp [Boundary.act, Boundary.scale]; ring; ring
  have hact_v : Boundary.act m v₀ = Boundary.scale invS (Boundary.act m u₀) := by
    apply Prod.ext <;> simp [Boundary.act, Boundary.scale, v₀]; ring; ring
  have hwedge : wedge x v₀ = invS * wedge x u₀ := by
    simp [wedge, v₀, Boundary.scale]; ring
  have hdot : dot x v₀ = invS * dot x u₀ := by
    simp [dot, v₀, Boundary.scale, invS]; ring
  have hnorm_invS : ‖invS‖ = s⁻¹ := by
    simp [invS, abs_of_pos hs_pos]
  rw [hact_p, hact_v, hwedge, hdot, Boundary.size_scale, Boundary.size_scale,
      norm_mul, norm_mul, hnorm_invS] at hbl
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs_pos
  have hmul := mul_le_mul_of_nonneg_left hbl hs2.le
  have hlhs : s ^ 2 * (s⁻¹ * size (Boundary.act m (perp u₀)) * (s⁻¹ * ‖wedge x u₀‖) -
      s⁻¹ * size (Boundary.act m u₀) * (s⁻¹ * ‖dot x u₀‖)) =
      size (Boundary.act m (perp u₀)) * ‖wedge x u₀‖ - size (Boundary.act m u₀) * ‖dot x u₀‖ := by
    field_simp [hs_pos.ne']
  rw [hlhs] at hmul
  have hs2_le : s ^ 2 * size (Boundary.act m x) ≤ size (Boundary.act m x) := by
    nlinarith [spos (Boundary.act m x), size_sq u₀]
  linarith

/-- Fast Bloch lower bound for any nonzero `u₀` with `Boundary.sq u₀ ≤ 1`:
`size (m · perp u₀) * ‖x ∧ u₀‖ - size (m · u₀) * size x ≤ size (m · x)`. -/
theorem bloch_norm_fast_lb_le_one (m : Mat) (u₀ x : Vec)
    (hpos : 0 < Boundary.sq u₀) (hle : Boundary.sq u₀ ≤ 1) :
    size (Boundary.act m (perp u₀)) * ‖wedge x u₀‖ -
      size (Boundary.act m u₀) * size x ≤ size (Boundary.act m x) := by
  have h1 := bloch_norm_lb_le_one m u₀ x hpos hle
  have h2 : ‖dot x u₀‖ ≤ size x := by
    have hc := Boundary.cauchy x u₀
    have hu : size u₀ ≤ 1 := by
      have hsq := size_sq u₀; nlinarith [spos u₀]
    nlinarith [spos x]
  have h3 := mul_le_mul_of_nonneg_left h2 (spos (Boundary.act m u₀))
  linarith

end BlochSubUnit

/-! ## Part 5: Pure-`Nat` offset-encoded (`OX = 32768`, `OV = 1024`) cluster and leaf checkers -/

/-- Pure-`Nat` cluster Bloch norm check with 1-mul pre-filter, `bloch_fast`, and banded `bloch_dot`
(ZERO square roots, ZERO divisions).
`x1r..x2i` encode `1024 * xq + 32768`, `v1r..v2i` encode `1024 * u₀ + 1024`. -/
def checkBlochClusterNat
    (x1r x1i x2r x2i xnorm10 thr10 : Nat)
    (v1r v1i v2r v2i a10 b10 : Nat) : Bool :=
  -- 1-mul pre-filter: if a10 * xnorm10 ≤ thr10 * 1024 then bloch cannot prune!
  if Nat.ble (a10 * xnorm10) (thr10 * 1024) then false
  else
    let wrp := x1r * v2r + x2i * v1i + 32768 * (v2i + v1r) + 1024 * (x1i + x2r)
    let wrm := x1i * v2i + x2r * v1r + 32768 * (v2r + v1i) + 1024 * (x1r + x2i)
    let wr := absDiff wrp wrm
    let wip := x1r * v2i + x1i * v2r + 32768 * (v1i + v1r) + 1024 * (x2r + x2i)
    let wim := x2r * v1i + x2i * v1r + 32768 * (v2i + v2r) + 1024 * (x1r + x1i)
    let wi := absDiff wip wim
    let aw2 := (a10 * a10) * (wr * wr + wi * wi)
    let t6 := thr10 * 1048576
    let t6sq := t6 * t6
    if Nat.ble aw2 t6sq then false
    else
      let rfast := thr10 * 1024 + b10 * xnorm10
      if Nat.blt (rfast * rfast * 1048576) aw2 then true
      else
        -- Banded dot check: T + √B < √A  ↔  T² + B < A ∧ 4 T² B < (A - T² - B)²
        let drp := x1r * v1r + x1i * v1i + x2r * v2r + x2i * v2i + 134217728
        let drm := 32768 * (v1r + v1i + v2r + v2i) + 1024 * (x1r + x1i + x2r + x2i)
        let dr := absDiff drp drm
        let dip := x1i * v1r + x2i * v2r + 32768 * (v1i + v2i) + 1024 * (x1r + x2r)
        let dim := x1r * v1i + x2r * v2i + 32768 * (v1r + v2r) + 1024 * (x1i + x2i)
        let di := absDiff dip dim
        let b2d2 := (b10 * b10) * (dr * dr + di * di)
        let tb := t6sq + b2d2
        if Nat.ble aw2 tb then false
        else
          let diff := aw2 - tb
          Nat.blt (4 * t6sq * b2d2) (diff * diff)

/-- Pure-`Nat` single-move 10-bit matrix-vector norm check with bigger-row-first early exit.
Returns `true` if `‖mq * xq‖ > thr10 / 1024` (where `m0..m7` and `x1r..x2i` are offset by 32768). -/
def checkLeafNormNat
    (m0 m1 m2 m3 m4 m5 m6 m7 : Nat) (row1First : Bool)
    (x1r x1i x2r x2i thr10 : Nat) : Bool :=
  let thr4 := thr10 * 1024
  let thrSq := thr4 * thr4
  let sx := x1r + x1i + x2r + x2i
  let sxr := x1r + x2r
  let sxi := x1i + x2i
  let row1Sq :=
    let r1p := m0 * x1r + m2 * x2r + 32768 * (m1 + m3 + sxi)
    let r1m := m1 * x1i + m3 * x2i + 32768 * (m0 + m2 + sxr)
    let r1 := absDiff r1p r1m
    let i1p := m0 * x1i + m1 * x1r + m2 * x2i + m3 * x2r + 4294967296
    let i1m := 32768 * (m0 + m1 + m2 + m3 + sx)
    let i1 := absDiff i1p i1m
    r1 * r1 + i1 * i1
  let row2Sq :=
    let r2p := m4 * x1r + m6 * x2r + 32768 * (m5 + m7 + sxi)
    let r2m := m5 * x1i + m7 * x2i + 32768 * (m4 + m6 + sxr)
    let r2 := absDiff r2p r2m
    let i2p := m4 * x1i + m5 * x1r + m6 * x2i + m7 * x2r + 4294967296
    let i2m := 32768 * (m4 + m5 + m6 + m7 + sx)
    let i2 := absDiff i2p i2m
    r2 * r2 + i2 * i2
  if row1First then
    let s1 := row1Sq
    if Nat.blt thrSq s1 then true else Nat.blt thrSq (s1 + row2Sq)
  else
    let s2 := row2Sq
    if Nat.blt thrSq s2 then true else Nat.blt thrSq (s2 + row1Sq)

/-- Pure-`Nat` 10-bit wedge norm check: certifies `‖xq ∧ yq‖ > thr10 / 1024`
where both `xq` and `yq` are encoded with offset `32768` at scale `1024`. -/
def checkWedge10Nat
    (x1r x1i x2r x2i y1r y1i y2r y2i thr10 : Nat) : Bool :=
  let wrp := x1r * y2r + x2i * y1i + 32768 * (y2i + y1r + x1i + x2r)
  let wrm := x1i * y2i + x2r * y1r + 32768 * (y2r + y1i + x1r + x2i)
  let wr := absDiff wrp wrm
  let wip := x1r * y2i + x1i * y2r + 32768 * (y1i + y1r + x2r + x2i)
  let wim := x2r * y1i + x2i * y1r + 32768 * (y2i + y2r + x1r + x1i)
  let wi := absDiff wip wim
  let thr4 := thr10 * 1024
  Nat.blt (thr4 * thr4) (wr * wr + wi * wi)

noncomputable section NatPruneSound
open Classical

private lemma bloch_nat_sqrt_ineq {t6 b2d2 aw2 : Nat}
    (hgt1 : t6 * t6 + b2d2 < aw2)
    (hgt2 : 4 * (t6 * t6) * b2d2 < (aw2 - (t6 * t6 + b2d2)) * (aw2 - (t6 * t6 + b2d2))) :
    (t6 : ℝ) + Real.sqrt (b2d2 : ℝ) < Real.sqrt (aw2 : ℝ) := by
  have hgt1_r : (t6 : ℝ) ^ 2 + (b2d2 : ℝ) < (aw2 : ℝ) := by
    have : ((t6 * t6 + b2d2 : Nat) : ℝ) < (aw2 : ℝ) := by exact_mod_cast hgt1
    push_cast at this; linarith
  have hgt2_r : 4 * (t6 : ℝ) ^ 2 * (b2d2 : ℝ) < ((aw2 : ℝ) - ((t6 : ℝ) ^ 2 + (b2d2 : ℝ))) ^ 2 := by
    have hlt_r : ((4 * (t6 * t6) * b2d2 : Nat) : ℝ) <
        (((aw2 - (t6 * t6 + b2d2)) * (aw2 - (t6 * t6 + b2d2)) : Nat) : ℝ) := by
      exact_mod_cast hgt2
    have hsub : ((aw2 - (t6 * t6 + b2d2) : Nat) : ℝ) = (aw2 : ℝ) - ((t6 : ℝ) ^ 2 + (b2d2 : ℝ)) := by
      rw [Nat.cast_sub hgt1.le]; push_cast; ring
    push_cast at hlt_r
    rw [hsub, ← pow_two] at hlt_r
    linarith
  have hTnn : 0 ≤ (t6 : ℝ) := Nat.cast_nonneg t6
  have hBnn : 0 ≤ Real.sqrt (b2d2 : ℝ) := Real.sqrt_nonneg _
  have hBsq : Real.sqrt (b2d2 : ℝ) ^ 2 = (b2d2 : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hAsq : Real.sqrt (aw2 : ℝ) ^ 2 = (aw2 : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hcross : 2 * (t6 : ℝ) * Real.sqrt (b2d2 : ℝ) < (aw2 : ℝ) - ((t6 : ℝ) ^ 2 + (b2d2 : ℝ)) := by
    by_contra! hle
    have hp := pow_le_pow_left₀ (by linarith) hle 2
    have h4 : (2 * (t6 : ℝ) * Real.sqrt (b2d2 : ℝ)) ^ 2 = 4 * (t6 : ℝ) ^ 2 * (b2d2 : ℝ) := by
      rw [mul_pow, mul_pow, hBsq]; ring
    linarith
  have hsq_lt : ((t6 : ℝ) + Real.sqrt (b2d2 : ℝ)) ^ 2 < Real.sqrt (aw2 : ℝ) ^ 2 := by
    have hexp : ((t6 : ℝ) + Real.sqrt (b2d2 : ℝ)) ^ 2 =
        (t6 : ℝ) ^ 2 + 2 * (t6 : ℝ) * Real.sqrt (b2d2 : ℝ) + (b2d2 : ℝ) := by
      rw [add_sq, hBsq]
    linarith
  by_contra! hge
  have hp := pow_le_pow_left₀ (Real.sqrt_nonneg _) hge 2
  linarith

private lemma bloch_nat_dot_sq {u₀ xq : Vec} {x1r x1i x2r x2i v1r v1i v2r v2i : Nat}
    (hx1r : (x1r : ℝ) - 32768 = 1024 * xq.1.re) (hx1i : (x1i : ℝ) - 32768 = 1024 * xq.1.im)
    (hx2r : (x2r : ℝ) - 32768 = 1024 * xq.2.re) (hx2i : (x2i : ℝ) - 32768 = 1024 * xq.2.im)
    (hv1r : (v1r : ℝ) - 1024 = 1024 * u₀.1.re) (hv1i : (v1i : ℝ) - 1024 = 1024 * u₀.1.im)
    (hv2r : (v2r : ℝ) - 1024 = 1024 * u₀.2.re) (hv2i : (v2i : ℝ) - 1024 = 1024 * u₀.2.im) :
    let drp := x1r * v1r + x1i * v1i + x2r * v2r + x2i * v2i + 134217728
    let drm := 32768 * (v1r + v1i + v2r + v2i) + 1024 * (x1r + x1i + x2r + x2i)
    let dr := absDiff drp drm
    let dip := x1i * v1r + x2i * v2r + 32768 * (v1i + v2i) + 1024 * (x1r + x2r)
    let dim := x1r * v1i + x2r * v2i + 32768 * (v1r + v2r) + 1024 * (x1i + x2i)
    let di := absDiff dip dim
    ((dr * dr + di * di : Nat) : ℝ) = 1024 ^ 4 * normSq (dot xq u₀) := by
  intro drp drm dr dip dim di
  have hdr : ((drp : Nat) : ℝ) - ((drm : Nat) : ℝ) = 1024 ^ 2 * (dot xq u₀).re := by
    simp only [drp, drm, dot, add_re, mul_re, conj_re, conj_im]; push_cast
    linear_combination
      ((v1r : ℝ) - 1024) * hx1r + 1024 * xq.1.re * hv1r
      + ((v1i : ℝ) - 1024) * hx1i + 1024 * xq.1.im * hv1i
      + ((v2r : ℝ) - 1024) * hx2r + 1024 * xq.2.re * hv2r
      + ((v2i : ℝ) - 1024) * hx2i + 1024 * xq.2.im * hv2i
  have hdi : ((dip : Nat) : ℝ) - ((dim : Nat) : ℝ) = 1024 ^ 2 * (dot xq u₀).im := by
    simp only [dip, dim, dot, add_im, mul_im, conj_re, conj_im]; push_cast
    linear_combination
      ((v1r : ℝ) - 1024) * hx1i + 1024 * xq.1.im * hv1r
      - ((v1i : ℝ) - 1024) * hx1r - 1024 * xq.1.re * hv1i
      + ((v2r : ℝ) - 1024) * hx2i + 1024 * xq.2.im * hv2r
      - ((v2i : ℝ) - 1024) * hx2r - 1024 * xq.2.re * hv2i
  push_cast; simp only [dr, di, absDiff_cast, ← pow_two, sq_abs, hdr, hdi, normSq_apply]; ring

theorem checkBlochClusterNat_sound {m : Mat} {u₀ xq : Vec} {K : ℝ}
    {x1r x1i x2r x2i xnorm10 thr10 v1r v1i v2r v2i a10 b10 : Nat}
    (hu_pos : 0 < Boundary.sq u₀) (hu_le : Boundary.sq u₀ ≤ 1)
    (hx1r : (x1r : ℝ) - 32768 = 1024 * xq.1.re) (hx1i : (x1i : ℝ) - 32768 = 1024 * xq.1.im)
    (hx2r : (x2r : ℝ) - 32768 = 1024 * xq.2.re) (hx2i : (x2i : ℝ) - 32768 = 1024 * xq.2.im)
    (hv1r : (v1r : ℝ) - 1024 = 1024 * u₀.1.re) (hv1i : (v1i : ℝ) - 1024 = 1024 * u₀.1.im)
    (hv2r : (v2r : ℝ) - 1024 = 1024 * u₀.2.re) (hv2i : (v2i : ℝ) - 1024 = 1024 * u₀.2.im)
    (hxn : 1024 * size xq ≤ (xnorm10 : ℝ))
    (hthr : 1024 * K ≤ (thr10 : ℝ))
    (ha : (a10 : ℝ) ≤ 1024 * size (Boundary.act m (perp u₀)))
    (hb : 1024 * size (Boundary.act m u₀) ≤ (b10 : ℝ))
    (hok : checkBlochClusterNat x1r x1i x2r x2i xnorm10 thr10 v1r v1i v2r v2i a10 b10 = true) :
    K < size (Boundary.act m xq) := by
  unfold checkBlochClusterNat at hok
  dsimp only at hok
  split at hok
  · exact absurd hok Bool.false_ne_true
  · set wrp := x1r * v2r + x2i * v1i + 32768 * (v2i + v1r) + 1024 * (x1i + x2r)
    set wrm := x1i * v2i + x2r * v1r + 32768 * (v2r + v1i) + 1024 * (x1r + x2i)
    set wr := absDiff wrp wrm
    set wip := x1r * v2i + x1i * v2r + 32768 * (v1i + v1r) + 1024 * (x2r + x2i)
    set wim := x2r * v1i + x2i * v1r + 32768 * (v2i + v2r) + 1024 * (x1r + x1i)
    set wi := absDiff wip wim
    set aw2 := (a10 * a10) * (wr * wr + wi * wi)
    set t6 := thr10 * 1048576
    set t6sq := t6 * t6
    have hwr : ((wrp : Nat) : ℝ) - ((wrm : Nat) : ℝ) = 1024 ^ 2 * (wedge xq u₀).re := by
      simp only [wrp, wrm, wedge, sub_re, mul_re]; push_cast
      linear_combination
        ((v2r : ℝ) - 1024) * hx1r + 1024 * xq.1.re * hv2r
        - ((v2i : ℝ) - 1024) * hx1i - 1024 * xq.1.im * hv2i
        - ((v1r : ℝ) - 1024) * hx2r - 1024 * xq.2.re * hv1r
        + ((v1i : ℝ) - 1024) * hx2i + 1024 * xq.2.im * hv1i
    have hwi : ((wip : Nat) : ℝ) - ((wim : Nat) : ℝ) = 1024 ^ 2 * (wedge xq u₀).im := by
      simp only [wip, wim, wedge, sub_im, mul_im]; push_cast
      linear_combination
        ((v2i : ℝ) - 1024) * hx1r + 1024 * xq.1.re * hv2i
        + ((v2r : ℝ) - 1024) * hx1i + 1024 * xq.1.im * hv2r
        - ((v1i : ℝ) - 1024) * hx2r - 1024 * xq.2.re * hv1i
        - ((v1r : ℝ) - 1024) * hx2i - 1024 * xq.2.im * hv1r
    have hw2_eq : ((wr * wr + wi * wi : Nat) : ℝ) = 1024 ^ 4 * normSq (wedge xq u₀) := by
      push_cast; simp only [wr, wi, absDiff_cast, ← pow_two, sq_abs, hwr, hwi, normSq_apply]; ring
    have haw2_le : (aw2 : ℝ) ≤ 1024 ^ 6 * (size (Boundary.act m (perp u₀)) * ‖wedge xq u₀‖) ^ 2 := by
      have ha2 : (a10 : ℝ) ^ 2 ≤ 1024 ^ 2 * size (Boundary.act m (perp u₀)) ^ 2 := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg a10) ha 2; linarith
      have : (aw2 : ℝ) = (a10 : ℝ) ^ 2 * (1024 ^ 4 * normSq (wedge xq u₀)) := by
        simp only [aw2, Nat.cast_mul, hw2_eq]; ring
      rw [this, mul_pow, Complex.sq_norm]
      have := mul_le_mul_of_nonneg_right ha2
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1024 ^ 4) (normSq_nonneg (wedge xq u₀)))
      linarith
    split at hok
    · exact absurd hok Bool.false_ne_true
    · split at hok
      · rename_i hfast
        by_cases hpos : 0 ≤ K + size (Boundary.act m u₀) * size xq
        · have hlt : ((thr10 * 1024 + b10 * xnorm10) * (thr10 * 1024 + b10 * xnorm10) * 1048576 : Nat) < aw2 :=
            Nat.blt_eq.mp hfast
          have h1 : 1024 ^ 3 * (K + size (Boundary.act m u₀) * size xq) ≤
              ((thr10 : ℝ) * 1024 + (b10 : ℝ) * xnorm10) * 1024 := by
            have hbx : 1024 ^ 2 * (size (Boundary.act m u₀) * size xq) ≤ (b10 : ℝ) * xnorm10 := by
              have := mul_le_mul hb hxn (mul_nonneg (by norm_num) (spos xq)) (Nat.cast_nonneg b10)
              linarith
            linarith
          have h2 : (((thr10 : ℝ) * 1024 + (b10 : ℝ) * xnorm10) * 1024) ^ 2 < (aw2 : ℝ) := by
            have hr : (((thr10 * 1024 + b10 * xnorm10) * (thr10 * 1024 + b10 * xnorm10) * 1048576 : Nat) : ℝ) < (aw2 : ℝ) := by
              exact_mod_cast hlt
            push_cast at hr; linarith
          have hp := pow_le_pow_left₀ (by positivity) h1 2
          have hsq_lt : (K + size (Boundary.act m u₀) * size xq) ^ 2 <
              (size (Boundary.act m (perp u₀)) * ‖wedge xq u₀‖) ^ 2 := by
            have : (1024 ^ 3 * (K + size (Boundary.act m u₀) * size xq)) ^ 2 <
                1024 ^ 6 * (size (Boundary.act m (perp u₀)) * ‖wedge xq u₀‖) ^ 2 := by linarith
            rw [mul_pow] at this
            have hc : (0 : ℝ) < (1024 ^ 3) ^ 2 := by norm_num
            have h6 : (1024 ^ 3 : ℝ) ^ 2 = 1024 ^ 6 := by norm_num
            rw [h6] at this
            nlinarith
          have hlin : K + size (Boundary.act m u₀) * size xq <
              size (Boundary.act m (perp u₀)) * ‖wedge xq u₀‖ := by
            by_contra! hle
            have := pow_le_pow_left₀ (mul_nonneg (spos _) (norm_nonneg _)) hle 2
            linarith
          linarith [bloch_norm_fast_lb_le_one m u₀ xq hu_pos hu_le]
        · have hlt0 : K < 0 := by nlinarith [spos (Boundary.act m u₀), spos xq]
          linarith [spos (Boundary.act m xq), hlt0]
      · set drp := x1r * v1r + x1i * v1i + x2r * v2r + x2i * v2i + 134217728
        set drm := 32768 * (v1r + v1i + v2r + v2i) + 1024 * (x1r + x1i + x2r + x2i)
        set dr := absDiff drp drm
        set dip := x1i * v1r + x2i * v2r + 32768 * (v1i + v2i) + 1024 * (x1r + x2r)
        set dim := x1r * v1i + x2r * v2i + 32768 * (v1r + v2r) + 1024 * (x1i + x2i)
        set di := absDiff dip dim
        set b2d2 := (b10 * b10) * (dr * dr + di * di)
        set tb := t6sq + b2d2
        have hd2_eq : ((dr * dr + di * di : Nat) : ℝ) = 1024 ^ 4 * normSq (dot xq u₀) :=
          bloch_nat_dot_sq hx1r hx1i hx2r hx2i hv1r hv1i hv2r hv2i
        have hb2d2_ge : 1024 ^ 6 * (size (Boundary.act m u₀) * ‖dot xq u₀‖) ^ 2 ≤ (b2d2 : ℝ) := by
          have hb2 : 1024 ^ 2 * size (Boundary.act m u₀) ^ 2 ≤ (b10 : ℝ) ^ 2 := by
            have := pow_le_pow_left₀ (mul_nonneg (by norm_num) (spos _)) hb 2; linarith
          have : (b2d2 : ℝ) = (b10 : ℝ) ^ 2 * (1024 ^ 4 * normSq (dot xq u₀)) := by
            simp only [b2d2, Nat.cast_mul, hd2_eq]; ring
          rw [this, mul_pow, Complex.sq_norm]
          have := mul_le_mul_of_nonneg_right hb2
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1024 ^ 4) (normSq_nonneg (dot xq u₀)))
          linarith
        split at hok
        · exact absurd hok Bool.false_ne_true
        · rename_i hnotle
          have hgt1 : tb < aw2 := Nat.lt_of_not_le (fun h => hnotle (Nat.ble_eq.mpr h))
          have hgt2 : 4 * t6sq * b2d2 < (aw2 - tb) * (aw2 - tb) := Nat.blt_eq.mp hok
          have hTB : (t6 : ℝ) + Real.sqrt (b2d2 : ℝ) < Real.sqrt (aw2 : ℝ) :=
            bloch_nat_sqrt_ineq hgt1 hgt2
          have hA_le : Real.sqrt (aw2 : ℝ) ≤ 1024 ^ 3 * (size (Boundary.act m (perp u₀)) * ‖wedge xq u₀‖) := by
            rw [← Real.sqrt_sq (show 0 ≤ 1024 ^ 3 * (size (Boundary.act m (perp u₀)) * ‖wedge xq u₀‖) by
              exact mul_nonneg (by norm_num) (mul_nonneg (spos _) (norm_nonneg _)))]
            apply Real.sqrt_le_sqrt
            rw [mul_pow]
            have h6 : (1024 ^ 3 : ℝ) ^ 2 = 1024 ^ 6 := by norm_num
            rw [h6]; exact haw2_le
          have hB_ge : 1024 ^ 3 * (size (Boundary.act m u₀) * ‖dot xq u₀‖) ≤ Real.sqrt (b2d2 : ℝ) := by
            rw [← Real.sqrt_sq (show 0 ≤ 1024 ^ 3 * (size (Boundary.act m u₀) * ‖dot xq u₀‖) by
              exact mul_nonneg (by norm_num) (mul_nonneg (spos _) (norm_nonneg _)))]
            apply Real.sqrt_le_sqrt
            rw [mul_pow]
            have h6 : (1024 ^ 3 : ℝ) ^ 2 = 1024 ^ 6 := by norm_num
            rw [h6]; exact hb2d2_ge
          have hT_ge : 1024 ^ 3 * K ≤ (t6 : ℝ) := by
            simp only [t6, Nat.cast_mul]; push_cast; linarith only [hthr]
          have hlin : K + size (Boundary.act m u₀) * ‖dot xq u₀‖ <
              size (Boundary.act m (perp u₀)) * ‖wedge xq u₀‖ := by
            linarith only [hTB, hA_le, hB_ge, hT_ge]
          linarith only [hlin, bloch_norm_lb_le_one m u₀ xq hu_pos hu_le]

theorem checkLeafNormNat_sound {mq : Mat} {xq : Vec} {K : ℝ}
    {m0 m1 m2 m3 m4 m5 m6 m7 x1r x1i x2r x2i thr10 : Nat} {row1First : Bool}
    (hm0 : (m0 : ℝ) - 32768 = 1024 * mq.a.re) (hm1 : (m1 : ℝ) - 32768 = 1024 * mq.a.im)
    (hm2 : (m2 : ℝ) - 32768 = 1024 * mq.b.re) (hm3 : (m3 : ℝ) - 32768 = 1024 * mq.b.im)
    (hm4 : (m4 : ℝ) - 32768 = 1024 * mq.c.re) (hm5 : (m5 : ℝ) - 32768 = 1024 * mq.c.im)
    (hm6 : (m6 : ℝ) - 32768 = 1024 * mq.d.re) (hm7 : (m7 : ℝ) - 32768 = 1024 * mq.d.im)
    (hx1r : (x1r : ℝ) - 32768 = 1024 * xq.1.re) (hx1i : (x1i : ℝ) - 32768 = 1024 * xq.1.im)
    (hx2r : (x2r : ℝ) - 32768 = 1024 * xq.2.re) (hx2i : (x2i : ℝ) - 32768 = 1024 * xq.2.im)
    (hthr : 1024 * K ≤ (thr10 : ℝ))
    (hok : checkLeafNormNat m0 m1 m2 m3 m4 m5 m6 m7 row1First x1r x1i x2r x2i thr10 = true) :
    K < size (Boundary.act mq xq) := by
  unfold checkLeafNormNat at hok
  dsimp only at hok
  set sx := x1r + x1i + x2r + x2i
  set sxr := x1r + x2r
  set sxi := x1i + x2i
  set r1p := m0 * x1r + m2 * x2r + 32768 * (m1 + m3 + sxi)
  set r1m := m1 * x1i + m3 * x2i + 32768 * (m0 + m2 + sxr)
  set i1p := m0 * x1i + m1 * x1r + m2 * x2i + m3 * x2r + 4294967296
  set i1m := 32768 * (m0 + m1 + m2 + m3 + sx)
  set r2p := m4 * x1r + m6 * x2r + 32768 * (m5 + m7 + sxi)
  set r2m := m5 * x1i + m7 * x2i + 32768 * (m4 + m6 + sxr)
  set i2p := m4 * x1i + m5 * x1r + m6 * x2i + m7 * x2r + 4294967296
  set i2m := 32768 * (m4 + m5 + m6 + m7 + sx)
  have hr1 : ((r1p : Nat) : ℝ) - ((r1m : Nat) : ℝ) = 1024 ^ 2 * (Boundary.act mq xq).1.re := by
    simp only [r1p, r1m, sxr, sxi, Boundary.act, add_re, mul_re]; push_cast
    linear_combination
      ((x1r : ℝ) - 32768) * hm0 + 1024 * mq.a.re * hx1r
      - ((x1i : ℝ) - 32768) * hm1 - 1024 * mq.a.im * hx1i
      + ((x2r : ℝ) - 32768) * hm2 + 1024 * mq.b.re * hx2r
      - ((x2i : ℝ) - 32768) * hm3 - 1024 * mq.b.im * hx2i
  have hi1 : ((i1p : Nat) : ℝ) - ((i1m : Nat) : ℝ) = 1024 ^ 2 * (Boundary.act mq xq).1.im := by
    simp only [i1p, i1m, sx, Boundary.act, add_im, mul_im]; push_cast
    linear_combination
      ((x1i : ℝ) - 32768) * hm0 + 1024 * mq.a.re * hx1i
      + ((x1r : ℝ) - 32768) * hm1 + 1024 * mq.a.im * hx1r
      + ((x2i : ℝ) - 32768) * hm2 + 1024 * mq.b.re * hx2i
      + ((x2r : ℝ) - 32768) * hm3 + 1024 * mq.b.im * hx2r
  have hr2 : ((r2p : Nat) : ℝ) - ((r2m : Nat) : ℝ) = 1024 ^ 2 * (Boundary.act mq xq).2.re := by
    simp only [r2p, r2m, sxr, sxi, Boundary.act, add_re, mul_re]; push_cast
    linear_combination
      ((x1r : ℝ) - 32768) * hm4 + 1024 * mq.c.re * hx1r
      - ((x1i : ℝ) - 32768) * hm5 - 1024 * mq.c.im * hx1i
      + ((x2r : ℝ) - 32768) * hm6 + 1024 * mq.d.re * hx2r
      - ((x2i : ℝ) - 32768) * hm7 - 1024 * mq.d.im * hx2i
  have hi2 : ((i2p : Nat) : ℝ) - ((i2m : Nat) : ℝ) = 1024 ^ 2 * (Boundary.act mq xq).2.im := by
    simp only [i2p, i2m, sx, Boundary.act, add_im, mul_im]; push_cast
    linear_combination
      ((x1i : ℝ) - 32768) * hm4 + 1024 * mq.c.re * hx1i
      + ((x1r : ℝ) - 32768) * hm5 + 1024 * mq.c.im * hx1r
      + ((x2i : ℝ) - 32768) * hm6 + 1024 * mq.d.re * hx2i
      + ((x2r : ℝ) - 32768) * hm7 + 1024 * mq.d.im * hx2r
  set s1 := absDiff r1p r1m * absDiff r1p r1m + absDiff i1p i1m * absDiff i1p i1m
  set s2 := absDiff r2p r2m * absDiff r2p r2m + absDiff i2p i2m * absDiff i2p i2m
  have hs1 : (s1 : ℝ) = 1024 ^ 4 * normSq (Boundary.act mq xq).1 := by
    simp only [s1]; push_cast; simp only [absDiff_cast, ← pow_two, sq_abs, hr1, hi1, normSq_apply]; ring
  have hs2 : (s2 : ℝ) = 1024 ^ 4 * normSq (Boundary.act mq xq).2 := by
    simp only [s2]; push_cast; simp only [absDiff_cast, ← pow_two, sq_abs, hr2, hi2, normSq_apply]; ring
  have hlt : (thr10 * 1024) * (thr10 * 1024) < s1 + s2 := by
    cases row1First <;> simp only [↓reduceIte, Bool.false_eq_true] at hok
    · split at hok
      · rename_i h; have := Nat.blt_eq.mp h; omega
      · have := Nat.blt_eq.mp hok; omega
    · split at hok
      · rename_i h; have := Nat.blt_eq.mp h; omega
      · have := Nat.blt_eq.mp hok; omega
  have hlt_r : ((thr10 : ℝ) * 1024) ^ 2 < 1024 ^ 4 * Boundary.sq (Boundary.act mq xq) := by
    have : (((thr10 * 1024) * (thr10 * 1024) : Nat) : ℝ) < ((s1 + s2 : Nat) : ℝ) := by exact_mod_cast hlt
    push_cast at this
    rw [hs1, hs2] at this
    simp only [Boundary.sq]; linarith
  by_cases hK : 0 ≤ K
  · have hKsq : (1024 ^ 2 * K) ^ 2 < (1024 ^ 2 * size (Boundary.act mq xq)) ^ 2 := by
      have hp := pow_le_pow_left₀ (by positivity) (show 1024 ^ 2 * K ≤ (thr10 : ℝ) * 1024 by linarith) 2
      rw [mul_pow, mul_pow, size_sq]
      have h4 : (1024 ^ 2 : ℝ) ^ 2 = 1024 ^ 4 := by norm_num
      rw [h4]; linarith
    nlinarith [spos (Boundary.act mq xq)]
  · linarith [spos (Boundary.act mq xq)]

theorem checkWedge10Nat_sound {xq yq : Vec} {D : ℝ}
    {x1r x1i x2r x2i y1r y1i y2r y2i thr10 : Nat}
    (hx1r : (x1r : ℝ) - 32768 = 1024 * xq.1.re) (hx1i : (x1i : ℝ) - 32768 = 1024 * xq.1.im)
    (hx2r : (x2r : ℝ) - 32768 = 1024 * xq.2.re) (hx2i : (x2i : ℝ) - 32768 = 1024 * xq.2.im)
    (hy1r : (y1r : ℝ) - 32768 = 1024 * yq.1.re) (hy1i : (y1i : ℝ) - 32768 = 1024 * yq.1.im)
    (hy2r : (y2r : ℝ) - 32768 = 1024 * yq.2.re) (hy2i : (y2i : ℝ) - 32768 = 1024 * yq.2.im)
    (hthr : 1024 * D ≤ (thr10 : ℝ))
    (hok : checkWedge10Nat x1r x1i x2r x2i y1r y1i y2r y2i thr10 = true) :
    D < ‖wedge xq yq‖ := by
  unfold checkWedge10Nat at hok
  dsimp only at hok
  set wrp := x1r * y2r + x2i * y1i + 32768 * (y2i + y1r + x1i + x2r)
  set wrm := x1i * y2i + x2r * y1r + 32768 * (y2r + y1i + x1r + x2i)
  set wip := x1r * y2i + x1i * y2r + 32768 * (y1i + y1r + x2r + x2i)
  set wim := x2r * y1i + x2i * y1r + 32768 * (y2i + y2r + x1r + x1i)
  have hwr : ((wrp : Nat) : ℝ) - ((wrm : Nat) : ℝ) = 1024 ^ 2 * (wedge xq yq).re := by
    simp only [wrp, wrm, wedge, sub_re, mul_re]; push_cast
    linear_combination
      ((y2r : ℝ) - 32768) * hx1r + 1024 * xq.1.re * hy2r
      - ((y2i : ℝ) - 32768) * hx1i - 1024 * xq.1.im * hy2i
      - ((y1r : ℝ) - 32768) * hx2r - 1024 * xq.2.re * hy1r
      + ((y1i : ℝ) - 32768) * hx2i + 1024 * xq.2.im * hy1i
  have hwi : ((wip : Nat) : ℝ) - ((wim : Nat) : ℝ) = 1024 ^ 2 * (wedge xq yq).im := by
    simp only [wip, wim, wedge, sub_im, mul_im]; push_cast
    linear_combination
      ((y2i : ℝ) - 32768) * hx1r + 1024 * xq.1.re * hy2i
      + ((y2r : ℝ) - 32768) * hx1i + 1024 * xq.1.im * hy2r
      - ((y1i : ℝ) - 32768) * hx2r - 1024 * xq.2.re * hy1i
      - ((y1r : ℝ) - 32768) * hx2i - 1024 * xq.2.im * hy1r
  have hlt := Nat.blt_eq.mp hok
  have hlt_r : ((thr10 : ℝ) * 1024) ^ 2 < 1024 ^ 4 * normSq (wedge xq yq) := by
    have : (((thr10 * 1024) * (thr10 * 1024) : Nat) : ℝ) <
      ((absDiff wrp wrm * absDiff wrp wrm + absDiff wip wim * absDiff wip wim : Nat) : ℝ) := by
      exact_mod_cast hlt
    push_cast at this
    simp only [absDiff_cast, ← pow_two, sq_abs, hwr, hwi] at this
    rw [normSq_apply]; linarith
  by_cases hD : 0 ≤ D
  · have hp := pow_le_pow_left₀ (by positivity) (show 1024 ^ 2 * D ≤ (thr10 : ℝ) * 1024 by linarith) 2
    rw [← Complex.sq_norm] at hlt_r
    nlinarith [norm_nonneg (wedge xq yq)]
  · linarith [norm_nonneg (wedge xq yq)]

end NatPruneSound

end M036.MovePoolBase
end