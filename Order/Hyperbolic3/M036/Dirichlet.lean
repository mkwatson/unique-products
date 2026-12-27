module
public import Order.Hyperbolic3.M036.DirichletData

/-!
# Dirichlet domain radius, descent, certified small balls, `NoThird`, and short-conjugacy list

Proves on standard axioms only:
1. Minkowski/Hermitian coordinates `Φ : Mat → HVec` with `lorentz (Φ m) (Φ n) = F (adj n * m) / 2`.
2. Klein radius `< 81/100` for the 22-face Dirichlet polyhedron via `V₄` symmetry and the
   654-leaf exact integer KD-tree (`decide +kernel`).
3. Dirichlet descent (`7/2 < F(ρSym g) → ∃ w ∈ W, F(ρSym (g * val w)) < F(ρSym g)`).
4. Completeness of the 67-element ball `B₁₀` (`F_sym ≤ 10`) and 103-element ball `B₁₂` (`F_sym ≤ 12`).
5. Item 5 (`noThird : Nine.NoThird`) unconditionally via the 3-term orbit average.
6. Item 7 (`short_conj_sym`) via the algebraic loxodromic axis identity `F(Q diag Q⁻¹)`.
-/

@[expose] public section
noncomputable section
namespace M036.Dirichlet

open Complex Proof Proof.L Witness.M44 Boundary Character M036.Rep M036.Sym M036.DirichletData

/-! ## Minkowski coordinates `HVec` and `SL₂(ℂ)` action -/

abbrev HVec := ℝ × ℝ × ℝ × ℝ

def lorentz (x y : HVec) : ℝ :=
  x.1 * y.1 - x.2.1 * y.2.1 - x.2.2.1 * y.2.2.1 - x.2.2.2 * y.2.2.2

def Φ (m : Mat) : HVec :=
  (F m / 2,
   (m.a * starRingEnd ℂ m.c + m.b * starRingEnd ℂ m.d).re,
   -(m.a * starRingEnd ℂ m.c + m.b * starRingEnd ℂ m.d).im,
   (Boundary.sq (m.a, m.b) - Boundary.sq (m.c, m.d)) / 2)

def starMat (m : Mat) : Mat :=
  ⟨starRingEnd ℂ m.a, starRingEnd ℂ m.c, starRingEnd ℂ m.b, starRingEnd ℂ m.d⟩

def hMat (X : HVec) : Mat :=
  ⟨(X.1 + X.2.2.2 : ℝ), ⟨X.2.1, -X.2.2.1⟩, ⟨X.2.1, X.2.2.1⟩, (X.1 - X.2.2.2 : ℝ)⟩

def actH (g : Mat) (X : HVec) : HVec :=
  let M := Character.mul g (Character.mul (hMat X) (starMat g))
  ((M.a.re + M.d.re) / 2, M.b.re, -M.b.im, (M.a.re - M.d.re) / 2)

lemma F_adj (m : Mat) : F (adj m) = F m := by
  simp only [F, Boundary.sq, adj, normSq_neg]; ring

lemma Φ_idM : Φ idM = (1, 0, 0, 0) := by
  simp only [Φ, F, Boundary.sq, idM, diag]
  norm_num

lemma lorentz_Φ_idM (X : HVec) : lorentz X (Φ idM) = X.1 := by
  rw [Φ_idM]; simp [lorentz]

lemma lorentz_comm (X Y : HVec) : lorentz X Y = lorentz Y X := by
  simp only [lorentz]; ring

lemma lorentz_add_left (X Y Z : HVec) :
    lorentz (X.1 + Y.1, X.2.1 + Y.2.1, X.2.2.1 + Y.2.2.1, X.2.2.2 + Y.2.2.2) Z =
      lorentz X Z + lorentz Y Z := by
  simp only [lorentz]; ring

lemma lorentz_smul_left (c : ℝ) (X Y : HVec) :
    lorentz (c * X.1, c * X.2.1, c * X.2.2.1, c * X.2.2.2) Y = c * lorentz X Y := by
  simp only [lorentz]; ring

lemma lorentz_self_Φ (m : Mat) (hd : Character.det m = 1) :
    lorentz (Φ m) (Φ m) = 1 := by
  have hg := Boundary.gram (m.a, m.b) (m.c, m.d)
  have hd' : normSq (wedge (m.a, m.b) (m.c, m.d)) = 1 := by
    change normSq (Character.det m) = 1
    rw [hd, map_one]
  rw [hd'] at hg
  simp only [lorentz, Φ, F, dot, normSq_apply] at hg ⊢
  nlinarith

lemma lorentz_Φ (m n : Mat) :
    lorentz (Φ m) (Φ n) = F (Character.mul (adj n) m) / 2 := by
  rcases m with ⟨ma, mb, mc, md⟩
  rcases n with ⟨na, nb, nc, nd⟩
  simp only [lorentz, Φ, F, Boundary.sq, adj, Character.mul, normSq_apply,
    add_re, add_im, sub_re, sub_im, mul_re, mul_im, neg_re, neg_im,
    conj_re, conj_im]
  ring

lemma hMat_Φ (m : Mat) : hMat (Φ m) = Character.mul m (starMat m) := by
  rcases m with ⟨ma, mb, mc, md⟩
  apply same <;> apply Complex.ext <;>
    simp [hMat, Φ, F, Boundary.sq, starMat, Character.mul, normSq_apply] <;> ring

lemma actH_Φ (g m : Mat) : actH g (Φ m) = Φ (Character.mul g m) := by
  have h1 : Character.mul g (Character.mul (hMat (Φ m)) (starMat g)) =
      Character.mul (Character.mul g m) (starMat (Character.mul g m)) := by
    rw [hMat_Φ]
    have hs : starMat (Character.mul g m) = Character.mul (starMat m) (starMat g) := by
      apply same <;> simp [starMat, Character.mul] <;> ring
    rw [hs, Character.assoc, Character.assoc]
  unfold actH
  rw [h1, ← hMat_Φ]
  simp only [hMat, ofReal_re, add_re, sub_re]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> ring

lemma actH_idM (X : HVec) : actH idM X = X := by
  rcases X with ⟨x0, x1, x2, x3⟩
  simp only [actH, idM, diag, hMat, starMat, Character.mul, map_one, map_zero,
    one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add, ofReal_re]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> ring

lemma actH_mul (g h : Mat) (X : HVec) :
    actH (Character.mul g h) X = actH g (actH h X) := by
  have hhm (M : Mat) (hM : M.a.im = 0 ∧ M.d.im = 0 ∧ M.c = starRingEnd ℂ M.b) :
      hMat ((M.a.re + M.d.re) / 2, M.b.re, -M.b.im, (M.a.re - M.d.re) / 2) = M := by
    apply same
    · apply Complex.ext <;> simp [hMat, hM.1]; ring
    · apply Complex.ext <;> simp [hMat]
    · rw [hM.2.2]; apply Complex.ext <;> simp [hMat]
    · apply Complex.ext <;> simp [hMat, hM.2.1]; ring
  have hsym : let M := Character.mul h (Character.mul (hMat X) (starMat h))
      M.a.im = 0 ∧ M.d.im = 0 ∧ M.c = starRingEnd ℂ M.b := by
    rcases h with ⟨ha, hb, hc, hd⟩
    rcases X with ⟨x0, x1, x2, x3⟩
    refine ⟨?_, ?_, ?_⟩
    · simp [hMat, starMat, Character.mul]; ring
    · simp [hMat, starMat, Character.mul]; ring
    · apply Complex.ext <;> simp [hMat, starMat, Character.mul] <;> ring
  have hstar : starMat (Character.mul g h) = Character.mul (starMat h) (starMat g) := by
    apply same <;> simp [starMat, Character.mul] <;> ring
  unfold actH
  rw [hhm _ hsym, hstar, Character.assoc, Character.assoc, Character.assoc]

lemma actH_add (g : Mat) (X Y : HVec) :
    actH g (X.1 + Y.1, X.2.1 + Y.2.1, X.2.2.1 + Y.2.2.1, X.2.2.2 + Y.2.2.2) =
      ((actH g X).1 + (actH g Y).1, (actH g X).2.1 + (actH g Y).2.1,
       (actH g X).2.2.1 + (actH g Y).2.2.1, (actH g X).2.2.2 + (actH g Y).2.2.2) := by
  rcases g with ⟨ga, gb, gc, gd⟩
  rcases X with ⟨x0, x1, x2, x3⟩
  rcases Y with ⟨y0, y1, y2, y3⟩
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    simp [actH, hMat, starMat, Character.mul] <;> ring

lemma actH_smul (g : Mat) (c : ℝ) (X : HVec) :
    actH g (c * X.1, c * X.2.1, c * X.2.2.1, c * X.2.2.2) =
      (c * (actH g X).1, c * (actH g X).2.1, c * (actH g X).2.2.1, c * (actH g X).2.2.2) := by
  rcases g with ⟨ga, gb, gc, gd⟩
  rcases X with ⟨x0, x1, x2, x3⟩
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    simp [actH, hMat, starMat, Character.mul] <;> ring

private lemma det_hMat (X : HVec) : Character.det (hMat X) = ((lorentz X X : ℝ) : ℂ) := by
  rcases X with ⟨x0, x1, x2, x3⟩
  apply Complex.ext <;> simp [Character.det, hMat, lorentz] <;> ring

private lemma det_starMat (g : Mat) : Character.det (starMat g) = starRingEnd ℂ (Character.det g) := by
  rcases g with ⟨ga, gb, gc, gd⟩
  simp [Character.det, starMat]; ring

private lemma hMat_actH (g : Mat) (X : HVec) :
    hMat (actH g X) = Character.mul g (Character.mul (hMat X) (starMat g)) := by
  have hhm (M : Mat) (hM : M.a.im = 0 ∧ M.d.im = 0 ∧ M.c = starRingEnd ℂ M.b) :
      hMat ((M.a.re + M.d.re) / 2, M.b.re, -M.b.im, (M.a.re - M.d.re) / 2) = M := by
    apply same
    · apply Complex.ext <;> simp [hMat, hM.1]; ring
    · apply Complex.ext <;> simp [hMat]
    · rw [hM.2.2]; apply Complex.ext <;> simp [hMat]
    · apply Complex.ext <;> simp [hMat, hM.2.1]; ring
  have hsym : let M := Character.mul g (Character.mul (hMat X) (starMat g))
      M.a.im = 0 ∧ M.d.im = 0 ∧ M.c = starRingEnd ℂ M.b := by
    rcases g with ⟨ga, gb, gc, gd⟩
    rcases X with ⟨x0, x1, x2, x3⟩
    refine ⟨?_, ?_, ?_⟩
    · simp [hMat, starMat, Character.mul]; ring
    · simp [hMat, starMat, Character.mul]; ring
    · apply Complex.ext <;> simp [hMat, starMat, Character.mul] <;> ring
  exact hhm _ hsym

private lemma lorentz_actH_self (g : Mat) (hg : Character.det g = 1) (X : HVec) :
    lorentz (actH g X) (actH g X) = lorentz X X := by
  have h : ((lorentz (actH g X) (actH g X) : ℝ) : ℂ) = ((lorentz X X : ℝ) : ℂ) := by
    rw [← det_hMat, hMat_actH, Character.det_mul, Character.det_mul, det_starMat, hg,
      map_one, one_mul, mul_one, det_hMat]
  exact_mod_cast h

lemma lorentz_actH (g : Mat) (hg : Character.det g = 1) (X Y : HVec) :
    lorentz (actH g X) (actH g Y) = lorentz X Y := by
  have hXY := lorentz_actH_self g hg (X.1 + Y.1, X.2.1 + Y.2.1, X.2.2.1 + Y.2.2.1, X.2.2.2 + Y.2.2.2)
  have hX := lorentz_actH_self g hg X
  have hY := lorentz_actH_self g hg Y
  rw [actH_add] at hXY
  have pol (A B : HVec) :
      lorentz (A.1 + B.1, A.2.1 + B.2.1, A.2.2.1 + B.2.2.1, A.2.2.2 + B.2.2.2)
              (A.1 + B.1, A.2.1 + B.2.1, A.2.2.1 + B.2.2.1, A.2.2.2 + B.2.2.2) =
        lorentz A A + 2 * lorentz A B + lorentz B B := by
    simp only [lorentz]; ring
  rw [pol, pol] at hXY
  linarith

lemma lorentz_actH_adj (g : Mat) (hg : Character.det g = 1) (X : HVec) (m : Mat) :
    lorentz (actH (adj g) X) (Φ m) = lorentz X (Φ (Character.mul g m)) := by
  have hadj : Character.det (adj g) = 1 := by
    simp only [adj, Character.det] at hg ⊢; linear_combination hg
  have hmul : Character.mul (adj g) g = idM := by
    simp only [Character.det] at hg
    apply same <;> simp only [adj, Character.mul, idM, diag]
    · linear_combination hg
    · ring
    · ring
    · linear_combination hg
  calc lorentz (actH (adj g) X) (Φ m)
      = lorentz (actH (adj g) X) (actH (adj g) (actH g (Φ m))) := by
          rw [← actH_mul, hmul, actH_idM]
    _ = lorentz X (actH g (Φ m)) := lorentz_actH (adj g) hadj X (actH g (Φ m))
    _ = lorentz X (Φ (Character.mul g m)) := by rw [actH_Φ]

/-! ## Elementary future-cone inequalities (zero hyperbolic trig!) -/

/-- Cauchy-Schwarz on the Minkowski future cone: `X.1 > 0, Y.1 > 0, q(X) ≥ a², q(Y) ≥ b² → lorentz X Y ≥ a b`. -/
lemma lorentz_ge_mul {X Y : HVec} {a b : ℝ}
    (hx0 : 0 ≤ X.1) (hy0 : 0 ≤ Y.1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : a ^ 2 ≤ lorentz X X) (hy : b ^ 2 ≤ lorentz Y Y) :
    a * b ≤ lorentz X Y := by
  rcases X with ⟨x0, x1, x2, x3⟩
  rcases Y with ⟨y0, y1, y2, y3⟩
  simp only [lorentz] at hx hy ⊢
  have hcs : (x1 * y1 + x2 * y2 + x3 * y3) ^ 2 ≤
      (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) := by
    nlinarith [sq_nonneg (x1 * y2 - x2 * y1), sq_nonneg (x1 * y3 - x3 * y1),
      sq_nonneg (x2 * y3 - x3 * y2)]
  have hrx : x1 ^ 2 + x2 ^ 2 + x3 ^ 2 ≤ x0 ^ 2 - a ^ 2 := by linarith
  have hry : y1 ^ 2 + y2 ^ 2 + y3 ^ 2 ≤ y0 ^ 2 - b ^ 2 := by linarith
  have hprod : (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) ≤
      (x0 ^ 2 - a ^ 2) * (y0 ^ 2 - b ^ 2) :=
    mul_le_mul hrx hry (by positivity) (by nlinarith)
  have hxy : x0 * y0 - a * b ≥ 0 := by
    have hx' : a ≤ x0 := by nlinarith
    have hy' : b ≤ y0 := by nlinarith
    nlinarith
  have hsq : (x1 * y1 + x2 * y2 + x3 * y3) ^ 2 ≤ (x0 * y0 - a * b) ^ 2 := by
    nlinarith [sq_nonneg (a * y0 - b * x0)]
  nlinarith

/-- Key 5-line bisector bound: if `X ∈ ℍ³` has `lorentz X (Φ m) ≤ X.1`, then `F m ≤ 4 X.1² - 2`. -/
lemma F_le_of_bisector {X : HVec} {m : Mat} (hx0 : 0 < X.1) (hx1 : lorentz X X = 1)
    (hm : Character.det m = 1) (hbis : lorentz X (Φ m) ≤ X.1) :
    F m ≤ 4 * X.1 ^ 2 - 2 := by
  have hy1 : lorentz (Φ m) (Φ m) = 1 := lorentz_self_Φ m hm
  have hy0 : 1 ≤ (Φ m).1 := by
    have hFm_nn : 0 ≤ (Φ m).1 := by
      dsimp [Φ, F, Boundary.sq]
      linarith [normSq_nonneg m.a, normSq_nonneg m.b, normSq_nonneg m.c, normSq_nonneg m.d]
    have hsq : 1 ≤ (Φ m).1 ^ 2 := by
      rcases hΦ : Φ m with ⟨y0, y1, y2, y3⟩
      rw [hΦ] at hy1; simp only [lorentz] at hy1; nlinarith
    nlinarith
  rcases X with ⟨x0, x1, x2, x3⟩
  rcases hΦ : Φ m with ⟨y0, y1, y2, y3⟩
  rw [hΦ] at hy1 hy0 hbis
  have hF : F m = 2 * y0 := by
    have := congrArg Prod.fst hΦ
    dsimp [Φ] at this; linarith
  simp only [lorentz] at hx1 hy1 hbis
  have hcs : (x1 * y1 + x2 * y2 + x3 * y3) ^ 2 ≤
      (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) := by
    nlinarith [sq_nonneg (x1 * y2 - x2 * y1), sq_nonneg (x1 * y3 - x3 * y1),
      sq_nonneg (x2 * y3 - x3 * y2)]
  have hsub : x0 * (y0 - 1) ≤ x1 * y1 + x2 * y2 + x3 * y3 := by linarith
  have hnn : 0 ≤ x0 * (y0 - 1) := mul_nonneg hx0.le (by linarith)
  have hsq : (x0 * (y0 - 1)) ^ 2 ≤ (x0 ^ 2 - 1) * (y0 ^ 2 - 1) := by
    nlinarith
  have hfact : (y0 - 1) * (y0 - (2 * x0 ^ 2 - 1)) ≤ 0 := by nlinarith
  by_cases heq : y0 = 1
  · rw [hF, heq]
    have hx_ge : 1 ≤ x0 ^ 2 := by nlinarith
    linarith
  · have hpos : 0 < y0 - 1 := lt_of_le_of_ne (by linarith) (Ne.symm (sub_ne_zero.mpr heq))
    have hy_le : y0 ≤ 2 * x0 ^ 2 - 1 := by nlinarith
    linarith

/-! ## Exact integer-coefficient formulas for `4 * (Φ (evalSym v)).2` -/

def rr (e1 e2 : Five.E ℤ) : ℤ :=
  (2 * e1.1 + e1.2) * (2 * e2.1 + e2.2) + 3 * e1.2 * e2.2

def ii (e1 e2 : Five.E ℤ) : ℤ :=
  e1.2 * (2 * e2.1 + e2.2) - (2 * e1.1 + e1.2) * e2.2

private lemma eval_mul_conj_re (e1 e2 : Five.E ℤ) :
    4 * (Five.eval t e1 * starRingEnd ℂ (Five.eval t e2)).re = (rr e1 e2 : ℝ) := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  simp only [Five.eval, rr, map_add, map_mul, Int.cast_add, Int.cast_mul,
    Int.cast_ofNat, mul_re, add_re, add_im, intCast_re, intCast_im, mul_im,
    conj_re, conj_im, Rep.t, neg_zero, zero_mul, add_zero, zero_add, sub_zero]
  linear_combination (e1.2 * e2.2 : ℝ) * h3

private lemma eval_mul_conj_im (e1 e2 : Five.E ℤ) :
    4 * (Five.eval t e1 * starRingEnd ℂ (Five.eval t e2)).im = (ii e1 e2 : ℝ) * Real.sqrt 3 := by
  simp only [Five.eval, ii, map_add, map_mul, conj_ofReal, Int.cast_sub, Int.cast_add,
    Int.cast_mul, Int.cast_ofNat, mul_im, add_re, add_im, intCast_re, intCast_im, mul_re,
    conj_re, conj_im, Rep.t, zero_mul, add_zero, zero_add, sub_zero]
  ring

lemma Φ_evalSym_x (v : Five.Four ℤ) :
    let (z, s, k, h) := coords v
    4 * (Φ (evalSym v)).2.1 =
      (rr z k : ℝ) * (Real.sqrt 2 * aRe) +
      (ii z k : ℝ) * (Real.sqrt 6 * aIm) +
      (rr s h : ℝ) * (Real.sqrt 6 * aRe) +
      (3 * ii s h : ℝ) * (Real.sqrt 2 * aIm) := by
  have heq := evalSym_eq_coords v
  dsimp only at heq
  rcases hcv : coords v with ⟨z, s, k, h⟩
  rw [hcv] at heq
  dsimp only at heq
  have hre_zk := eval_mul_conj_re z k
  have him_zk := eval_mul_conj_im z k
  have hre_sh := eval_mul_conj_re s h
  have him_sh := eval_mul_conj_im s h
  have h6 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h36 : Real.sqrt 6 * Real.sqrt 3 = 3 * Real.sqrt 2 := by
    rw [← Real.sqrt_mul (by norm_num), show (6 : ℝ) * 3 = 3 ^ 2 * 2 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  dsimp only
  rw [heq]
  have hid : 4 * (Φ ⟨Five.eval t z / 2 + α * Five.eval t s,
      β * Five.eval t k - (Real.sqrt 6 : ℂ) / 2 * Five.eval t h,
      β * Five.eval t k + (Real.sqrt 6 : ℂ) / 2 * Five.eval t h,
      Five.eval t z / 2 - α * Five.eval t s⟩).2.1 =
      (4 * (Five.eval t z * starRingEnd ℂ (Five.eval t k)).re) * (Real.sqrt 2 * aRe) +
      (4 * (Five.eval t z * starRingEnd ℂ (Five.eval t k)).im) * (Real.sqrt 2 * aIm) +
      (4 * (Five.eval t s * starRingEnd ℂ (Five.eval t h)).re) * (Real.sqrt 6 * aRe) +
      (4 * (Five.eval t s * starRingEnd ℂ (Five.eval t h)).im) * (Real.sqrt 6 * aIm) := by
    simp only [Φ, α, β, map_add, map_sub, map_mul, map_div₀, map_ofNat, conj_ofReal,
      add_re, sub_re, mul_re, div_ofNat_re, add_im, sub_im, mul_im, div_ofNat_im,
      conj_re, conj_im, ofReal_re, ofReal_im, neg_re, neg_im]
    ring
  rw [hid, hre_zk, him_zk, hre_sh, him_sh]
  have h1 : (ii z k : ℝ) * Real.sqrt 3 * (Real.sqrt 2 * aIm) =
      (ii z k : ℝ) * ((Real.sqrt 2 * Real.sqrt 3) * aIm) := by ring
  have h2 : (ii s h : ℝ) * Real.sqrt 3 * (Real.sqrt 6 * aIm) =
      (ii s h : ℝ) * ((Real.sqrt 6 * Real.sqrt 3) * aIm) := by ring
  rw [h1, h2, h6, h36]
  ring

lemma Φ_evalSym_y (v : Five.Four ℤ) :
    let (z, s, k, h) := coords v
    16 * (Φ (evalSym v)).2.2.1 =
      (-6 * ii z h : ℝ) * Real.sqrt 2 +
      ((rr s k + 3 * ii s k : ℤ) : ℝ) * Real.sqrt 6 := by
  have heq := evalSym_eq_coords v
  dsimp only at heq
  rcases hcv : coords v with ⟨z, s, k, h⟩
  rw [hcv] at heq
  dsimp only at heq
  have him_zh := eval_mul_conj_im z h
  have hre_sk := eval_mul_conj_re s k
  have him_sk := eval_mul_conj_im s k
  have h6 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h36 : Real.sqrt 6 * Real.sqrt 3 = 3 * Real.sqrt 2 := by
    rw [← Real.sqrt_mul (by norm_num), show (6 : ℝ) * 3 = 3 ^ 2 * 2 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have h_re_diff : aRe ^ 2 - aIm ^ 2 = -3 / 8 := by linarith [aRe_sq, aIm_sq]
  dsimp only
  rw [heq]
  have hid : 16 * (Φ ⟨Five.eval t z / 2 + α * Five.eval t s,
      β * Five.eval t k - (Real.sqrt 6 : ℂ) / 2 * Five.eval t h,
      β * Five.eval t k + (Real.sqrt 6 : ℂ) / 2 * Five.eval t h,
      Five.eval t z / 2 - α * Five.eval t s⟩).2.2.1 =
      -2 * Real.sqrt 6 * (4 * (Five.eval t z * starRingEnd ℂ (Five.eval t h)).im) +
      8 * Real.sqrt 2 * (2 * (aRe * aIm) * (4 * (Five.eval t s * starRingEnd ℂ (Five.eval t k)).re) -
        (aRe ^ 2 - aIm ^ 2) * (4 * (Five.eval t s * starRingEnd ℂ (Five.eval t k)).im)) := by
    simp only [Φ, α, β, map_add, map_sub, map_mul, map_div₀, map_ofNat, conj_ofReal,
      add_re, sub_re, mul_re, div_ofNat_re, add_im, sub_im, mul_im, div_ofNat_im,
      conj_re, conj_im, ofReal_re, ofReal_im, neg_re, neg_im]
    ring
  rw [hid, him_zh, hre_sk, him_sk, aRe_mul_aIm, h_re_diff]
  have h1 : -2 * Real.sqrt 6 * ((ii z h : ℝ) * Real.sqrt 3) =
      -2 * (ii z h : ℝ) * (Real.sqrt 6 * Real.sqrt 3) := by ring
  have h2 : 8 * Real.sqrt 2 * (2 * (Real.sqrt 3 / 16) * (rr s k : ℝ) -
      -3 / 8 * ((ii s k : ℝ) * Real.sqrt 3)) =
      ((rr s k : ℝ) + 3 * (ii s k : ℝ)) * (Real.sqrt 2 * Real.sqrt 3) := by ring
  rw [h1, h2, h36, h6]
  push_cast; ring

lemma Φ_evalSym_z (v : Five.Four ℤ) :
    let (z, s, k, h) := coords v
    4 * (Φ (evalSym v)).2.2.2 =
      (rr z s : ℝ) * aRe -
      (ii z s : ℝ) * (Real.sqrt 3 * aIm) -
      (2 * rr k h : ℝ) * (Real.sqrt 3 * aRe) +
      (6 * ii k h : ℝ) * aIm := by
  have heq := evalSym_eq_coords v
  dsimp only at heq
  rcases hcv : coords v with ⟨z, s, k, h⟩
  rw [hcv] at heq
  dsimp only at heq
  have hre_zs := eval_mul_conj_re z s
  have him_zs := eval_mul_conj_im z s
  have hre_kh := eval_mul_conj_re k h
  have him_kh := eval_mul_conj_im k h
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h26 : Real.sqrt 6 * Real.sqrt 2 = 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num), show (6 : ℝ) * 2 = 2 ^ 2 * 3 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  dsimp only
  rw [heq]
  have hid : 4 * (Φ ⟨Five.eval t z / 2 + α * Five.eval t s,
      β * Five.eval t k - (Real.sqrt 6 : ℂ) / 2 * Five.eval t h,
      β * Five.eval t k + (Real.sqrt 6 : ℂ) / 2 * Five.eval t h,
      Five.eval t z / 2 - α * Five.eval t s⟩).2.2.2 =
      (4 * (Five.eval t z * starRingEnd ℂ (Five.eval t s)).re) * aRe -
      (4 * (Five.eval t z * starRingEnd ℂ (Five.eval t s)).im) * aIm -
      (Real.sqrt 6 * Real.sqrt 2) * ((4 * (Five.eval t k * starRingEnd ℂ (Five.eval t h)).re) * aRe -
        (4 * (Five.eval t k * starRingEnd ℂ (Five.eval t h)).im) * aIm) := by
    simp only [Φ, Boundary.sq, α, β, normSq_apply, add_re, sub_re, mul_re, div_ofNat_re,
      add_im, sub_im, mul_im, div_ofNat_im, ofReal_re, ofReal_im, neg_re, neg_im, conj_re, conj_im]
    ring
  rw [hid, hre_zs, him_zs, hre_kh, him_kh, h26]
  have h1 : 2 * Real.sqrt 3 * ((ii k h : ℝ) * Real.sqrt 3 * aIm) =
      2 * (ii k h : ℝ) * (Real.sqrt 3 * Real.sqrt 3) * aIm := by ring
  linear_combination (2 * (ii k h : ℝ) * aIm) * h3

/-! ## Rigorous `10⁻⁶` rational intervals for the 11 algebraic constants and 22 faces -/

abbrev Iv := ℤ × ℤ
def Q : ℤ := 1000000

def inIv (x : ℝ) (iv : Iv) : Prop := (iv.1 : ℝ) / Q ≤ x ∧ x ≤ (iv.2 : ℝ) / Q

def ivLin (terms : List (ℤ × Iv)) : Iv :=
  terms.foldl (fun acc (c, iv) =>
    if 0 ≤ c then (acc.1 + c * iv.1, acc.2 + c * iv.2)
    else (acc.1 + c * iv.2, acc.2 + c * iv.1)) (0, 0)

private lemma sqrt_iv {n : ℝ} {lo hi : ℤ} (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    (h1 : ((lo : ℝ) / Q) ^ 2 ≤ n) (h2 : n ≤ ((hi : ℝ) / Q) ^ 2) :
    inIv (Real.sqrt n) (lo, hi) := by
  constructor
  · rw [← Real.sqrt_sq (div_nonneg (by exact_mod_cast hlo) (by norm_num [Q]))]
    exact Real.sqrt_le_sqrt h1
  · rw [← Real.sqrt_sq (div_nonneg (by exact_mod_cast hhi) (by norm_num [Q]))]
    exact Real.sqrt_le_sqrt h2

def c_s3 : Iv := (1732050, 1732051)
def c_s2 : Iv := (1414213, 1414214)
def c_s6 : Iv := (2449489, 2449490)
def c_aRe : Iv := (170312, 170313)
def c_aIm : Iv := (635614, 635615)
def c_s2Re : Iv := (240857, 240859)
def c_s2Im : Iv := (898895, 898896)
def c_s3Re : Iv := (294989, 294991)
def c_s3Im : Iv := (1100917, 1100918)
def c_s6Re : Iv := (417178, 417179)
def c_s6Im : Iv := (1556932, 1556933)

lemma inIv_s3 : inIv (Real.sqrt 3) c_s3 :=
  sqrt_iv (by norm_num) (by norm_num) (by norm_num [Q]) (by norm_num [Q])
lemma inIv_s2 : inIv (Real.sqrt 2) c_s2 :=
  sqrt_iv (by norm_num) (by norm_num) (by norm_num [Q]) (by norm_num [Q])
lemma inIv_s6 : inIv (Real.sqrt 6) c_s6 :=
  sqrt_iv (by norm_num) (by norm_num) (by norm_num [Q]) (by norm_num [Q])

private lemma inIv_of_sq {x : ℝ} {lo hi : ℤ} (hx : 0 ≤ x)
    (h1 : ((lo : ℝ) / Q) ^ 2 ≤ x ^ 2) (h2 : x ^ 2 ≤ ((hi : ℝ) / Q) ^ 2)
    (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) : inIv x (lo, hi) := by
  have hlo' : (0 : ℝ) ≤ (lo : ℝ) / Q := div_nonneg (by exact_mod_cast hlo) (by norm_num [Q])
  have hhi' : (0 : ℝ) ≤ (hi : ℝ) / Q := div_nonneg (by exact_mod_cast hhi) (by norm_num [Q])
  exact ⟨by nlinarith, by nlinarith⟩

lemma inIv_aRe : inIv aRe c_aRe := by
  obtain ⟨h3l, h3h⟩ := inIv_s3
  refine inIv_of_sq (Real.sqrt_nonneg _) ?_ ?_ (by norm_num) (by norm_num)
  · rw [aRe_sq]; norm_num [c_s3, c_aRe, Q] at h3l ⊢; linarith
  · rw [aRe_sq]; norm_num [c_s3, c_aRe, Q] at h3h ⊢; linarith

lemma inIv_aIm : inIv aIm c_aIm := by
  obtain ⟨h3l, h3h⟩ := inIv_s3
  refine inIv_of_sq (Real.sqrt_nonneg _) ?_ ?_ (by norm_num) (by norm_num)
  · rw [aIm_sq]; norm_num [c_s3, c_aIm, Q] at h3l ⊢; linarith
  · rw [aIm_sq]; norm_num [c_s3, c_aIm, Q] at h3h ⊢; linarith

lemma inIv_s2Re : inIv (Real.sqrt 2 * aRe) c_s2Re := by
  obtain ⟨h3l, h3h⟩ := inIv_s3
  have hsq : (Real.sqrt 2 * aRe) ^ 2 = (2 * Real.sqrt 3 - 3) / 8 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), aRe_sq]; ring
  refine inIv_of_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ?_ ?_ (by norm_num) (by norm_num)
  · rw [hsq]; norm_num [c_s3, c_s2Re, Q] at h3l ⊢; linarith
  · rw [hsq]; norm_num [c_s3, c_s2Re, Q] at h3h ⊢; linarith

lemma inIv_s2Im : inIv (Real.sqrt 2 * aIm) c_s2Im := by
  obtain ⟨h3l, h3h⟩ := inIv_s3
  have hsq : (Real.sqrt 2 * aIm) ^ 2 = (2 * Real.sqrt 3 + 3) / 8 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), aIm_sq]; ring
  refine inIv_of_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ?_ ?_ (by norm_num) (by norm_num)
  · rw [hsq]; norm_num [c_s3, c_s2Im, Q] at h3l ⊢; linarith
  · rw [hsq]; norm_num [c_s3, c_s2Im, Q] at h3h ⊢; linarith

lemma inIv_s3Re : inIv (Real.sqrt 3 * aRe) c_s3Re := by
  obtain ⟨h3l, h3h⟩ := inIv_s3
  have hsq : (Real.sqrt 3 * aRe) ^ 2 = (6 * Real.sqrt 3 - 9) / 16 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), aRe_sq]; ring
  refine inIv_of_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ?_ ?_ (by norm_num) (by norm_num)
  · rw [hsq]; norm_num [c_s3, c_s3Re, Q] at h3l ⊢; linarith
  · rw [hsq]; norm_num [c_s3, c_s3Re, Q] at h3h ⊢; linarith

lemma inIv_s3Im : inIv (Real.sqrt 3 * aIm) c_s3Im := by
  obtain ⟨h3l, h3h⟩ := inIv_s3
  have hsq : (Real.sqrt 3 * aIm) ^ 2 = (6 * Real.sqrt 3 + 9) / 16 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), aIm_sq]; ring
  refine inIv_of_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ?_ ?_ (by norm_num) (by norm_num)
  · rw [hsq]; norm_num [c_s3, c_s3Im, Q] at h3l ⊢; linarith
  · rw [hsq]; norm_num [c_s3, c_s3Im, Q] at h3h ⊢; linarith

lemma inIv_s6Re : inIv (Real.sqrt 6 * aRe) c_s6Re := by
  obtain ⟨h3l, h3h⟩ := inIv_s3
  have hsq : (Real.sqrt 6 * aRe) ^ 2 = (6 * Real.sqrt 3 - 9) / 8 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), aRe_sq]; ring
  refine inIv_of_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ?_ ?_ (by norm_num) (by norm_num)
  · rw [hsq]; norm_num [c_s3, c_s6Re, Q] at h3l ⊢; linarith
  · rw [hsq]; norm_num [c_s3, c_s6Re, Q] at h3h ⊢; linarith

lemma inIv_s6Im : inIv (Real.sqrt 6 * aIm) c_s6Im := by
  obtain ⟨h3l, h3h⟩ := inIv_s3
  have hsq : (Real.sqrt 6 * aIm) ^ 2 = (6 * Real.sqrt 3 + 9) / 8 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), aIm_sq]; ring
  refine inIv_of_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ?_ ?_ (by norm_num) (by norm_num)
  · rw [hsq]; norm_num [c_s3, c_s6Im, Q] at h3l ⊢; linarith
  · rw [hsq]; norm_num [c_s3, c_s6Im, Q] at h3h ⊢; linarith

private lemma iv_step {accX x : ℝ} {accIv iv : Iv} (c : ℤ)
    (ha : inIv accX accIv) (hx : inIv x iv) :
    inIv (accX + (c : ℝ) * x)
      (if 0 ≤ c then (accIv.1 + c * iv.1, accIv.2 + c * iv.2)
       else (accIv.1 + c * iv.2, accIv.2 + c * iv.1)) := by
  obtain ⟨al, ah⟩ := ha
  obtain ⟨xl, xh⟩ := hx
  split_ifs with hc
  · have hc' : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    constructor <;> simp only [Int.cast_add, Int.cast_mul, add_div, mul_div_assoc] <;> nlinarith
  · have hc' : (c : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hc)
    constructor <;> simp only [Int.cast_add, Int.cast_mul, add_div, mul_div_assoc] <;> nlinarith

def faceIv (v : Five.Four ℤ) : Iv × Iv × Iv × ℤ :=
  let (z, s, k, h) := coords v
  let sc := score v
  let nx := ivLin [(4 * rr z k, c_s2Re), (4 * ii z k, c_s6Im),
                   (4 * rr s h, c_s6Re), (12 * ii s h, c_s2Im)]
  let ny := ivLin [(-6 * ii z h, c_s2), (rr s k + 3 * ii s k, c_s6)]
  let nz := ivLin [(4 * rr z s, c_aRe), (-4 * ii z s, c_s3Im),
                   (-8 * rr k h, c_s3Re), (24 * ii k h, c_aIm)]
  let bhi := 4 * (sc.1 - 4) * Q + 4 * sc.2 * c_s3.2
  (nx, ny, nz, bhi)

lemma faceIv_sound (v : Five.Four ℤ) :
    let (nx, ny, nz, bhi) := faceIv v
    inIv (16 * (Φ (evalSym v)).2.1) nx ∧
    inIv (16 * (Φ (evalSym v)).2.2.1) ny ∧
    inIv (16 * (Φ (evalSym v)).2.2.2) nz ∧
    4 * (2 * F (evalSym v) - 4) ≤ (bhi : ℝ) / Q := by
  have h0 : inIv (0 : ℝ) (0, 0) := by simp [inIv]
  rcases hcv : coords v with ⟨z, s, k, h⟩
  dsimp only [faceIv]
  rw [hcv]
  dsimp only [ivLin, List.foldl]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hx := Φ_evalSym_x v
    rw [hcv] at hx; dsimp only at hx
    have h1 := iv_step (4 * rr z k) h0 inIv_s2Re
    have h2 := iv_step (4 * ii z k) h1 inIv_s6Im
    have h3 := iv_step (4 * rr s h) h2 inIv_s6Re
    have h4 := iv_step (12 * ii s h) h3 inIv_s2Im
    rwa [show (0 : ℝ) + (4 * rr z k : ℤ) * (Real.sqrt 2 * aRe) +
      (4 * ii z k : ℤ) * (Real.sqrt 6 * aIm) +
      (4 * rr s h : ℤ) * (Real.sqrt 6 * aRe) +
      (12 * ii s h : ℤ) * (Real.sqrt 2 * aIm) = 16 * (Φ (evalSym v)).2.1 by
        push_cast; linarith] at h4
  · have hy := Φ_evalSym_y v
    rw [hcv] at hy; dsimp only at hy
    have h1 := iv_step (-6 * ii z h) h0 inIv_s2
    have h2 := iv_step (rr s k + 3 * ii s k) h1 inIv_s6
    rwa [show (0 : ℝ) + (-6 * ii z h : ℤ) * Real.sqrt 2 +
      ((rr s k + 3 * ii s k : ℤ) : ℝ) * Real.sqrt 6 = 16 * (Φ (evalSym v)).2.2.1 by
        push_cast at hy ⊢; linarith] at h2
  · have hz := Φ_evalSym_z v
    rw [hcv] at hz; dsimp only at hz
    have h1 := iv_step (4 * rr z s) h0 inIv_aRe
    have h2 := iv_step (-4 * ii z s) h1 inIv_s3Im
    have h3 := iv_step (-8 * rr k h) h2 inIv_s3Re
    have h4 := iv_step (24 * ii k h) h3 inIv_aIm
    rwa [show (0 : ℝ) + (4 * rr z s : ℤ) * aRe +
      (-4 * ii z s : ℤ) * (Real.sqrt 3 * aIm) +
      (-8 * rr k h : ℤ) * (Real.sqrt 3 * aRe) +
      (24 * ii k h : ℤ) * aIm = 16 * (Φ (evalSym v)).2.2.2 by
        push_cast; linarith] at h4
  · have hF := F_evalSym v
    have hs2 : 0 ≤ (score v).2 := by
      unfold score; linarith [eNorm_nonneg (coords v).2.1, eNorm_nonneg (coords v).2.2.1]
    have hs2' : (0 : ℝ) ≤ ((score v).2 : ℝ) := by exact_mod_cast hs2
    have h3h := inIv_s3.2
    have hQ : (Q : ℝ) ≠ 0 := by norm_num [Q]
    push_cast
    rw [hF, add_div, mul_div_cancel_right₀ _ hQ]
    have hmul : (4 * (score v).2 : ℝ) * Real.sqrt 3 ≤ (4 * (score v).2 : ℝ) * ((c_s3.2 : ℝ) / Q) :=
      mul_le_mul_of_nonneg_left h3h (by linarith)
    rw [← mul_div_assoc] at hmul
    linarith

/-! ## `V₄` symmetry and the 654-leaf exact integer KD-tree -/

/-- Exact integer signature of a face `(4 nx, 4 ny, 4 nz, score)` for checking `V₄` symmetry. -/
def faceSig (v : Five.Four ℤ) :
    (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ) :=
  let (z, s, k, h) := coords v
  ((rr z k, ii z k, rr s h, ii s h),
   (ii z h, rr s k + 3 * ii s k),
   (rr z s, ii z s, rr k h, ii k h),
   score v)

def flipSig (sx sy sz : ℤ)
    (sig : (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ)) :=
  let ((x1, x2, x3, x4), (y1, y2), (z1, z2, z3, z4), sc) := sig
  ((sx * x1, sx * x2, sx * x3, sx * x4),
   (sy * y1, sy * y2),
   (sz * z1, sz * z2, sz * z3, sz * z4),
   sc)

def W_sigs := W22.map (fun w => faceSig (Five.coeff w))

def checkV4 : Bool :=
  [(-1, 1, -1), (-1, -1, 1), (1, -1, -1)].all fun (sx, sy, sz) =>
    W_sigs.all fun sig => W_sigs.contains (flipSig sx sy sz sig)

private lemma all_split_dir {α : Type*} (p : α → Bool) (l : List α) (n : Nat)
    (h1 : (l.take n).all p = true) (h2 : (l.drop n).all p = true) :
    l.all p = true := by
  rw [← List.take_append_drop n l, List.all_append, h1, h2]
  rfl

private lemma v4_0a : (W_sigs.take 11).all (fun sig => W_sigs.contains (flipSig (-1) 1 (-1) sig)) = true := by decide +kernel
private lemma v4_0b : (W_sigs.drop 11).all (fun sig => W_sigs.contains (flipSig (-1) 1 (-1) sig)) = true := by decide +kernel
private lemma v4_1a : (W_sigs.take 11).all (fun sig => W_sigs.contains (flipSig (-1) (-1) 1 sig)) = true := by decide +kernel
private lemma v4_1b : (W_sigs.drop 11).all (fun sig => W_sigs.contains (flipSig (-1) (-1) 1 sig)) = true := by decide +kernel
private lemma v4_2a : (W_sigs.take 11).all (fun sig => W_sigs.contains (flipSig 1 (-1) (-1) sig)) = true := by decide +kernel
private lemma v4_2b : (W_sigs.drop 11).all (fun sig => W_sigs.contains (flipSig 1 (-1) (-1) sig)) = true := by decide +kernel

lemma checkV4_ok : checkV4 = true := by
  unfold checkV4
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  rw [all_split_dir _ W_sigs 11 v4_0a v4_0b,
      all_split_dir _ W_sigs 11 v4_1a v4_1b,
      all_split_dir _ W_sigs 11 v4_2a v4_2b]
  rfl

/-- The 22-face Klein polytope `InPoly x y z`. -/
def InPoly (x y z : ℝ) : Prop :=
  ∀ w ∈ W22,
    4 * ((Φ (ρSym (val r s w))).2.1 * x +
         (Φ (ρSym (val r s w))).2.2.1 * y +
         (Φ (ρSym (val r s w))).2.2.2 * z) ≤ 2 * F (ρSym (val r s w)) - 4

lemma inPoly_flip {x y z : ℝ} (h : InPoly x y z) {sx sy sz : ℤ}
    (hsym : (sx, sy, sz) = (-1, 1, -1) ∨ (sx, sy, sz) = (-1, -1, 1) ∨ (sx, sy, sz) = (1, -1, -1)) :
    InPoly ((sx : ℝ) * x) ((sy : ℝ) * y) ((sz : ℝ) * z) := by
  intro w hw
  have hsig_mem : faceSig (Five.coeff w) ∈ W_sigs := List.mem_map.mpr ⟨w, hw, rfl⟩
  have hflip_mem : flipSig sx sy sz (faceSig (Five.coeff w)) ∈ W_sigs := by
    have hall := List.all_eq_true.mp checkV4_ok (sx, sy, sz) (by
      rcases hsym with h1 | h1 | h1 <;> simp [h1])
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hall _ hsig_mem)
  obtain ⟨w', hw', hsig_eq⟩ := List.mem_map.mp hflip_mem
  have hw'h := h w' hw'
  rw [ρSym_val_eq_eval w'] at hw'h
  rw [ρSym_val_eq_eval w]
  have hx1 := Φ_evalSym_x (Five.coeff w)
  have hy1 := Φ_evalSym_y (Five.coeff w)
  have hz1 := Φ_evalSym_z (Five.coeff w)
  have hF1 := F_evalSym (Five.coeff w)
  have hx2 := Φ_evalSym_x (Five.coeff w')
  have hy2 := Φ_evalSym_y (Five.coeff w')
  have hz2 := Φ_evalSym_z (Five.coeff w')
  have hF2 := F_evalSym (Five.coeff w')
  simp only [faceSig, flipSig, Prod.mk.injEq] at hsig_eq
  rcases hsig_eq with ⟨⟨ex1, ex2, ex3, ex4⟩, ⟨ey1, ey2⟩, ⟨ez1, ez2, ez3, ez4⟩, esc⟩
  dsimp only at hx1 hy1 hz1 hx2 hy2 hz2
  have hxeq : (Φ (evalSym (Five.coeff w'))).2.1 = (sx : ℝ) * (Φ (evalSym (Five.coeff w))).2.1 := by
    rw [show (rr (coords (Five.coeff w')).1 (coords (Five.coeff w')).2.2.1 : ℝ) =
      (sx : ℝ) * rr (coords (Five.coeff w)).1 (coords (Five.coeff w)).2.2.1 by exact_mod_cast ex1,
      show (ii (coords (Five.coeff w')).1 (coords (Five.coeff w')).2.2.1 : ℝ) =
      (sx : ℝ) * ii (coords (Five.coeff w)).1 (coords (Five.coeff w)).2.2.1 by exact_mod_cast ex2,
      show (rr (coords (Five.coeff w')).2.1 (coords (Five.coeff w')).2.2.2 : ℝ) =
      (sx : ℝ) * rr (coords (Five.coeff w)).2.1 (coords (Five.coeff w)).2.2.2 by exact_mod_cast ex3,
      show (ii (coords (Five.coeff w')).2.1 (coords (Five.coeff w')).2.2.2 : ℝ) =
      (sx : ℝ) * ii (coords (Five.coeff w)).2.1 (coords (Five.coeff w)).2.2.2 by exact_mod_cast ex4] at hx2
    linear_combination (1 / 4 : ℝ) * (hx2 - (sx : ℝ) * hx1)
  have hyeq : (Φ (evalSym (Five.coeff w'))).2.2.1 = (sy : ℝ) * (Φ (evalSym (Five.coeff w))).2.2.1 := by
    rw [show (ii (coords (Five.coeff w')).1 (coords (Five.coeff w')).2.2.2 : ℝ) =
      (sy : ℝ) * ii (coords (Five.coeff w)).1 (coords (Five.coeff w)).2.2.2 by exact_mod_cast ey1,
      show ((rr (coords (Five.coeff w')).2.1 (coords (Five.coeff w')).2.2.1 +
        3 * ii (coords (Five.coeff w')).2.1 (coords (Five.coeff w')).2.2.1 : ℤ) : ℝ) =
      (sy : ℝ) * ((rr (coords (Five.coeff w)).2.1 (coords (Five.coeff w)).2.2.1 +
        3 * ii (coords (Five.coeff w)).2.1 (coords (Five.coeff w)).2.2.1 : ℤ) : ℝ) by exact_mod_cast ey2] at hy2
    linear_combination (1 / 16 : ℝ) * (hy2 - (sy : ℝ) * hy1)
  have hzeq : (Φ (evalSym (Five.coeff w'))).2.2.2 = (sz : ℝ) * (Φ (evalSym (Five.coeff w))).2.2.2 := by
    rw [show (rr (coords (Five.coeff w')).1 (coords (Five.coeff w')).2.1 : ℝ) =
      (sz : ℝ) * rr (coords (Five.coeff w)).1 (coords (Five.coeff w)).2.1 by exact_mod_cast ez1,
      show (ii (coords (Five.coeff w')).1 (coords (Five.coeff w')).2.1 : ℝ) =
      (sz : ℝ) * ii (coords (Five.coeff w)).1 (coords (Five.coeff w)).2.1 by exact_mod_cast ez2,
      show (rr (coords (Five.coeff w')).2.2.1 (coords (Five.coeff w')).2.2.2 : ℝ) =
      (sz : ℝ) * rr (coords (Five.coeff w)).2.2.1 (coords (Five.coeff w)).2.2.2 by exact_mod_cast ez3,
      show (ii (coords (Five.coeff w')).2.2.1 (coords (Five.coeff w')).2.2.2 : ℝ) =
      (sz : ℝ) * ii (coords (Five.coeff w)).2.2.1 (coords (Five.coeff w)).2.2.2 by exact_mod_cast ez4] at hz2
    linear_combination (1 / 4 : ℝ) * (hz2 - (sz : ℝ) * hz1)
  have hFeq : F (evalSym (Five.coeff w')) = F (evalSym (Five.coeff w)) := by
    rw [esc] at hF2; linarith
  rw [hxeq, hyeq, hzeq, hFeq] at hw'h
  rcases hsym with h1 | h1 | h1
  · rcases Prod.mk.inj h1 with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; push_cast at hw'h ⊢; linarith
  · rcases Prod.mk.inj h1 with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; push_cast at hw'h ⊢; linarith
  · rcases Prod.mk.inj h1 with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; push_cast at hw'h ⊢; linarith

def W_faces : Array (Iv × Iv × Iv × ℤ) :=
  (W22.map (fun w => faceIv (Five.coeff w))).toArray

def Bscale : ℤ := 8192

def minProd (iv : Iv) (lo hi : ℤ) : ℤ :=
  min (min (iv.1 * lo) (iv.1 * hi)) (min (iv.2 * lo) (iv.2 * hi))

def absMax (lo hi : ℤ) : ℤ := max (|lo|) (|hi|)

def checkKD (x0 x1 y0 y1 z0 z1 : ℤ) : KDTree → Bool
  | .b =>
    let mx := absMax x0 x1
    let my := absMax y0 y1
    let mz := absMax z0 z1
    decide (10000 * (mx * mx + my * my + mz * mz) < 6561 * Bscale * Bscale)
  | .f idx =>
    match W_faces[idx]? with
    | none => false
    | some (nx, ny, nz, bhi) =>
      decide (minProd nx x0 x1 + minProd ny y0 y1 + minProd nz z0 z1 > bhi * Bscale)
  | .s axis t1 t2 =>
    if axis == 0 then
      let mid := (x0 + x1) / 2
      checkKD x0 mid y0 y1 z0 z1 t1 && checkKD mid x1 y0 y1 z0 z1 t2
    else if axis == 1 then
      let mid := (y0 + y1) / 2
      checkKD x0 x1 y0 mid z0 z1 t1 && checkKD x0 x1 mid y1 z0 z1 t2
    else
      let mid := (z0 + z1) / 2
      checkKD x0 x1 y0 y1 z0 mid t1 && checkKD x0 x1 y0 y1 mid z1 t2

private lemma checkKD_s0 {x0 x1 y0 y1 z0 z1 : ℤ} {t1 t2 : KDTree}
    (h1 : checkKD x0 ((x0 + x1) / 2) y0 y1 z0 z1 t1 = true)
    (h2 : checkKD ((x0 + x1) / 2) x1 y0 y1 z0 z1 t2 = true) :
    checkKD x0 x1 y0 y1 z0 z1 (.s 0 t1 t2) = true := by
  simp only [checkKD, beq_self_eq_true, ↓reduceIte, h1, h2, Bool.and_self]

private lemma checkKD_s1 {x0 x1 y0 y1 z0 z1 : ℤ} {t1 t2 : KDTree}
    (h1 : checkKD x0 x1 y0 ((y0 + y1) / 2) z0 z1 t1 = true)
    (h2 : checkKD x0 x1 ((y0 + y1) / 2) y1 z0 z1 t2 = true) :
    checkKD x0 x1 y0 y1 z0 z1 (.s 1 t1 t2) = true := by
  simp only [checkKD, show (1 == 0) = false by decide, show (1 == 1) = true by decide,
    Bool.false_eq_true, ↓reduceIte, h1, h2, Bool.and_self]

private lemma checkKD_s2 {x0 x1 y0 y1 z0 z1 : ℤ} {t1 t2 : KDTree}
    (h1 : checkKD x0 x1 y0 y1 z0 ((z0 + z1) / 2) t1 = true)
    (h2 : checkKD x0 x1 y0 y1 ((z0 + z1) / 2) z1 t2 = true) :
    checkKD x0 x1 y0 y1 z0 z1 (.s 2 t1 t2) = true := by
  simp only [checkKD, show (2 == 0) = false by decide, show (2 == 1) = false by decide,
    Bool.false_eq_true, ↓reduceIte, h1, h2, Bool.and_self]

private lemma kdSub_ok_0 : checkKD (0) (2560) (0) (2048) (-7680) (-5120) kdSub_0 = true := by decide +kernel
private lemma kdSub_ok_1 : checkKD (0) (2560) (2048) (4096) (-7680) (-5120) kdSub_1 = true := by decide +kernel
private lemma kdSub_ok_2 : checkKD (0) (5120) (0) (4096) (-5120) (0) kdSub_2 = true := by decide +kernel
private lemma kdSub_ok_3 : checkKD (0) (2560) (4096) (8192) (-5120) (-2560) kdSub_3 = true := by decide +kernel
private lemma kdSub_ok_4 : checkKD (0) (2560) (4096) (6144) (-2560) (0) kdSub_4 = true := by decide +kernel
private lemma kdSub_ok_5 : checkKD (0) (1280) (6144) (8192) (-2560) (-1280) kdSub_5 = true := by decide +kernel
private lemma kdSub_ok_6 : checkKD (0) (640) (6144) (7168) (-1280) (0) kdSub_6 = true := by decide +kernel
private lemma kdSub_ok_7 : checkKD (640) (1280) (6144) (7168) (-1280) (0) kdSub_7 = true := by decide +kernel
private lemma kdSub_ok_8 : checkKD (0) (2560) (0) (4096) (2560) (5120) kdSub_8 = true := by decide +kernel
private lemma kdSub_ok_9 : checkKD (2560) (5120) (0) (4096) (0) (2560) kdSub_9 = true := by decide +kernel
private lemma kdSub_ok_10 : checkKD (2560) (5120) (0) (2048) (2560) (5120) kdSub_10 = true := by decide +kernel
private lemma kdSub_ok_11 : checkKD (2560) (3840) (2048) (4096) (2560) (3840) kdSub_11 = true := by decide +kernel
private lemma kdSub_ok_12 : checkKD (2560) (3840) (2048) (3072) (3840) (5120) kdSub_12 = true := by decide +kernel
private lemma kdSub_ok_13 : checkKD (2560) (3840) (3072) (4096) (3840) (5120) kdSub_13 = true := by decide +kernel
private lemma kdSub_ok_14 : checkKD (3840) (5120) (2048) (4096) (2560) (5120) kdSub_14 = true := by decide +kernel
private lemma kdSub_ok_15 : checkKD (0) (2560) (4096) (6144) (0) (2560) kdSub_15 = true := by decide +kernel
private lemma kdSub_ok_16 : checkKD (0) (2560) (6144) (8192) (0) (2560) kdSub_16 = true := by decide +kernel
private lemma kdSub_ok_17 : checkKD (0) (2560) (4096) (8192) (2560) (5120) kdSub_17 = true := by decide +kernel
private lemma kdSub_ok_18 : checkKD (2560) (5120) (4096) (8192) (0) (5120) kdSub_18 = true := by decide +kernel
private lemma kdSub_ok_19 : checkKD (0) (2560) (0) (2048) (5120) (7680) kdSub_19 = true := by decide +kernel
private lemma kdSub_ok_20 : checkKD (0) (1280) (2048) (3072) (5120) (6400) kdSub_20 = true := by decide +kernel
private lemma kdSub_ok_21 : checkKD (0) (640) (3072) (4096) (5120) (6400) kdSub_21 = true := by decide +kernel
private lemma kdSub_ok_22 : checkKD (640) (1280) (3072) (4096) (5120) (6400) kdSub_22 = true := by decide +kernel
private lemma kdSub_ok_23 : checkKD (1280) (1920) (2048) (3072) (5120) (6400) kdSub_23 = true := by decide +kernel
private lemma kdSub_ok_24 : checkKD (1920) (2560) (2048) (2560) (5120) (5760) kdSub_24 = true := by decide +kernel
private lemma kdSub_ok_25 : checkKD (1920) (2240) (2560) (3072) (5120) (5440) kdSub_25 = true := by decide +kernel
private lemma kdSub_ok_26 : checkKD (1920) (2080) (2560) (2816) (5440) (5760) kdSub_26 = true := by decide +kernel
private lemma kdSub_ok_27 : checkKD (2080) (2240) (2688) (2816) (5440) (5600) kdSub_27 = true := by decide +kernel
private lemma kdSub_ok_28 : checkKD (1920) (2080) (2816) (3072) (5440) (5760) kdSub_28 = true := by decide +kernel
private lemma kdSub_ok_29 : checkKD (2080) (2240) (2816) (3072) (5440) (5760) kdSub_29 = true := by decide +kernel
private lemma kdSub_ok_30 : checkKD (2240) (2560) (2560) (3072) (5120) (5440) kdSub_30 = true := by decide +kernel
private lemma kdSub_ok_31 : checkKD (2240) (2400) (2560) (2688) (5440) (5600) kdSub_31 = true := by decide +kernel
private lemma kdSub_ok_32 : checkKD (2240) (2320) (2688) (2816) (5440) (5600) kdSub_32 = true := by decide +kernel
private lemma kdSub_ok_33 : checkKD (2320) (2400) (2688) (2816) (5440) (5600) kdSub_33 = true := by decide +kernel
private lemma kdSub_ok_34 : checkKD (2400) (2560) (2560) (2816) (5440) (5760) kdSub_34 = true := by decide +kernel
private lemma kdSub_ok_35 : checkKD (2240) (2560) (2816) (3072) (5440) (5760) kdSub_35 = true := by decide +kernel
private lemma kdSub_ok_36 : checkKD (1280) (2560) (3072) (4096) (5120) (6400) kdSub_36 = true := by decide +kernel
private lemma kdSub_ok_37 : checkKD (2560) (5120) (0) (2048) (5120) (7680) kdSub_37 = true := by decide +kernel
private lemma kdSub_ok_38 : checkKD (2560) (2880) (2048) (2560) (5120) (5760) kdSub_38 = true := by decide +kernel
private lemma kdSub_ok_39 : checkKD (2880) (3200) (2048) (2560) (5120) (5760) kdSub_39 = true := by decide +kernel
private lemma kdSub_ok_40 : checkKD (2560) (2720) (2560) (2816) (5120) (5440) kdSub_40 = true := by decide +kernel
private lemma kdSub_ok_41 : checkKD (2720) (2880) (2560) (2816) (5120) (5440) kdSub_41 = true := by decide +kernel
private lemma kdSub_ok_42 : checkKD (2560) (2880) (2560) (3072) (5440) (5760) kdSub_42 = true := by decide +kernel
private lemma kdSub_ok_43 : checkKD (2880) (3200) (2560) (3072) (5120) (5760) kdSub_43 = true := by decide +kernel
private lemma kdSub_ok_44 : checkKD (3200) (3840) (2048) (3072) (5120) (6400) kdSub_44 = true := by decide +kernel

lemma kdCert_ok : checkKD 0 5120 0 8192 (-10240) 10240 kdCert = true :=
  (checkKD_s2 (checkKD_s2 (checkKD_s1 (checkKD_s0 (checkKD_s2 (by decide +kernel : checkKD (0) (2560) (0) (4096) (-10240) (-7680) (.f 12) = true) (checkKD_s1 kdSub_ok_0 kdSub_ok_1)) (by decide +kernel : checkKD (2560) (5120) (0) (4096) (-10240) (-5120) (.f 0) = true)) (by decide +kernel : checkKD (0) (5120) (4096) (8192) (-10240) (-5120) (.f 0) = true)) (checkKD_s1 kdSub_ok_2 (checkKD_s0 (checkKD_s2 kdSub_ok_3 (checkKD_s1 kdSub_ok_4 (checkKD_s0 (checkKD_s2 kdSub_ok_5 (checkKD_s1 (checkKD_s0 kdSub_ok_6 kdSub_ok_7) (by decide +kernel : checkKD (0) (1280) (7168) (8192) (-1280) (0) (.f 8) = true))) (by decide +kernel : checkKD (1280) (2560) (6144) (8192) (-2560) (0) (.f 0) = true)))) (by decide +kernel : checkKD (2560) (5120) (4096) (8192) (-5120) (0) (.f 0) = true)))) (checkKD_s2 (checkKD_s1 (checkKD_s0 (checkKD_s2 (by decide +kernel : checkKD (0) (2560) (0) (4096) (0) (2560) .b = true) kdSub_ok_8) (checkKD_s2 kdSub_ok_9 (checkKD_s1 kdSub_ok_10 (checkKD_s0 (checkKD_s2 kdSub_ok_11 (checkKD_s1 kdSub_ok_12 kdSub_ok_13)) kdSub_ok_14)))) (checkKD_s0 (checkKD_s2 (checkKD_s1 kdSub_ok_15 kdSub_ok_16) kdSub_ok_17) kdSub_ok_18)) (checkKD_s1 (checkKD_s0 (checkKD_s2 (checkKD_s1 kdSub_ok_19 (checkKD_s0 (checkKD_s2 (checkKD_s1 kdSub_ok_20 (checkKD_s0 kdSub_ok_21 kdSub_ok_22)) (by decide +kernel : checkKD (0) (1280) (2048) (4096) (6400) (7680) (.f 21) = true)) (checkKD_s2 (checkKD_s1 (checkKD_s0 kdSub_ok_23 (checkKD_s2 (checkKD_s1 kdSub_ok_24 (checkKD_s0 (checkKD_s2 kdSub_ok_25 (checkKD_s1 (checkKD_s0 kdSub_ok_26 (checkKD_s2 (checkKD_s1 (by decide +kernel : checkKD (2080) (2240) (2560) (2688) (5440) (5600) .b = true) kdSub_ok_27) (by decide +kernel : checkKD (2080) (2240) (2560) (2816) (5600) (5760) (.f 21) = true))) (checkKD_s0 kdSub_ok_28 kdSub_ok_29))) (checkKD_s2 kdSub_ok_30 (checkKD_s1 (checkKD_s0 (checkKD_s2 (checkKD_s1 kdSub_ok_31 (checkKD_s0 kdSub_ok_32 kdSub_ok_33)) (by decide +kernel : checkKD (2240) (2400) (2560) (2816) (5600) (5760) (.f 19) = true)) kdSub_ok_34) kdSub_ok_35)))) (by decide +kernel : checkKD (1920) (2560) (2048) (3072) (5760) (6400) (.f 19) = true))) kdSub_ok_36) (by decide +kernel : checkKD (1280) (2560) (2048) (4096) (6400) (7680) (.f 19) = true)))) (by decide +kernel : checkKD (0) (2560) (0) (4096) (7680) (10240) (.f 14) = true)) (checkKD_s2 (checkKD_s1 kdSub_ok_37 (checkKD_s0 (checkKD_s2 (checkKD_s1 (checkKD_s0 (checkKD_s2 (checkKD_s1 (checkKD_s0 kdSub_ok_38 kdSub_ok_39) (checkKD_s0 (checkKD_s2 (checkKD_s1 (checkKD_s0 kdSub_ok_40 kdSub_ok_41) (by decide +kernel : checkKD (2560) (2880) (2816) (3072) (5120) (5440) (.f 8) = true)) kdSub_ok_42) kdSub_ok_43)) (by decide +kernel : checkKD (2560) (3200) (2048) (3072) (5760) (6400) (.f 19) = true)) kdSub_ok_44) (by decide +kernel : checkKD (2560) (3840) (3072) (4096) (5120) (6400) (.f 8) = true)) (by decide +kernel : checkKD (2560) (3840) (2048) (4096) (6400) (7680) (.f 19) = true)) (by decide +kernel : checkKD (3840) (5120) (2048) (4096) (5120) (7680) (.f 4) = true))) (by decide +kernel : checkKD (2560) (5120) (0) (4096) (7680) (10240) (.f 19) = true))) (by decide +kernel : checkKD (0) (5120) (4096) (8192) (5120) (10240) (.f 8) = true))))

private lemma minProd_le {a x : ℝ} {iv : Iv} {lo hi : ℤ}
    (ha : inIv a iv) (hx1 : (lo : ℝ) / Bscale ≤ x) (hx2 : x ≤ (hi : ℝ) / Bscale) :
    ((minProd iv lo hi : ℤ) : ℝ) / (Q * Bscale) ≤ a * x := by
  have hQ : (0 : ℝ) < Q := by norm_num [Q]
  have hB : (0 : ℝ) < Bscale := by norm_num [Bscale]
  have hQB : (0 : ℝ) < Q * Bscale := mul_pos hQ hB
  rw [div_le_iff₀ hQB]
  have hlo : (lo : ℝ) ≤ Bscale * x := by rwa [div_le_iff₀ hB, mul_comm] at hx1
  have hhi : Bscale * x ≤ (hi : ℝ) := by rwa [le_div_iff₀ hB, mul_comm] at hx2
  have hal : (iv.1 : ℝ) ≤ Q * a := by
    have := ha.1; rwa [div_le_iff₀ hQ, mul_comm] at this
  have hah : Q * a ≤ (iv.2 : ℝ) := by
    have := ha.2; rwa [le_div_iff₀ hQ, mul_comm] at this
  have hm1 : (minProd iv lo hi : ℝ) ≤ (iv.1 : ℝ) * (lo : ℝ) := by
    exact_mod_cast le_trans (min_le_left _ _) (min_le_left _ _)
  have hm2 : (minProd iv lo hi : ℝ) ≤ (iv.1 : ℝ) * (hi : ℝ) := by
    exact_mod_cast le_trans (min_le_left _ _) (min_le_right _ _)
  have hm3 : (minProd iv lo hi : ℝ) ≤ (iv.2 : ℝ) * (lo : ℝ) := by
    exact_mod_cast le_trans (min_le_right _ _) (min_le_left _ _)
  have hm4 : (minProd iv lo hi : ℝ) ≤ (iv.2 : ℝ) * (hi : ℝ) := by
    exact_mod_cast le_trans (min_le_right _ _) (min_le_right _ _)
  have hkey : (minProd iv lo hi : ℝ) ≤ (Q * a) * (Bscale * x) := by
    by_cases hsign : 0 ≤ Q * a
    · have h1 : (Q * a) * (lo : ℝ) ≤ (Q * a) * (Bscale * x) :=
        mul_le_mul_of_nonneg_left hlo hsign
      by_cases hlo_s : (0 : ℝ) ≤ (lo : ℝ)
      · exact le_trans hm1 (le_trans (mul_le_mul_of_nonneg_right hal hlo_s) h1)
      · exact le_trans hm3 (le_trans (mul_le_mul_of_nonpos_right hah (le_of_not_ge hlo_s)) h1)
    · have h1 : (Q * a) * (hi : ℝ) ≤ (Q * a) * (Bscale * x) :=
        mul_le_mul_of_nonpos_left hhi (le_of_not_ge hsign)
      by_cases hhi_s : (0 : ℝ) ≤ (hi : ℝ)
      · exact le_trans hm2 (le_trans (mul_le_mul_of_nonneg_right hal hhi_s) h1)
      · exact le_trans hm4 (le_trans (mul_le_mul_of_nonpos_right hah (le_of_not_ge hhi_s)) h1)
  linarith

private lemma sq_le_absMax {x : ℝ} {lo hi : ℤ}
    (h1 : (lo : ℝ) / Bscale ≤ x) (h2 : x ≤ (hi : ℝ) / Bscale) :
    x ^ 2 ≤ ((absMax lo hi : ℤ) : ℝ) ^ 2 / (Bscale : ℝ) ^ 2 := by
  have hB : (0 : ℝ) < Bscale := by norm_num [Bscale]
  have habs : |x| ≤ ((absMax lo hi : ℤ) : ℝ) / Bscale := by
    rw [abs_le]
    have hlo : -((absMax lo hi : ℤ) : ℝ) ≤ (lo : ℝ) := by
      have : -(absMax lo hi) ≤ lo := by
        unfold absMax
        have h1 : |lo| ≤ max |lo| |hi| := le_max_left _ _
        have h2 : -|lo| ≤ lo := neg_abs_le lo
        omega
      exact_mod_cast this
    have hhi : (hi : ℝ) ≤ ((absMax lo hi : ℤ) : ℝ) := by
      have : hi ≤ absMax lo hi := by
        unfold absMax
        have h1 : |hi| ≤ max |lo| |hi| := le_max_right _ _
        have h2 : hi ≤ |hi| := le_abs_self hi
        omega
      exact_mod_cast this
    constructor
    · calc -(((absMax lo hi : ℤ) : ℝ) / Bscale) = (-((absMax lo hi : ℤ) : ℝ)) / Bscale := by ring
        _ ≤ (lo : ℝ) / Bscale := div_le_div_of_nonneg_right hlo hB.le
        _ ≤ x := h1
    · calc x ≤ (hi : ℝ) / Bscale := h2
        _ ≤ ((absMax lo hi : ℤ) : ℝ) / Bscale := div_le_div_of_nonneg_right hhi hB.le
  have hsq := pow_le_pow_left₀ (abs_nonneg x) habs 2
  rw [sq_abs, div_pow] at hsq
  exact hsq

lemma checkKD_sound (t : KDTree) {x0 x1 y0 y1 z0 z1 : ℤ}
    (ht : checkKD x0 x1 y0 y1 z0 z1 t = true)
    {x y z : ℝ} (hp : InPoly x y z)
    (hx1 : (x0 : ℝ) / Bscale ≤ x) (hx2 : x ≤ (x1 : ℝ) / Bscale)
    (hy1 : (y0 : ℝ) / Bscale ≤ y) (hy2 : y ≤ (y1 : ℝ) / Bscale)
    (hz1 : (z0 : ℝ) / Bscale ≤ z) (hz2 : z ≤ (z1 : ℝ) / Bscale) :
    x ^ 2 + y ^ 2 + z ^ 2 < 6561 / 10000 := by
  induction t generalizing x0 x1 y0 y1 z0 z1 with
  | b =>
    simp only [checkKD, decide_eq_true_eq] at ht
    have h1 := sq_le_absMax hx1 hx2
    have h2 := sq_le_absMax hy1 hy2
    have h3 := sq_le_absMax hz1 hz2
    have hB2 : (0 : ℝ) < (Bscale : ℝ) ^ 2 := by norm_num [Bscale]
    have htr : (10000 : ℝ) * (((absMax x0 x1 : ℤ) : ℝ) ^ 2 +
        ((absMax y0 y1 : ℤ) : ℝ) ^ 2 + ((absMax z0 z1 : ℤ) : ℝ) ^ 2) <
        6561 * (Bscale : ℝ) ^ 2 := by
      have : (10000 * (absMax x0 x1 * absMax x0 x1 + absMax y0 y1 * absMax y0 y1 +
          absMax z0 z1 * absMax z0 z1) : ℤ) < 6561 * Bscale * Bscale := ht
      have hr : ((10000 * (absMax x0 x1 * absMax x0 x1 + absMax y0 y1 * absMax y0 y1 +
          absMax z0 z1 * absMax z0 z1) : ℤ) : ℝ) < ((6561 * Bscale * Bscale : ℤ) : ℝ) := by
        exact_mod_cast this
      push_cast at hr; nlinarith
    have hsum : x ^ 2 + y ^ 2 + z ^ 2 ≤
        (((absMax x0 x1 : ℤ) : ℝ) ^ 2 + ((absMax y0 y1 : ℤ) : ℝ) ^ 2 +
          ((absMax z0 z1 : ℤ) : ℝ) ^ 2) / (Bscale : ℝ) ^ 2 := by
      rw [add_div, add_div]; linarith
    have hlt : (((absMax x0 x1 : ℤ) : ℝ) ^ 2 + ((absMax y0 y1 : ℤ) : ℝ) ^ 2 +
        ((absMax z0 z1 : ℤ) : ℝ) ^ 2) / (Bscale : ℝ) ^ 2 < 6561 / 10000 := by
      rw [div_lt_div_iff₀ hB2 (by norm_num : (0 : ℝ) < 10000)]; linarith
    linarith
  | f idx =>
    exfalso
    simp only [checkKD] at ht
    split at ht
    · contradiction
    · rename_i nx ny nz bhi heq
      simp only [decide_eq_true_eq] at ht
      have hlen : idx < W22.length := by
        have hlt : idx < W_faces.size := by
          by_contra hge
          have hnone : W_faces[idx]? = none := Array.getElem?_eq_none (le_of_not_gt hge)
          rw [hnone] at heq; contradiction
        simpa [W_faces] using hlt
      let w := W22[idx]
      have hw_mem : w ∈ W22 := List.getElem_mem hlen
      have hface_eq : faceIv (Five.coeff w) = (nx, ny, nz, bhi) := by
        have hget : W_faces[idx]? = some (faceIv (Five.coeff w)) := by
          simp [W_faces, w, hlen]
        rw [hget] at heq
        exact Option.some.inj heq
      have hsound := faceIv_sound (Five.coeff w)
      rw [hface_eq] at hsound
      obtain ⟨hsx, hsy, hsz, hsb⟩ := hsound
      have hpx := minProd_le hsx hx1 hx2
      have hpy := minProd_le hsy hy1 hy2
      have hpz := minProd_le hsz hz1 hz2
      have hpw := hp w hw_mem
      rw [ρSym_val_eq_eval w] at hpw
      have hQ : (0 : ℝ) < Q := by norm_num [Q]
      have hB : (0 : ℝ) < Bscale := by norm_num [Bscale]
      have hQB : (0 : ℝ) < Q * Bscale := mul_pos hQ hB
      have htr : ((bhi * Bscale : ℤ) : ℝ) <
          ((minProd nx x0 x1 + minProd ny y0 y1 + minProd nz z0 z1 : ℤ) : ℝ) := by
        exact_mod_cast ht
      have hdiv : (bhi : ℝ) / Q <
          ((minProd nx x0 x1 : ℤ) : ℝ) / (Q * Bscale) +
          ((minProd ny y0 y1 : ℤ) : ℝ) / (Q * Bscale) +
          ((minProd nz z0 z1 : ℤ) : ℝ) / (Q * Bscale) := by
        rw [← add_div, ← add_div, div_lt_div_iff₀ hQ hQB]
        push_cast at htr
        nlinarith
      linarith
  | s axis t1 t2 ih1 ih2 =>
    simp only [checkKD] at ht
    split_ifs at ht with h0 h1
    · simp only [Bool.and_eq_true] at ht
      rcases le_total x ((((x0 + x1) / 2 : ℤ) : ℝ) / Bscale) with h | h
      · exact ih1 ht.1 hx1 h hy1 hy2 hz1 hz2
      · exact ih2 ht.2 h hx2 hy1 hy2 hz1 hz2
    · simp only [Bool.and_eq_true] at ht
      rcases le_total y ((((y0 + y1) / 2 : ℤ) : ℝ) / Bscale) with h | h
      · exact ih1 ht.1 hx1 hx2 hy1 h hz1 hz2
      · exact ih2 ht.2 hx1 hx2 h hy2 hz1 hz2
    · simp only [Bool.and_eq_true] at ht
      rcases le_total z ((((z0 + z1) / 2 : ℤ) : ℝ) / Bscale) with h | h
      · exact ih1 ht.1 hx1 hx2 hy1 hy2 hz1 h
      · exact ih2 ht.2 hx1 hx2 hy1 hy2 h hz2

private lemma faceIv_a_bounds :
    14300000 < (faceIv (Five.coeff [a])).1.1 ∧
    9700000 < (faceIv (Five.coeff [a])).2.1.1 ∧
    (faceIv (Five.coeff [a])).2.2.1.2 < -7400000 ∧
    (faceIv (Five.coeff [a])).2.2.2 ≤ 8800000 ∧
    (faceIv (Five.coeff [A])).2.2.2 ≤ 8800000 ∧
    (faceIv (Five.coeff [b])).2.2.2 ≤ 8800000 ∧
    (faceIv (Five.coeff [B])).2.2.2 ≤ 8800000 := by
  decide +kernel

/-- Bounding box `|x| ≤ 5/8, |y| ≤ 1, |z| ≤ 5/4` directly from the first 4 faces `a, A, b, B`. -/
lemma inPoly_box {x y z : ℝ} (hp : InPoly x y z) :
    |x| ≤ 5 / 8 ∧ |y| ≤ 1 ∧ |z| ≤ 5 / 4 := by
  have ha := hp [a] (by decide +kernel)
  have hA := hp [A] (by decide +kernel)
  have hb := hp [b] (by decide +kernel)
  have hB := hp [B] (by decide +kernel)
  rw [ρSym_val_eq_eval [a]] at ha
  rw [ρSym_val_eq_eval [A]] at hA
  rw [ρSym_val_eq_eval [b]] at hb
  rw [ρSym_val_eq_eval [B]] at hB
  have hfa := faceIv_sound (Five.coeff [a])
  have hfA := faceIv_sound (Five.coeff [A])
  have hfb := faceIv_sound (Five.coeff [b])
  have hfB := faceIv_sound (Five.coeff [B])
  obtain ⟨hbx, hby, hbz, hba, hbA, hbb, hbB⟩ := faceIv_a_bounds
  have hax := Φ_evalSym_x (Five.coeff [a]); have hay := Φ_evalSym_y (Five.coeff [a]); have haz := Φ_evalSym_z (Five.coeff [a])
  have hAx := Φ_evalSym_x (Five.coeff [A]); have hAy := Φ_evalSym_y (Five.coeff [A]); have hAz := Φ_evalSym_z (Five.coeff [A])
  have hbx' := Φ_evalSym_x (Five.coeff [b]); have hby' := Φ_evalSym_y (Five.coeff [b]); have hbz' := Φ_evalSym_z (Five.coeff [b])
  have hBx := Φ_evalSym_x (Five.coeff [B]); have hBy := Φ_evalSym_y (Five.coeff [B]); have hBz := Φ_evalSym_z (Five.coeff [B])
  have hsA : faceSig (Five.coeff [A]) = flipSig (-1) 1 (-1) (faceSig (Five.coeff [a])) := by decide +kernel
  have hsb : faceSig (Five.coeff [b]) = flipSig (-1) (-1) 1 (faceSig (Five.coeff [a])) := by decide +kernel
  have hsB : faceSig (Five.coeff [B]) = flipSig 1 (-1) (-1) (faceSig (Five.coeff [a])) := by decide +kernel
  set nx := 16 * (Φ (evalSym (Five.coeff [a]))).2.1
  set ny := 16 * (Φ (evalSym (Five.coeff [a]))).2.2.1
  set nz := 16 * (Φ (evalSym (Five.coeff [a]))).2.2.2
  have hnx : (143 : ℝ) / 10 < nx := by
    have h1 : ((faceIv (Five.coeff [a])).1.1 : ℝ) / (Q : ℝ) ≤ nx := hfa.1.1
    have h2 : (14300000 : ℝ) < ((faceIv (Five.coeff [a])).1.1 : ℝ) := by exact_mod_cast hbx
    have hQ : (Q : ℝ) = 1000000 := by norm_num [Q]
    rw [hQ] at h1; linarith
  have hny : (97 : ℝ) / 10 < ny := by
    have h1 : ((faceIv (Five.coeff [a])).2.1.1 : ℝ) / (Q : ℝ) ≤ ny := hfa.2.1.1
    have h2 : (9700000 : ℝ) < ((faceIv (Five.coeff [a])).2.1.1 : ℝ) := by exact_mod_cast hby
    have hQ : (Q : ℝ) = 1000000 := by norm_num [Q]
    rw [hQ] at h1; linarith
  have hnz : nz < -(74 : ℝ) / 10 := by
    have h1 : nz ≤ ((faceIv (Five.coeff [a])).2.2.1.2 : ℝ) / (Q : ℝ) := hfa.2.2.1.2
    have h2 : ((faceIv (Five.coeff [a])).2.2.1.2 : ℝ) < -7400000 := by exact_mod_cast hbz
    have hQ : (Q : ℝ) = 1000000 := by norm_num [Q]
    rw [hQ] at h1; linarith
  have hb_ub : 4 * (2 * F (evalSym (Five.coeff [a])) - 4) ≤ 88 / 10 := by
    have h1 : 4 * (2 * F (evalSym (Five.coeff [a])) - 4) ≤ ((faceIv (Five.coeff [a])).2.2.2 : ℝ) / (Q : ℝ) := hfa.2.2.2
    have h2 : ((faceIv (Five.coeff [a])).2.2.2 : ℝ) ≤ 8800000 := by exact_mod_cast hba
    have hQ : (Q : ℝ) = 1000000 := by norm_num [Q]
    rw [hQ] at h1; linarith
  have hbA_ub : 4 * (2 * F (evalSym (Five.coeff [A])) - 4) ≤ 88 / 10 := by
    have h1 : 4 * (2 * F (evalSym (Five.coeff [A])) - 4) ≤ ((faceIv (Five.coeff [A])).2.2.2 : ℝ) / (Q : ℝ) := hfA.2.2.2
    have h2 : ((faceIv (Five.coeff [A])).2.2.2 : ℝ) ≤ 8800000 := by exact_mod_cast hbA
    have hQ : (Q : ℝ) = 1000000 := by norm_num [Q]
    rw [hQ] at h1; linarith
  have hbb_ub : 4 * (2 * F (evalSym (Five.coeff [b])) - 4) ≤ 88 / 10 := by
    have h1 : 4 * (2 * F (evalSym (Five.coeff [b])) - 4) ≤ ((faceIv (Five.coeff [b])).2.2.2 : ℝ) / (Q : ℝ) := hfb.2.2.2
    have h2 : ((faceIv (Five.coeff [b])).2.2.2 : ℝ) ≤ 8800000 := by exact_mod_cast hbb
    have hQ : (Q : ℝ) = 1000000 := by norm_num [Q]
    rw [hQ] at h1; linarith
  have hbB_ub : 4 * (2 * F (evalSym (Five.coeff [B])) - 4) ≤ 88 / 10 := by
    have h1 : 4 * (2 * F (evalSym (Five.coeff [B])) - 4) ≤ ((faceIv (Five.coeff [B])).2.2.2 : ℝ) / (Q : ℝ) := hfB.2.2.2
    have h2 : ((faceIv (Five.coeff [B])).2.2.2 : ℝ) ≤ 8800000 := by exact_mod_cast hbB
    have hQ : (Q : ℝ) = 1000000 := by norm_num [Q]
    rw [hQ] at h1; linarith
  have eA : 16 * (Φ (evalSym (Five.coeff [A]))).2.1 = -nx ∧
      16 * (Φ (evalSym (Five.coeff [A]))).2.2.1 = ny ∧
      16 * (Φ (evalSym (Five.coeff [A]))).2.2.2 = -nz := by
    simp only [faceSig, flipSig, Prod.mk.injEq] at hsA
    rcases hsA with ⟨⟨e1, e2, e3, e4⟩, ⟨e5, e6⟩, ⟨e7, e8, e9, e10⟩, _⟩
    dsimp only at hax hay haz hAx hAy hAz
    refine ⟨?_, ?_, ?_⟩
    · rw [show (rr (coords (Five.coeff [A])).1 (coords (Five.coeff [A])).2.2.1 : ℝ) =
        -(rr (coords (Five.coeff [a])).1 (coords (Five.coeff [a])).2.2.1 : ℝ) by exact_mod_cast e1,
        show (ii (coords (Five.coeff [A])).1 (coords (Five.coeff [A])).2.2.1 : ℝ) =
        -(ii (coords (Five.coeff [a])).1 (coords (Five.coeff [a])).2.2.1 : ℝ) by exact_mod_cast e2,
        show (rr (coords (Five.coeff [A])).2.1 (coords (Five.coeff [A])).2.2.2 : ℝ) =
        -(rr (coords (Five.coeff [a])).2.1 (coords (Five.coeff [a])).2.2.2 : ℝ) by exact_mod_cast e3,
        show (ii (coords (Five.coeff [A])).2.1 (coords (Five.coeff [A])).2.2.2 : ℝ) =
        -(ii (coords (Five.coeff [a])).2.1 (coords (Five.coeff [a])).2.2.2 : ℝ) by exact_mod_cast e4] at hAx
      linarith
    · rw [show (ii (coords (Five.coeff [A])).1 (coords (Five.coeff [A])).2.2.2 : ℝ) =
        (ii (coords (Five.coeff [a])).1 (coords (Five.coeff [a])).2.2.2 : ℝ) by exact_mod_cast e5,
        show ((rr (coords (Five.coeff [A])).2.1 (coords (Five.coeff [A])).2.2.1 +
          3 * ii (coords (Five.coeff [A])).2.1 (coords (Five.coeff [A])).2.2.1 : ℤ) : ℝ) =
        ((rr (coords (Five.coeff [a])).2.1 (coords (Five.coeff [a])).2.2.1 +
          3 * ii (coords (Five.coeff [a])).2.1 (coords (Five.coeff [a])).2.2.1 : ℤ) : ℝ) by exact_mod_cast e6] at hAy
      linarith
    · rw [show (rr (coords (Five.coeff [A])).1 (coords (Five.coeff [A])).2.1 : ℝ) =
        -(rr (coords (Five.coeff [a])).1 (coords (Five.coeff [a])).2.1 : ℝ) by exact_mod_cast e7,
        show (ii (coords (Five.coeff [A])).1 (coords (Five.coeff [A])).2.1 : ℝ) =
        -(ii (coords (Five.coeff [a])).1 (coords (Five.coeff [a])).2.1 : ℝ) by exact_mod_cast e8,
        show (rr (coords (Five.coeff [A])).2.2.1 (coords (Five.coeff [A])).2.2.2 : ℝ) =
        -(rr (coords (Five.coeff [a])).2.2.1 (coords (Five.coeff [a])).2.2.2 : ℝ) by exact_mod_cast e9,
        show (ii (coords (Five.coeff [A])).2.2.1 (coords (Five.coeff [A])).2.2.2 : ℝ) =
        -(ii (coords (Five.coeff [a])).2.2.1 (coords (Five.coeff [a])).2.2.2 : ℝ) by exact_mod_cast e10] at hAz
      linarith
  have eb : 16 * (Φ (evalSym (Five.coeff [b]))).2.1 = -nx ∧
      16 * (Φ (evalSym (Five.coeff [b]))).2.2.1 = -ny ∧
      16 * (Φ (evalSym (Five.coeff [b]))).2.2.2 = nz := by
    simp only [faceSig, flipSig, Prod.mk.injEq] at hsb
    rcases hsb with ⟨⟨e1, e2, e3, e4⟩, ⟨e5, e6⟩, ⟨e7, e8, e9, e10⟩, _⟩
    dsimp only at hax hay haz hbx' hby' hbz'
    refine ⟨?_, ?_, ?_⟩
    · rw [show (rr (coords (Five.coeff [b])).1 (coords (Five.coeff [b])).2.2.1 : ℝ) =
        -(rr (coords (Five.coeff [a])).1 (coords (Five.coeff [a])).2.2.1 : ℝ) by exact_mod_cast e1,
        show (ii (coords (Five.coeff [b])).1 (coords (Five.coeff [b])).2.2.1 : ℝ) =
        -(ii (coords (Five.coeff [a])).1 (coords (Five.coeff [a])).2.2.1 : ℝ) by exact_mod_cast e2,
        show (rr (coords (Five.coeff [b])).2.1 (coords (Five.coeff [b])).2.2.2 : ℝ) =
        -(rr (coords (Five.coeff [a])).2.1 (coords (Five.coeff [a])).2.2.2 : ℝ) by exact_mod_cast e3,
        show (ii (coords (Five.coeff [b])).2.1 (coords (Five.coeff [b])).2.2.2 : ℝ) =
        -(ii (coords (Five.coeff [a])).2.1 (coords (Five.coeff [a])).2.2.2 : ℝ) by exact_mod_cast e4] at hbx'
      linarith
    · rw [show (ii (coords (Five.coeff [b])).1 (coords (Five.coeff [b])).2.2.2 : ℝ) =
        -(ii (coords (Five.coeff [a])).1 (coords (Five.coeff [a])).2.2.2 : ℝ) by exact_mod_cast e5,
        show ((rr (coords (Five.coeff [b])).2.1 (coords (Five.coeff [b])).2.2.1 +
          3 * ii (coords (Five.coeff [b])).2.1 (coords (Five.coeff [b])).2.2.1 : ℤ) : ℝ) =
        -((rr (coords (Five.coeff [a])).2.1 (coords (Five.coeff [a])).2.2.1 +
          3 * ii (coords (Five.coeff [a])).2.1 (coords (Five.coeff [a])).2.2.1 : ℤ) : ℝ) by exact_mod_cast e6] at hby'
      linarith
    · rw [show (rr (coords (Five.coeff [b])).1 (coords (Five.coeff [b])).2.1 : ℝ) =
        (rr (coords (Five.coeff [a])).1 (coords (Five.coeff [a])).2.1 : ℝ) by exact_mod_cast e7,
        show (ii (coords (Five.coeff [b])).1 (coords (Five.coeff [b])).2.1 : ℝ) =
        (ii (coords (Five.coeff [a])).1 (coords (Five.coeff [a])).2.1 : ℝ) by exact_mod_cast e8,
        show (rr (coords (Five.coeff [b])).2.2.1 (coords (Five.coeff [b])).2.2.2 : ℝ) =
        (rr (coords (Five.coeff [a])).2.2.1 (coords (Five.coeff [a])).2.2.2 : ℝ) by exact_mod_cast e9,
        show (ii (coords (Five.coeff [b])).2.2.1 (coords (Five.coeff [b])).2.2.2 : ℝ) =
        (ii (coords (Five.coeff [a])).2.2.1 (coords (Five.coeff [a])).2.2.2 : ℝ) by exact_mod_cast e10] at hbz'
      linarith
  have eB : 16 * (Φ (evalSym (Five.coeff [B]))).2.1 = nx ∧
      16 * (Φ (evalSym (Five.coeff [B]))).2.2.1 = -ny ∧
      16 * (Φ (evalSym (Five.coeff [B]))).2.2.2 = -nz := by
    simp only [faceSig, flipSig, Prod.mk.injEq] at hsB
    rcases hsB with ⟨⟨e1, e2, e3, e4⟩, ⟨e5, e6⟩, ⟨e7, e8, e9, e10⟩, _⟩
    dsimp only at hax hay haz hBx hBy hBz
    refine ⟨?_, ?_, ?_⟩
    · rw [show (rr (coords (Five.coeff [B])).1 (coords (Five.coeff [B])).2.2.1 : ℝ) =
        (rr (coords (Five.coeff [a])).1 (coords (Five.coeff [a])).2.2.1 : ℝ) by exact_mod_cast e1,
        show (ii (coords (Five.coeff [B])).1 (coords (Five.coeff [B])).2.2.1 : ℝ) =
        (ii (coords (Five.coeff [a])).1 (coords (Five.coeff [a])).2.2.1 : ℝ) by exact_mod_cast e2,
        show (rr (coords (Five.coeff [B])).2.1 (coords (Five.coeff [B])).2.2.2 : ℝ) =
        (rr (coords (Five.coeff [a])).2.1 (coords (Five.coeff [a])).2.2.2 : ℝ) by exact_mod_cast e3,
        show (ii (coords (Five.coeff [B])).2.1 (coords (Five.coeff [B])).2.2.2 : ℝ) =
        (ii (coords (Five.coeff [a])).2.1 (coords (Five.coeff [a])).2.2.2 : ℝ) by exact_mod_cast e4] at hBx
      linarith
    · rw [show (ii (coords (Five.coeff [B])).1 (coords (Five.coeff [B])).2.2.2 : ℝ) =
        -(ii (coords (Five.coeff [a])).1 (coords (Five.coeff [a])).2.2.2 : ℝ) by exact_mod_cast e5,
        show ((rr (coords (Five.coeff [B])).2.1 (coords (Five.coeff [B])).2.2.1 +
          3 * ii (coords (Five.coeff [B])).2.1 (coords (Five.coeff [B])).2.2.1 : ℤ) : ℝ) =
        -((rr (coords (Five.coeff [a])).2.1 (coords (Five.coeff [a])).2.2.1 +
          3 * ii (coords (Five.coeff [a])).2.1 (coords (Five.coeff [a])).2.2.1 : ℤ) : ℝ) by exact_mod_cast e6] at hBy
      linarith
    · rw [show (rr (coords (Five.coeff [B])).1 (coords (Five.coeff [B])).2.1 : ℝ) =
        -(rr (coords (Five.coeff [a])).1 (coords (Five.coeff [a])).2.1 : ℝ) by exact_mod_cast e7,
        show (ii (coords (Five.coeff [B])).1 (coords (Five.coeff [B])).2.1 : ℝ) =
        -(ii (coords (Five.coeff [a])).1 (coords (Five.coeff [a])).2.1 : ℝ) by exact_mod_cast e8,
        show (rr (coords (Five.coeff [B])).2.2.1 (coords (Five.coeff [B])).2.2.2 : ℝ) =
        -(rr (coords (Five.coeff [a])).2.2.1 (coords (Five.coeff [a])).2.2.2 : ℝ) by exact_mod_cast e9,
        show (ii (coords (Five.coeff [B])).2.2.1 (coords (Five.coeff [B])).2.2.2 : ℝ) =
        -(ii (coords (Five.coeff [a])).2.2.1 (coords (Five.coeff [a])).2.2.2 : ℝ) by exact_mod_cast e10] at hBz
      linarith
  have h1 : nx * x + ny * y + nz * z ≤ 88 / 10 := by
    have : 4 * (4 * ((Φ (evalSym (Five.coeff [a]))).2.1 * x +
        (Φ (evalSym (Five.coeff [a]))).2.2.1 * y +
        (Φ (evalSym (Five.coeff [a]))).2.2.2 * z)) = nx * x + ny * y + nz * z := by
      dsimp [nx, ny, nz]; ring
    linarith only [ha, hb_ub, this]
  have h2 : -nx * x + ny * y - nz * z ≤ 88 / 10 := by
    have : 4 * (4 * ((Φ (evalSym (Five.coeff [A]))).2.1 * x +
        (Φ (evalSym (Five.coeff [A]))).2.2.1 * y +
        (Φ (evalSym (Five.coeff [A]))).2.2.2 * z)) = -nx * x + ny * y - nz * z := by
      linear_combination x * eA.1 + y * eA.2.1 + z * eA.2.2
    linarith only [hA, hbA_ub, this]
  have h3 : -nx * x - ny * y + nz * z ≤ 88 / 10 := by
    have : 4 * (4 * ((Φ (evalSym (Five.coeff [b]))).2.1 * x +
        (Φ (evalSym (Five.coeff [b]))).2.2.1 * y +
        (Φ (evalSym (Five.coeff [b]))).2.2.2 * z)) = -nx * x - ny * y + nz * z := by
      linear_combination x * eb.1 + y * eb.2.1 + z * eb.2.2
    linarith only [hb, hbb_ub, this]
  have h4 : nx * x - ny * y - nz * z ≤ 88 / 10 := by
    have : 4 * (4 * ((Φ (evalSym (Five.coeff [B]))).2.1 * x +
        (Φ (evalSym (Five.coeff [B]))).2.2.1 * y +
        (Φ (evalSym (Five.coeff [B]))).2.2.2 * z)) = nx * x - ny * y - nz * z := by
      linear_combination x * eB.1 + y * eB.2.1 + z * eB.2.2
    linarith only [hB, hbB_ub, this]
  have hx_hi : nx * x ≤ 88 / 10 := by linarith only [h1, h4]
  have hx_lo : -nx * x ≤ 88 / 10 := by linarith only [h2, h3]
  have hy_hi : ny * y ≤ 88 / 10 := by linarith only [h1, h2]
  have hy_lo : -ny * y ≤ 88 / 10 := by linarith only [h3, h4]
  have hz_hi : nz * z ≤ 88 / 10 := by linarith only [h1, h3]
  have hz_lo : -nz * z ≤ 88 / 10 := by linarith only [h2, h4]
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩
  · nlinarith only [hnx, hx_lo]
  · nlinarith only [hnx, hx_hi]
  · nlinarith only [hny, hy_lo]
  · nlinarith only [hny, hy_hi]
  · nlinarith only [hnz, hz_hi]
  · nlinarith only [hnz, hz_lo]

/-- Klein radius `< 81/100` for every point in the 22-face Dirichlet polyhedron. -/
theorem klein_radius {x y z : ℝ} (hp : InPoly x y z) :
    x ^ 2 + y ^ 2 + z ^ 2 < 6561 / 10000 := by
  have run_quad (x' y' z' : ℝ) (hp' : InPoly x' y' z') (hx : 0 ≤ x') (hy : 0 ≤ y') :
      x' ^ 2 + y' ^ 2 + z' ^ 2 < 6561 / 10000 := by
    obtain ⟨bx, by_, bz⟩ := inPoly_box hp'
    rw [abs_le] at bx by_ bz
    refine checkKD_sound kdCert kdCert_ok hp' ?_ ?_ ?_ ?_ ?_ ?_
    · norm_num [Bscale]; linarith
    · norm_num [Bscale]; linarith
    · norm_num [Bscale]; linarith
    · norm_num [Bscale]; linarith
    · norm_num [Bscale]; linarith
    · norm_num [Bscale]; linarith
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · exact run_quad x y z hp hx hy
  · have h := run_quad x (-y) (-z)
      (by simpa using inPoly_flip hp (Or.inr (Or.inr rfl))) hx (by linarith)
    linarith
  · have h := run_quad (-x) y (-z)
      (by simpa using inPoly_flip hp (Or.inl rfl)) (by linarith) hy
    linarith
  · have h := run_quad (-x) (-y) z
      (by simpa using inPoly_flip hp (Or.inr (Or.inl rfl))) (by linarith) (by linarith)
    linarith

/-- Dirichlet domain radius in hyperboloid coordinates: `X.1² < 10000 / 3439`. -/
theorem dirichlet_radius {X : HVec} (hx0 : 0 < X.1) (hx1 : lorentz X X = 1)
    (hD : ∀ w ∈ W22, X.1 ≤ lorentz X (Φ (ρSym (val r s w)))) :
    X.1 ^ 2 < 10000 / 3439 := by
  have hp : InPoly (X.2.1 / X.1) (X.2.2.1 / X.1) (X.2.2.2 / X.1) := by
    intro w hw
    have h := hD w hw
    simp only [lorentz] at h
    have hF : (Φ (ρSym (val r s w))).1 = F (ρSym (val r s w)) / 2 := rfl
    rw [hF] at h
    have hmul : X.1 * (4 * ((Φ (ρSym (val r s w))).2.1 * (X.2.1 / X.1) +
        (Φ (ρSym (val r s w))).2.2.1 * (X.2.2.1 / X.1) +
        (Φ (ρSym (val r s w))).2.2.2 * (X.2.2.2 / X.1))) ≤
        X.1 * (2 * F (ρSym (val r s w)) - 4) := by
      have hne : X.1 ≠ 0 := hx0.ne'
      have heq : X.1 * (4 * ((Φ (ρSym (val r s w))).2.1 * (X.2.1 / X.1) +
          (Φ (ρSym (val r s w))).2.2.1 * (X.2.2.1 / X.1) +
          (Φ (ρSym (val r s w))).2.2.2 * (X.2.2.2 / X.1))) =
          4 * (X.2.1 * (Φ (ρSym (val r s w))).2.1 +
            X.2.2.1 * (Φ (ρSym (val r s w))).2.2.1 +
            X.2.2.2 * (Φ (ρSym (val r s w))).2.2.2) := by
        field_simp [hne]
      rw [heq]; linarith
    exact le_of_mul_le_mul_left hmul hx0
  have hr := klein_radius hp
  have hsq : (X.2.1 / X.1) ^ 2 + (X.2.2.1 / X.1) ^ 2 + (X.2.2.2 / X.1) ^ 2 =
      1 - 1 / X.1 ^ 2 := by
    have hne : X.1 ≠ 0 := hx0.ne'
    simp only [lorentz] at hx1
    field_simp [hne]
    linarith
  rw [hsq] at hr
  have hx2_pos : 0 < X.1 ^ 2 := pow_pos hx0 2
  have h1 : 3439 / 10000 < 1 / X.1 ^ 2 := by linarith
  rw [lt_div_iff₀ hx2_pos] at h1
  linarith

/-! ## Dirichlet descent and certified completeness of `B₁₂` and `B₁₀` -/

theorem dirichlet_descent (g : Γ) (hF : 7 / 2 < F (ρSym g)) :
    ∃ w ∈ W22, F (ρSym (g * val r s w)) < F (ρSym g) := by
  let X := Φ (ρSym g⁻¹)
  have hFg : F (ρSym g⁻¹) = F (ρSym g) := by rw [ρSym_inv, F_adj]
  have hx0 : 0 < X.1 := by dsimp [X, Φ]; rw [hFg]; linarith
  have hx1 : lorentz X X = 1 := lorentz_self_Φ _ (ρSym_det _)
  have hbig : ¬ (X.1 ^ 2 < 10000 / 3439) := by
    have : (7 : ℝ) / 4 < X.1 := by dsimp [X, Φ]; rw [hFg]; linarith
    nlinarith
  have hnotD : ¬ (∀ w ∈ W22, X.1 ≤ lorentz X (Φ (ρSym (val r s w)))) := fun h =>
    hbig (dirichlet_radius hx0 hx1 h)
  push Not at hnotD
  obtain ⟨w, hw, hlt⟩ := hnotD
  refine ⟨w, hw, ?_⟩
  rw [lorentz_Φ] at hlt
  have heq : Character.mul (adj (ρSym (val r s w))) (ρSym g⁻¹) = ρSym (g * val r s w)⁻¹ := by
    rw [mul_inv_rev, ρSym_mul, ρSym_inv, ρSym_inv]
  rw [heq, ρSym_inv, F_adj] at hlt
  have hX1 : X.1 = F (ρSym g) / 2 := by dsimp [X, Φ]; rw [hFg]
  linarith

def ball10Coeffs : List (Five.Four ℤ) := ball10Words.map Five.coeff
def ball12Coeffs : List (Five.Four ℤ) := ball12Words.map Five.coeff

def stepWord (v : Five.Four ℤ) (w : Word) : Five.Four ℤ := w.foldl Five.step v

lemma stepWord_evalSym (v : Five.Four ℤ) (w : Word) :
    evalSym (stepWord v w) = Character.mul (evalSym v) (ρSym (val r s w)) := by
  induction w using List.reverseRecOn with
  | nil =>
    simp only [stepWord, List.foldl_nil, val, ev, ρSym_one]
    apply same <;> simp [idM, diag, Character.mul]
  | append_singleton u c ih =>
    have hsw : stepWord v (u ++ [c]) = Five.step (stepWord v u) c := by
      simp [stepWord]
    rw [hsw]
    have hnext := Character.next matASym matBSym basisSym (stepWord v u) c
    change evalSym (Five.step (stepWord v u) c) = _
    dsimp only [evalSym] at ih ⊢
    rw [hnext, ih, Character.assoc]
    congr 1
    rw [show val r s (u ++ [c]) = val r s u * val r s [c] from ev_cat _ _ _, ρSym_mul]
    congr 1
    cases c <;> simp [val, ev, letter, ρSym_gen_a, ρSym_gen_b, ρSym_inv, matLetter]

def insideScore (lim : ℤ) (v : Five.Four ℤ) : Bool :=
  let sc := score v
  let rem := lim - sc.1
  decide (0 ≤ rem ∧ 3 * sc.2 * sc.2 ≤ rem * rem)

lemma insideScore_iff (lim : ℤ) (v : Five.Four ℤ) :
    insideScore lim v = true ↔ 2 * F (evalSym v) ≤ (lim : ℝ) := by
  rw [F_evalSym]
  have hs2 : 0 ≤ (score v).2 := by
    unfold score; linarith [eNorm_nonneg (coords v).2.1, eNorm_nonneg (coords v).2.2.1]
  have hs2r : (0 : ℝ) ≤ (score v).2 := by exact_mod_cast hs2
  simp only [insideScore, decide_eq_true_eq]
  constructor
  · rintro ⟨hrem, hsq⟩
    have hremr : (0 : ℝ) ≤ (lim : ℝ) - ((score v).1 : ℝ) := by exact_mod_cast hrem
    have hsqr : (3 : ℝ) * ((score v).2 : ℝ) ^ 2 ≤ ((lim : ℝ) - ((score v).1 : ℝ)) ^ 2 := by
      have : ((3 * (score v).2 * (score v).2 : ℤ) : ℝ) ≤ (((lim - (score v).1) * (lim - (score v).1) : ℤ) : ℝ) := by
        exact_mod_cast hsq
      push_cast at this; nlinarith
    have hmul : ((score v).2 * Real.sqrt 3) ^ 2 ≤ ((lim : ℝ) - ((score v).1 : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith
    nlinarith [mul_nonneg hs2r (Real.sqrt_nonneg 3)]
  · intro hle
    have hremr : (0 : ℝ) ≤ (lim : ℝ) - ((score v).1 : ℝ) := by
      nlinarith [mul_nonneg hs2r (Real.sqrt_nonneg 3)]
    have hrem : 0 ≤ lim - (score v).1 := by
      have : ((0 : ℤ) : ℝ) ≤ ((lim - (score v).1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hsq : ((score v).2 * Real.sqrt 3) ^ 2 ≤ ((lim : ℝ) - ((score v).1 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hs2r (Real.sqrt_nonneg 3)) (by linarith) 2
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
    have hsqi : ((3 * (score v).2 * (score v).2 : ℤ) : ℝ) ≤
        (((lim - (score v).1) * (lim - (score v).1) : ℤ) : ℝ) := by
      push_cast; nlinarith
    exact ⟨hrem, by exact_mod_cast hsqi⟩

def checkBall12 : Bool :=
  -- 1) W22 is closed under inversion (up to Five.coeff)
  W22.all (fun w => W22.any (fun w' => decide (Five.coeff (back w) = Five.coeff w'))) &&
  -- 2) The 5 small elements are in ball12Coeffs
  [[], [a], [A], [b], [B]].all (fun w => ball12Coeffs.contains (Five.coeff w)) &&
  -- 3) Closed under W22 within F <= 12 (2F <= 24)
  ball12Coeffs.all (fun v =>
    W22.all (fun w =>
      let v' := stepWord v w
      !insideScore 24 v' || ball12Coeffs.contains v')) &&
  -- 4) Every v in ball12Coeffs with 2F <= 20 is in ball10Coeffs
  ball12Coeffs.all (fun v => !insideScore 20 v || ball10Coeffs.contains v) &&
  -- 5) Item 5 check: no element in ball12 has trace (-1, 0)
  ball12Coeffs.all (fun v => decide (Five.tr v ≠ (-1, 0))) &&
  -- 6) Item 7 check: every short-trace element in ball12 is in Partners.pairs
  ball12Coeffs.all (fun v =>
    if Five.tr v == (0, 1) || Five.tr v == (1, -1) then
      (Partners.pairs.map (fun p => Five.coeff p.1)).contains v
    else true)

private def checkBall12Row (v : Five.Four ℤ) : Bool :=
  W22.all (fun w => let v' := stepWord v w; !insideScore 24 v' || ball12Coeffs.contains v')

private def partnerCoeffs : List (Five.Four ℤ) :=
  Partners.pairs.map (fun p => Five.coeff p.1)

private def checkBall12Short (v : Five.Four ℤ) : Bool :=
  if Five.tr v == (0, 1) || Five.tr v == (1, -1) then partnerCoeffs.contains v else true

private lemma cb12_1 :
    W22.all (fun w => W22.any (fun w' => decide (Five.coeff (back w) = Five.coeff w'))) = true := by
  decide +kernel

private lemma cb12_2 :
    [[], [a], [A], [b], [B]].all (fun w => ball12Coeffs.contains (Five.coeff w)) = true := by
  decide +kernel

private lemma cb12_3_0 : (ball12Coeffs.take 10).all checkBall12Row = true := by decide +kernel
private lemma cb12_3_1 : ((ball12Coeffs.drop 10).take 10).all checkBall12Row = true := by decide +kernel
private lemma cb12_3_2 : ((ball12Coeffs.drop 20).take 10).all checkBall12Row = true := by decide +kernel
private lemma cb12_3_3 : ((ball12Coeffs.drop 30).take 10).all checkBall12Row = true := by decide +kernel
private lemma cb12_3_4 : ((ball12Coeffs.drop 40).take 10).all checkBall12Row = true := by decide +kernel
private lemma cb12_3_5 : ((ball12Coeffs.drop 50).take 10).all checkBall12Row = true := by decide +kernel
private lemma cb12_3_6 : ((ball12Coeffs.drop 60).take 10).all checkBall12Row = true := by decide +kernel
private lemma cb12_3_7 : ((ball12Coeffs.drop 70).take 10).all checkBall12Row = true := by decide +kernel
private lemma cb12_3_8 : ((ball12Coeffs.drop 80).take 10).all checkBall12Row = true := by decide +kernel
private lemma cb12_3_9 : ((ball12Coeffs.drop 90).take 7).all checkBall12Row = true := by decide +kernel
private lemma cb12_3_10 : (ball12Coeffs.drop 97).all checkBall12Row = true := by decide +kernel

private lemma cb12_3 : ball12Coeffs.all checkBall12Row = true := by
  refine all_split_dir checkBall12Row ball12Coeffs 10 cb12_3_0 ?_
  refine all_split_dir checkBall12Row (ball12Coeffs.drop 10) 10 cb12_3_1 ?_
  refine all_split_dir checkBall12Row (ball12Coeffs.drop 20) 10 cb12_3_2 ?_
  refine all_split_dir checkBall12Row (ball12Coeffs.drop 30) 10 cb12_3_3 ?_
  refine all_split_dir checkBall12Row (ball12Coeffs.drop 40) 10 cb12_3_4 ?_
  refine all_split_dir checkBall12Row (ball12Coeffs.drop 50) 10 cb12_3_5 ?_
  refine all_split_dir checkBall12Row (ball12Coeffs.drop 60) 10 cb12_3_6 ?_
  refine all_split_dir checkBall12Row (ball12Coeffs.drop 70) 10 cb12_3_7 ?_
  refine all_split_dir checkBall12Row (ball12Coeffs.drop 80) 10 cb12_3_8 ?_
  exact all_split_dir checkBall12Row (ball12Coeffs.drop 90) 7 cb12_3_9 cb12_3_10

private lemma cb12_4 :
    ball12Coeffs.all (fun v => !insideScore 20 v || ball10Coeffs.contains v) = true := by
  decide +kernel

private lemma cb12_5 :
    ball12Coeffs.all (fun v => decide (Five.tr v ≠ (-1, 0))) = true := by
  decide +kernel

private lemma cb12_6_0 : (ball12Coeffs.take 50).all checkBall12Short = true := by decide +kernel
private lemma cb12_6_1 : (ball12Coeffs.drop 50).all checkBall12Short = true := by decide +kernel

private lemma cb12_6 : ball12Coeffs.all checkBall12Short = true :=
  all_split_dir checkBall12Short ball12Coeffs 50 cb12_6_0 cb12_6_1

lemma checkBall12_ok : checkBall12 = true := by
  unfold checkBall12
  have hrow : (fun v => W22.all (fun w =>
      let v' := stepWord v w
      !insideScore 24 v' || ball12Coeffs.contains v')) = checkBall12Row := rfl
  have hshort : (fun v => if Five.tr v == (0, 1) || Five.tr v == (1, -1) then
      (Partners.pairs.map (fun p => Five.coeff p.1)).contains v else true) = checkBall12Short := rfl
  rw [hrow, hshort, cb12_1, cb12_2, cb12_3, cb12_4, cb12_5, cb12_6]
  rfl

/-- Complete certification of the 103-element ball `F_sym ≤ 12`. -/
theorem ball12_complete (g : Γ) (hF : F (ρSym g) ≤ 12) :
    ∃ w ∈ ball12Words, ρSym g = ρSym (val r s w) := by
  have hfin : {v : Five.Four ℤ | F (evalSym v) ≤ 12}.Finite := finite_sublevel 12
  let S : Finset (Five.Four ℤ) := hfin.toFinset
  have hrank : ∀ n : ℕ, ∀ g : Γ, F (ρSym g) ≤ 12 →
      (S.filter (fun v => F (evalSym v) < F (ρSym g))).card = n →
      ∃ v ∈ ball12Coeffs, ρSym g = evalSym v := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro g hFg hcard
      by_cases hsm : F (ρSym g) ≤ 7 / 2
      · have h5 : [[], [a], [A], [b], [B]].all (fun w => ball12Coeffs.contains (Five.coeff w)) = true := by
          have h := checkBall12_ok; unfold checkBall12 at h; simp only [Bool.and_eq_true] at h
          exact h.1.1.1.1.2
        have hmem (w : Word) (hw : w ∈ [[], [a], [A], [b], [B]]) : Five.coeff w ∈ ball12Coeffs :=
          List.contains_iff_mem.mp (List.all_eq_true.mp h5 w hw)
        rcases small_elements g hsm with h | h | h | h | h
        · exact ⟨Five.coeff [], hmem [] (by simp), by rw [h, ← ρSym_val_eq_eval []]; exact ρSym_one.symm⟩
        · exact ⟨Five.coeff [a], hmem [a] (by simp), by rw [h, ← ρSym_val_eq_eval [a]]; simp [val, ev, letter, ρSym_gen_a]⟩
        · exact ⟨Five.coeff [A], hmem [A] (by simp), by rw [h, ← ρSym_val_eq_eval [A]]; simp [val, ev, letter, ρSym_inv, ρSym_gen_a]⟩
        · exact ⟨Five.coeff [b], hmem [b] (by simp), by rw [h, ← ρSym_val_eq_eval [b]]; simp [val, ev, letter, ρSym_gen_b]⟩
        · exact ⟨Five.coeff [B], hmem [B] (by simp), by rw [h, ← ρSym_val_eq_eval [B]]; simp [val, ev, letter, ρSym_inv, ρSym_gen_b]⟩
      · obtain ⟨w, hw, hlt⟩ := dirichlet_descent g (lt_of_not_ge hsm)
        let g' := g * val r s w
        have hFg' : F (ρSym g') ≤ 12 := le_trans hlt.le hFg
        have hsub : S.filter (fun v => F (evalSym v) < F (ρSym g')) ⊂
            S.filter (fun v => F (evalSym v) < F (ρSym g)) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun v hv => ?_, ?_⟩
          · simp only [Finset.mem_filter] at hv ⊢
            exact ⟨hv.1, lt_trans hv.2 hlt⟩
          · intro heq
            obtain ⟨wg', hwg'⟩ := Five.represented g'
            have hvmem : Five.coeff wg' ∈ S.filter (fun v => F (evalSym v) < F (ρSym g)) := by
              rw [Finset.mem_filter, Set.Finite.mem_toFinset]
              change F (evalSym (Five.coeff wg')) ≤ 12 ∧ F (evalSym (Five.coeff wg')) < F (ρSym g)
              rw [← ρSym_val_eq_eval, hwg']
              exact ⟨hFg', hlt⟩
            rw [← heq, Finset.mem_filter, ← ρSym_val_eq_eval, hwg'] at hvmem
            exact lt_irrefl _ hvmem.2
        have hlt_card : (S.filter (fun v => F (evalSym v) < F (ρSym g'))).card < n := by
          rw [← hcard]; exact Finset.card_lt_card hsub
        obtain ⟨v, hv_mem, hv_eq⟩ := ih _ hlt_card g' hFg' rfl
        -- Find w' ∈ W22 with Five.coeff (back w) = Five.coeff w'
        have hWinv : W22.all (fun w => W22.any (fun w' => decide (Five.coeff (back w) = Five.coeff w'))) = true := by
          have h := checkBall12_ok; unfold checkBall12 at h; simp only [Bool.and_eq_true] at h
          exact h.1.1.1.1.1
        obtain ⟨w', hw', hcw'⟩ := List.any_eq_true.mp (List.all_eq_true.mp hWinv w hw)
        rw [decide_eq_true_eq] at hcw'
        have hρw' : ρSym (val r s w') = ρSym (val r s w)⁻¹ := by
          rw [ρSym_val_eq_eval, ← hcw', ← ρSym_val_eq_eval, val, ev_back]
        have hg_eq : ρSym g = evalSym (stepWord v w') := by
          rw [stepWord_evalSym, ← hv_eq, hρw', ← ρSym_mul]
          dsimp [g']; rw [mul_inv_cancel_right]
        have hclosed : ball12Coeffs.all (fun v => W22.all (fun w =>
            let v' := stepWord v w
            !insideScore 24 v' || ball12Coeffs.contains v')) = true := by
          have h := checkBall12_ok; unfold checkBall12 at h; simp only [Bool.and_eq_true] at h
          exact h.1.1.1.2
        have hc := List.all_eq_true.mp (List.all_eq_true.mp hclosed v hv_mem) w' hw'
        have hins : insideScore 24 (stepWord v w') = true := by
          rw [insideScore_iff, ← hg_eq]; push_cast; linarith
        simp only [hins, Bool.not_true, Bool.false_or, List.contains_iff_mem] at hc
        exact ⟨stepWord v w', hc, hg_eq⟩
  obtain ⟨v, hv, heq⟩ := hrank _ g hF rfl
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
  exact ⟨w, hw, heq.trans (ρSym_val_eq_eval w).symm⟩

/-- Complete certification of the 67-element ball `B₁₀` (`F_sym ≤ 10`). -/
theorem ball10_complete (g : Γ) (hF : F (ρSym g) ≤ 10) :
    ∃ w ∈ ball10Words, ρSym g = ρSym (val r s w) := by
  obtain ⟨w12, hw12, heq⟩ := ball12_complete g (by linarith)
  have h10 : ball12Coeffs.all (fun v => !insideScore 20 v || ball10Coeffs.contains v) = true := by
    have h := checkBall12_ok; unfold checkBall12 at h; simp only [Bool.and_eq_true] at h
    exact h.1.1.2
  have hc := List.all_eq_true.mp h10 (Five.coeff w12) (List.mem_map_of_mem hw12)
  have hins : insideScore 20 (Five.coeff w12) = true := by
    rw [insideScore_iff, ← ρSym_val_eq_eval, ← heq]; push_cast; linarith
  simp only [hins, Bool.not_true, Bool.false_or, List.contains_iff_mem] at hc
  obtain ⟨w10, hw10, hcw⟩ := List.mem_map.mp hc
  exact ⟨w10, hw10, by rw [heq, ρSym_val_eq_eval, ρSym_val_eq_eval, hcw]⟩

/-! ## Nearest orbit point in `ℍ³` (by discreteness) -/

/-- Every point `X ∈ ℍ³` can be translated by some `h ∈ Γ` into the Dirichlet domain `D`. -/
lemma exists_dirichlet_translate {X : HVec} (hx0 : 0 < X.1) (hx1 : lorentz X X = 1) :
    ∃ h : Γ, ∀ w ∈ W22, (actH (ρSym h⁻¹) X).1 ≤
      lorentz (actH (ρSym h⁻¹) X) (Φ (ρSym (val r s w))) := by
  classical
  -- Any g with lorentz X (Φ (ρSym g)) ≤ X.1 has F(ρSym g) ≤ 4 X.1² - 2 (by F_le_of_bisector)
  let M : ℝ := 4 * X.1 ^ 2 - 2
  have hfin := finite_sublevel M
  let S : Finset (Five.Four ℤ) :=
    hfin.toFinset.filter (fun v => ∃ g : Γ, ρSym g = evalSym v)
  have hne : S.Nonempty := by
    refine ⟨Five.coeff [], Finset.mem_filter.mpr ⟨?_, ⟨1, ?_⟩⟩⟩
    · rw [Set.Finite.mem_toFinset]
      change F (evalSym (Five.coeff [])) ≤ M
      rw [← ρSym_val_eq_eval []]
      change F (ρSym 1) ≤ M
      rw [ρSym_one]
      have hF1 : F idM = 2 := by simp [F, Boundary.sq, idM, diag]; norm_num
      have hx_ge : 1 ≤ X.1 ^ 2 := by
        rcases X with ⟨x0, x1, x2, x3⟩; simp only [lorentz] at hx1; nlinarith
      dsimp [M]; linarith
    · rw [← ρSym_val_eq_eval []]; rfl
  obtain ⟨v0, hv0, hmin⟩ := Finset.exists_min_image S (fun v => lorentz X (Φ (evalSym v))) hne
  obtain ⟨h, hh⟩ := (Finset.mem_filter.mp hv0).2
  refine ⟨h, fun w hw => ?_⟩
  rw [← lorentz_Φ_idM (actH (ρSym h⁻¹) X), ρSym_inv, lorentz_actH_adj (ρSym h) (ρSym_det h),
    lorentz_actH_adj (ρSym h) (ρSym_det h)]
  have h1 : Character.mul (ρSym h) idM = ρSym h := by
    apply same <;> simp [idM, diag, Character.mul]
  rw [h1, ← ρSym_mul]
  let g' := h * val r s w
  by_cases hle : lorentz X (Φ (ρSym g')) ≤ X.1
  · obtain ⟨wg', hwg'⟩ := Five.represented g'
    have hmem : Five.coeff wg' ∈ S := by
      rw [Finset.mem_filter, Set.Finite.mem_toFinset]
      refine ⟨?_, ⟨g', by rw [← hwg', ρSym_val_eq_eval]⟩⟩
      change F (evalSym (Five.coeff wg')) ≤ M
      rw [← ρSym_val_eq_eval, hwg']
      exact F_le_of_bisector hx0 hx1 (ρSym_det g') hle
    have := hmin (Five.coeff wg') hmem
    rw [← hh, ← ρSym_val_eq_eval, hwg'] at this
    exact this
  · have hle0 : lorentz X (Φ (ρSym h)) ≤ X.1 := by
      have h1mem : Five.coeff [] ∈ S := by
        rw [Finset.mem_filter, Set.Finite.mem_toFinset]
        refine ⟨?_, ⟨1, by rw [← ρSym_val_eq_eval []]; rfl⟩⟩
        change F (evalSym (Five.coeff [])) ≤ M
        rw [← ρSym_val_eq_eval []]; change F (ρSym 1) ≤ M
        rw [ρSym_one]
        have hF1 : F idM = 2 := by simp [F, Boundary.sq, idM, diag]; norm_num
        have hx_ge : 1 ≤ X.1 ^ 2 := by
          rcases X with ⟨x0, x1, x2, x3⟩; simp only [lorentz] at hx1; nlinarith
        dsimp [M]; linarith
      have := hmin (Five.coeff []) h1mem
      rw [← hh, ← ρSym_val_eq_eval []] at this
      change lorentz X (Φ (ρSym h)) ≤ lorentz X (Φ (ρSym 1)) at this
      rwa [ρSym_one, lorentz_Φ_idM] at this
    linarith

/-! ## Item 5: Unconditional proof of `Nine.NoThird` -/

theorem noThird : Nine.NoThird := by
  intro w htr
  let g := val r s w
  let M := ρSym g
  have htrM : tr M = -1 := by
    obtain ⟨P, hP, hconj⟩ := ρSym_conj_ρ
    have htr_eq : tr (ρSym g) = tr (Rep.ρ g) := by
      let δ := Character.det P
      let Pinv : Mat := ⟨P.d / δ, -P.b / δ, -P.c / δ, P.a / δ⟩
      have hPr : Character.mul P Pinv = idM := by
        have hd : δ ≠ 0 := hP
        apply same <;> dsimp [Pinv, Character.mul, idM, diag]
        · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_one_iff_eq hd]; dsimp [δ, Character.det]; ring
        · ring
        · ring
        · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_one_iff_eq hd]; dsimp [δ, Character.det]; ring
      have hid_r (X : Mat) : Character.mul X idM = X := by apply same <;> simp [idM, diag, Character.mul]
      calc tr (ρSym g) = tr (Character.mul (ρSym g) idM) := by rw [hid_r]
        _ = tr (Character.mul (ρSym g) (Character.mul P Pinv)) := by rw [hPr]
        _ = tr (Character.mul (Character.mul (ρSym g) P) Pinv) := by rw [Character.assoc]
        _ = tr (Character.mul (Character.mul P (Rep.ρ g)) Pinv) := by rw [hconj g]
        _ = tr (Character.mul (Rep.ρ g) (Character.mul Pinv P)) := by
              rw [Character.assoc, Character.cycle P, Character.assoc]
        _ = tr (Character.mul (Rep.ρ g) idM) := by
              have hPl : Character.mul Pinv P = idM := by
                have hd : δ ≠ 0 := hP
                apply same <;> dsimp [Pinv, Character.mul, idM, diag]
                · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hd]; dsimp [δ, Character.det]; ring
                · ring
                · ring
                · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hd]; dsimp [δ, Character.det]; ring
              rw [hPl]
        _ = tr (Rep.ρ g) := by rw [hid_r]
    rw [show M = ρSym g from rfl, htr_eq, show g = val r s w from rfl, ρ_trace w, htr]
    simp [Five.eval]
  -- M^3 = I by Cayley-Hamilton
  have hM3 : Character.mul M (Character.mul M M) = idM := by
    have hsq := Character.square M (ρSym_det g)
    rw [htrM] at hsq
    have h2 : Character.mul M M = lin M M (-1) (-1) 0 := hsq
    rw [h2]
    apply same
    all_goals
      simp only [Character.mul, lin, idM, diag, zero_mul, add_zero]
      have h2a := congrArg Mat.a h2; have h2b := congrArg Mat.b h2
      have h2c := congrArg Mat.c h2; have h2d := congrArg Mat.d h2
      simp only [Character.mul, lin, zero_mul, add_zero] at h2a h2b h2c h2d
      first
      | linear_combination -h2a
      | linear_combination -h2b
      | linear_combination -h2c
      | linear_combination -h2d
  -- Explicit fixed point Y = Φ(I) + Φ(M) + Φ(M²)
  let Y0 := Φ idM
  let Y1 := Φ M
  let Y2 := Φ (Character.mul M M)
  let Y : HVec := (Y0.1 + Y1.1 + Y2.1, Y0.2.1 + Y1.2.1 + Y2.2.1,
                   Y0.2.2.1 + Y1.2.2.1 + Y2.2.2.1, Y0.2.2.2 + Y1.2.2.2 + Y2.2.2.2)
  have hY0_1 : lorentz Y0 Y0 = 1 := lorentz_self_Φ idM (by simp [idM, diag, Character.det])
  have hY1_1 : lorentz Y1 Y1 = 1 := lorentz_self_Φ M (ρSym_det g)
  have hY2_1 : lorentz Y2 Y2 = 1 := lorentz_self_Φ _ (by rw [det_mul, ρSym_det, mul_one])
  have hY0_pos : 0 < Y0.1 := by rw [show Y0 = Φ idM from rfl, Φ_idM]; norm_num
  have hY1_pos : 0 < Y1.1 := by dsimp [Y1, Φ]; linarith [two_le_F_ρSym g]
  have hY2_pos : 0 < Y2.1 := by
    dsimp [Y2, Φ]; rw [← ρSym_mul]; linarith [two_le_F_ρSym (g * g)]
  have hYY : 9 ≤ lorentz Y Y := by
    have h01 := lorentz_ge_mul hY0_pos.le hY1_pos.le zero_le_one zero_le_one (by linarith) (by linarith)
    have h02 := lorentz_ge_mul hY0_pos.le hY2_pos.le zero_le_one zero_le_one (by linarith) (by linarith)
    have h12 := lorentz_ge_mul hY1_pos.le hY2_pos.le zero_le_one zero_le_one (by linarith) (by linarith)
    have hexp : lorentz Y Y = lorentz Y0 Y0 + lorentz Y1 Y1 + lorentz Y2 Y2 +
        2 * lorentz Y0 Y1 + 2 * lorentz Y0 Y2 + 2 * lorentz Y1 Y2 := by
      simp only [Y, lorentz]; ring
    linarith
  let rY := Real.sqrt (lorentz Y Y)
  have hrY_pos : 0 < rY := Real.sqrt_pos.mpr (by linarith)
  let X : HVec := (Y.1 / rY, Y.2.1 / rY, Y.2.2.1 / rY, Y.2.2.2 / rY)
  have hX0 : 0 < X.1 := div_pos (by dsimp [Y]; linarith) hrY_pos
  have hX1 : lorentz X X = 1 := by
    have heq : lorentz X X = lorentz Y Y / rY ^ 2 := by simp only [X, lorentz]; ring
    rw [heq, Real.sq_sqrt (by linarith), div_self (by linarith)]
  have hfix : actH M X = X := by
    have hfixY : actH M Y = Y := by
      have h1 : actH M Y0 = Y1 := by rw [actH_Φ]; congr 1; apply same <;> simp [idM, diag, Character.mul]
      have h2 : actH M Y1 = Y2 := actH_Φ M M
      have h3 : actH M Y2 = Y0 := by rw [actH_Φ, hM3]
      have hadd := actH_add M (Y0.1 + Y1.1, Y0.2.1 + Y1.2.1, Y0.2.2.1 + Y1.2.2.1, Y0.2.2.2 + Y1.2.2.2) Y2
      have hadd2 := actH_add M Y0 Y1
      change actH M (Y0.1 + Y1.1 + Y2.1, Y0.2.1 + Y1.2.1 + Y2.2.1,
        Y0.2.2.1 + Y1.2.2.1 + Y2.2.2.1, Y0.2.2.2 + Y1.2.2.2 + Y2.2.2.2) = Y
      rw [hadd, hadd2, h1, h2, h3]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp [Y] <;> ring
    have hsm := actH_smul M rY⁻¹ Y
    have hXeq : X = (rY⁻¹ * Y.1, rY⁻¹ * Y.2.1, rY⁻¹ * Y.2.2.1, rY⁻¹ * Y.2.2.2) := by
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp [X, div_eq_inv_mul]
    rw [hXeq, hsm, hfixY]
  -- Translate X into Dirichlet domain D
  obtain ⟨h, hD⟩ := exists_dirichlet_translate hX0 hX1
  let X' := actH (ρSym h⁻¹) X
  have hX'1 : lorentz X' X' = 1 := by
    dsimp [X']; rw [lorentz_actH _ (ρSym_det _), hX1]
  have hX'0 : 0 < X'.1 := by
    have hpos := lorentz_ge_mul hX0.le (by dsimp [Φ]; linarith [two_le_F_ρSym h] : 0 ≤ (Φ (ρSym h)).1)
      zero_le_one zero_le_one (by linarith) (by rw [lorentz_self_Φ _ (ρSym_det _)]; norm_num)
    have heq : X'.1 = lorentz X (Φ (ρSym h)) := by
      rw [← lorentz_Φ_idM X', show X' = actH (ρSym h⁻¹) X from rfl, ρSym_inv,
        lorentz_actH_adj (ρSym h) (ρSym_det h)]
      congr 2; apply same <;> simp [idM, diag, Character.mul]
    linarith
  have hrad : X'.1 ^ 2 < 10000 / 3439 := dirichlet_radius hX'0 hX'1 hD
  let g' := h⁻¹ * g * h
  have hfix' : actH (ρSym g') X' = X' := by
    dsimp [X', g']
    rw [ρSym_mul, ρSym_mul, actH_mul, actH_mul, ← actH_mul (ρSym h), ← ρSym_mul,
      mul_inv_cancel, ρSym_one, actH_idM, show ρSym g = M from rfl, hfix]
  have hbis : lorentz X' (Φ (ρSym g')) ≤ X'.1 := by
    have heq : lorentz X' (Φ (ρSym g')) = X'.1 := by
      calc lorentz X' (Φ (ρSym g'))
          = lorentz (actH (ρSym g') X') (actH (ρSym g') (Φ idM)) := by
              rw [hfix', actH_Φ]; congr 2; apply same <;> simp [idM, diag, Character.mul]
        _ = lorentz X' (Φ idM) := lorentz_actH _ (ρSym_det _) _ _
        _ = X'.1 := lorentz_Φ_idM X'
    exact heq.le
  have hFg' : F (ρSym g') ≤ 12 := by
    have hle := F_le_of_bisector hX'0 hX'1 (ρSym_det g') hbis
    linarith
  obtain ⟨w', hw', heq'⟩ := ball12_complete g' hFg'
  have htr' : Five.tr (Five.coeff w') = (-1, 0) := by
    have htr_g' : tr (ρSym g') = -1 := by
      dsimp [g']; rw [ρSym_mul, ρSym_mul, Character.cycle, ← Character.assoc,
        ← ρSym_mul, mul_inv_cancel, ρSym_one, Character.id_left]
      exact htrM
    rw [heq', ρSym_val_eq_eval] at htr_g'
    have hte := Character.trace_eval matASym matBSym basisSym (Five.coeff w')
    change tr (evalSym (Five.coeff w')) = Five.eval t (Five.tr (Five.coeff w')) at hte
    rw [htr_g'] at hte
    rcases htw : Five.tr (Five.coeff w') with ⟨u, v⟩
    rw [htw] at hte
    have hev : Five.eval t (u, v) = Five.eval t (-1, 0) := by rw [← hte]; simp [Five.eval]
    obtain ⟨rfl, rfl⟩ := eval_t_inj hev
    rfl
  have hno3 : ball12Coeffs.all (fun v => decide (Five.tr v ≠ (-1, 0))) = true := by
    have h := checkBall12_ok; unfold checkBall12 at h; simp only [Bool.and_eq_true] at h
    exact h.1.2
  have hne := of_decide_eq_true (List.all_eq_true.mp hno3 (Five.coeff w') (List.mem_map_of_mem hw'))
  exact hne htr'

/-! ## Item 7: Short-trace conjugacy into the 48 words of `Partners.pairs` -/

/-- Exact 10-line algebraic Frobenius norm of a conjugated diagonal matrix `Q diag(λ₁, λ₂) Q⁻¹`. -/
lemma F_conj_diag (Q : Mat) (hQ : Character.det Q = 1) (l1 l2 : ℂ) :
    F (Character.mul Q (Character.mul (diag l1 l2) (adj Q))) =
      normSq (l1 - l2) * ((normSq Q.a + normSq Q.c) * (normSq Q.b + normSq Q.d)) +
        (normSq (l1 + l2) - normSq (l1 - l2)) / 2 := by
  have hd : normSq (Q.a * Q.d - Q.b * Q.c) = 1 := by
    change normSq (Character.det Q) = 1; rw [hQ, map_one]
  rcases Q with ⟨⟨ar, ai⟩, ⟨br, bi⟩, ⟨cr, ci⟩, ⟨dr, di⟩⟩
  rcases l1 with ⟨l1r, l1i⟩
  rcases l2 with ⟨l2r, l2i⟩
  simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im] at hd
  simp only [F, Boundary.sq, Character.mul, diag, adj, normSq_apply,
    add_re, add_im, sub_re, sub_im, mul_re, mul_im, neg_re, neg_im,
    zero_mul, add_zero, zero_add]
  linear_combination (2 * l1r * l2r + 2 * l1i * l2i) * hd

/-- Every `SL₂(ℂ)` matrix with `tr M = τ`, `τ ∈ {t, 1 - t}` is diagonalizable by a `det Q = 1` matrix. -/
lemma exists_diag_short (M : Mat) (hdet : Character.det M = 1) (htr : tr M = t ∨ tr M = 1 - t) :
    ∃ Q : Mat, ∃ l1 l2 : ℂ, Character.det Q = 1 ∧ l1 + l2 = tr M ∧ l1 * l2 = 1 ∧
      M = Character.mul Q (Character.mul (diag l1 l2) (adj Q)) := by
  -- Pick l1, l2 according to tr M = t or tr M = 1 - t
  have hex : ∃ l1 l2 : ℂ, l1 + l2 = tr M ∧ l1 * l2 = 1 ∧ l1 ≠ l2 := by
    rcases htr with h | h
    · exact ⟨l, μ, by rw [h, l_add_μ], l_mul_μ, l_ne_μ⟩
    · refine ⟨starRingEnd ℂ l, starRingEnd ℂ μ, ?_, ?_, ?_⟩
      · rw [← map_add, l_add_μ, h]; apply Complex.ext <;> (simp [Rep.t]; try ring)
      · rw [← map_mul, l_mul_μ, map_one]
      · intro heq; exact l_ne_μ ((starRingEnd ℂ).injective heq)
  obtain ⟨l1, l2, hsum, hprod, hne⟩ := hex
  have hl1_sq : l1 ^ 2 = tr M * l1 - 1 := by linear_combination l1 * hsum - hprod
  have hl2_sq : l2 ^ 2 = tr M * l2 - 1 := by linear_combination l2 * hsum - hprod
  -- Build a det ≠ 0 diagonalizer P first, then divide columns by √(det P)
  have hexP : ∃ P : Mat, Character.det P ≠ 0 ∧
      Character.mul M P = Character.mul P (diag l1 l2) := by
    by_cases hb : M.b ≠ 0
    · refine ⟨⟨M.b, M.b, l1 - M.a, l2 - M.a⟩, ?_, ?_⟩
      · have : Character.det ⟨M.b, M.b, l1 - M.a, l2 - M.a⟩ = M.b * (l2 - l1) := by
          simp [Character.det]; ring
        rw [this]; exact mul_ne_zero hb (sub_ne_zero.mpr hne.symm)
      · apply same <;> simp only [Character.mul, diag, mul_zero, add_zero, zero_add]
        · ring
        · ring
        · unfold tr at hl1_sq; simp only [Character.det] at hdet
          linear_combination -hdet - hl1_sq
        · unfold tr at hl2_sq; simp only [Character.det] at hdet
          linear_combination -hdet - hl2_sq
    · push Not at hb
      -- M is lower triangular, so M.a * M.d = 1 and M.a + M.d = l1 + l2 => {M.a, M.d} = {l1, l2}
      have had : (M.a - l1) * (M.a - l2) = 0 := by
        unfold tr at hsum; simp only [Character.det, hb, zero_mul, sub_zero] at hdet
        linear_combination M.a * hsum.symm - hdet + hprod
      rcases mul_eq_zero.mp had with ha1 | ha2
      · have hMa : M.a = l1 := sub_eq_zero.mp ha1
        have hMd : M.d = l2 := by unfold tr at hsum; linear_combination hsum.symm - hMa
        refine ⟨⟨l1 - l2, 0, M.c, 1⟩, ?_, ?_⟩
        · simp only [Character.det, mul_one, zero_mul, sub_zero]; exact sub_ne_zero.mpr hne
        · apply same <;> simp only [Character.mul, diag, hb, hMa, hMd] <;> ring
      · have hMa : M.a = l2 := sub_eq_zero.mp ha2
        have hMd : M.d = l1 := by unfold tr at hsum; linear_combination hsum.symm - hMa
        refine ⟨⟨0, l2 - l1, 1, M.c⟩, ?_, ?_⟩
        · simp only [Character.det, mul_one, zero_mul, zero_sub, neg_ne_zero]
          exact sub_ne_zero.mpr hne.symm
        · apply same <;> simp only [Character.mul, diag, hb, hMa, hMd] <;> ring
  obtain ⟨P, hPdet, hMP⟩ := hexP
  -- Scale P by s with s² = (det P)⁻¹ (using polar square root in ℂ)
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = (Character.det P)⁻¹ := by
    let z := (Character.det P)⁻¹
    let r := ‖z‖
    by_cases hre : 0 ≤ z.re
    · let u := Real.sqrt ((r + z.re) / 2)
      let v := if 0 ≤ z.im then Real.sqrt ((r - z.re) / 2) else -Real.sqrt ((r - z.re) / 2)
      have hr : z.re ^ 2 + z.im ^ 2 = r ^ 2 := by rw [Complex.sq_norm, normSq_apply]; ring
      have hge : |z.re| ≤ r := abs_re_le_norm z
      have hge1 : 0 ≤ (r + z.re) / 2 := by linarith [le_abs_self z.re]
      have hge2 : 0 ≤ (r - z.re) / 2 := by linarith [(abs_le.mp hge).2]
      refine ⟨⟨u, v⟩, ?_⟩
      apply Complex.ext
      · simp only [_root_.sq, mul_re]
        have hu2 : u ^ 2 = (r + z.re) / 2 := Real.sq_sqrt hge1
        have hv2 : v ^ 2 = (r - z.re) / 2 := by
          dsimp [v]; split_ifs
          · exact Real.sq_sqrt hge2
          · rw [neg_sq, Real.sq_sqrt hge2]
        nlinarith
      · simp only [_root_.sq, mul_im]
        have huv : (u * Real.sqrt ((r - z.re) / 2)) ^ 2 = (z.im / 2) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hge1, Real.sq_sqrt hge2]; nlinarith
        have hnn : 0 ≤ u * Real.sqrt ((r - z.re) / 2) := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        dsimp [v]; split_ifs with him
        · nlinarith
        · nlinarith
    · let v := Real.sqrt ((r - z.re) / 2)
      let u := if 0 ≤ z.im then Real.sqrt ((r + z.re) / 2) else -Real.sqrt ((r + z.re) / 2)
      have hr : z.re ^ 2 + z.im ^ 2 = r ^ 2 := by rw [Complex.sq_norm, normSq_apply]; ring
      have hge : |z.re| ≤ r := abs_re_le_norm z
      have hge1 : 0 ≤ (r + z.re) / 2 := by linarith [(abs_le.mp hge).1]
      have hge2 : 0 ≤ (r - z.re) / 2 := by linarith [(abs_le.mp hge).2]
      refine ⟨⟨u, v⟩, ?_⟩
      apply Complex.ext
      · simp only [_root_.sq, mul_re]
        have hu2 : u ^ 2 = (r + z.re) / 2 := by
          dsimp [u]; split_ifs
          · exact Real.sq_sqrt hge1
          · rw [neg_sq, Real.sq_sqrt hge1]
        have hv2 : v ^ 2 = (r - z.re) / 2 := Real.sq_sqrt hge2
        nlinarith
      · simp only [_root_.sq, mul_im]
        have huv : (Real.sqrt ((r + z.re) / 2) * v) ^ 2 = (z.im / 2) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hge1, Real.sq_sqrt hge2]; nlinarith
        have hnn : 0 ≤ Real.sqrt ((r + z.re) / 2) * v := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        dsimp [u]; split_ifs with him
        · nlinarith
        · nlinarith
  let Q : Mat := ⟨s * P.a, s * P.b, s * P.c, s * P.d⟩
  have hQdet : Character.det Q = 1 := by
    have h1 : Character.det Q = s ^ 2 * Character.det P := by dsimp [Q, Character.det]; ring
    rw [h1, hs, inv_mul_cancel₀ hPdet]
  have hMQ : Character.mul M Q = Character.mul Q (diag l1 l2) := by
    have ha := congrArg Mat.a hMP; have hb := congrArg Mat.b hMP
    have hc := congrArg Mat.c hMP; have hd := congrArg Mat.d hMP
    apply same <;> dsimp [Q, Character.mul, diag] at ha hb hc hd ⊢
    · linear_combination s * ha
    · linear_combination s * hb
    · linear_combination s * hc
    · linear_combination s * hd
  have hQinv : Character.mul Q (adj Q) = idM := by
    simp only [Character.det] at hQdet
    apply same <;> simp only [Character.mul, adj, idM, diag]
    · linear_combination hQdet
    · ring
    · ring
    · linear_combination hQdet
  refine ⟨Q, l1, l2, hQdet, hsum, hprod, ?_⟩
  have hid_r (X : Mat) : Character.mul X idM = X := by apply same <;> simp [idM, diag, Character.mul]
  calc M = Character.mul M idM := (hid_r M).symm
    _ = Character.mul M (Character.mul Q (adj Q)) := by rw [hQinv]
    _ = Character.mul (Character.mul M Q) (adj Q) := (Character.assoc ..).symm
    _ = Character.mul (Character.mul Q (diag l1 l2)) (adj Q) := by rw [hMQ]
    _ = Character.mul Q (Character.mul (diag l1 l2) (adj Q)) := Character.assoc ..

/-- Item 7 (in `ρSym`): every short-trace element of `Γ` is conjugate in `Γ` to one of the
48 explicit words in `Partners.pairs` (modulo `ρSym`). -/
theorem short_conj_sym (g : Γ) (hshort : tr (Rep.ρ g) = t ∨ tr (Rep.ρ g) = 1 - t) :
    ∃ h : Γ, ∃ w ∈ Partners.pairs.map Prod.fst, ρSym (h⁻¹ * g * h) = ρSym (val r s w) := by
  -- First transport trace equality to ρSym g
  have htr_sym : tr (ρSym g) = t ∨ tr (ρSym g) = 1 - t := by
    obtain ⟨P, hP, hconj⟩ := ρSym_conj_ρ
    have htr_eq : tr (ρSym g) = tr (Rep.ρ g) := by
      let δ := Character.det P
      let Pinv : Mat := ⟨P.d / δ, -P.b / δ, -P.c / δ, P.a / δ⟩
      have hPr : Character.mul P Pinv = idM := by
        have hd : δ ≠ 0 := hP
        apply same <;> dsimp [Pinv, Character.mul, idM, diag]
        · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_one_iff_eq hd]; dsimp [δ, Character.det]; ring
        · ring
        · ring
        · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_one_iff_eq hd]; dsimp [δ, Character.det]; ring
      have hPl : Character.mul Pinv P = idM := by
        have hd : δ ≠ 0 := hP
        apply same <;> dsimp [Pinv, Character.mul, idM, diag]
        · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hd]; dsimp [δ, Character.det]; ring
        · ring
        · ring
        · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hd]; dsimp [δ, Character.det]; ring
      have hid_r (X : Mat) : Character.mul X idM = X := by apply same <;> simp [idM, diag, Character.mul]
      calc tr (ρSym g) = tr (Character.mul (ρSym g) (Character.mul P Pinv)) := by rw [hPr, hid_r]
        _ = tr (Character.mul (Character.mul (ρSym g) P) Pinv) := by rw [Character.assoc]
        _ = tr (Character.mul (Character.mul P (Rep.ρ g)) Pinv) := by rw [hconj g]
        _ = tr (Character.mul (Rep.ρ g) (Character.mul Pinv P)) := by rw [Character.assoc, Character.cycle P, Character.assoc]
        _ = tr (Rep.ρ g) := by rw [hPl, hid_r]
    rwa [htr_eq]
  obtain ⟨Q, l1, l2, hQdet, hsum, hprod, hM⟩ := exists_diag_short (ρSym g) (ρSym_det g) htr_sym
  let X := Φ Q
  have hX1 : lorentz X X = 1 := lorentz_self_Φ Q hQdet
  have hX0 : 0 < X.1 := by
    have hF : 2 ≤ F Q := by
      have hle : ‖Q.a * Q.d - Q.b * Q.c‖ ≤ ‖Q.a‖ * ‖Q.d‖ + ‖Q.b‖ * ‖Q.c‖ :=
        (norm_sub_le _ _).trans (by rw [norm_mul, norm_mul])
      rw [show Q.a * Q.d - Q.b * Q.c = 1 from hQdet, norm_one] at hle
      have hFq : F Q = ‖Q.a‖ ^ 2 + ‖Q.b‖ ^ 2 + ‖Q.c‖ ^ 2 + ‖Q.d‖ ^ 2 := by
        simp only [F, Boundary.sq, Complex.sq_norm]; ring
      nlinarith [sq_nonneg (‖Q.a‖ - ‖Q.d‖), sq_nonneg (‖Q.b‖ - ‖Q.c‖)]
    dsimp [X, Φ]; linarith
  obtain ⟨h, hD⟩ := exists_dirichlet_translate hX0 hX1
  let Q' := Character.mul (ρSym h⁻¹) Q
  have hQ'det : Character.det Q' = 1 := by rw [det_mul, ρSym_det, hQdet, one_mul]
  have hX'eq : actH (ρSym h⁻¹) X = Φ Q' := actH_Φ (ρSym h⁻¹) Q
  have hX'1 : lorentz (Φ Q') (Φ Q') = 1 := lorentz_self_Φ Q' hQ'det
  have hX'0 : 0 < (Φ Q').1 := by
    have hF : 2 ≤ F Q' := by
      have hle : ‖Q'.a * Q'.d - Q'.b * Q'.c‖ ≤ ‖Q'.a‖ * ‖Q'.d‖ + ‖Q'.b‖ * ‖Q'.c‖ :=
        (norm_sub_le _ _).trans (by rw [norm_mul, norm_mul])
      rw [show Q'.a * Q'.d - Q'.b * Q'.c = 1 from hQ'det, norm_one] at hle
      have hFq : F Q' = ‖Q'.a‖ ^ 2 + ‖Q'.b‖ ^ 2 + ‖Q'.c‖ ^ 2 + ‖Q'.d‖ ^ 2 := by
        simp only [F, Boundary.sq, Complex.sq_norm]; ring
      nlinarith [sq_nonneg (‖Q'.a‖ - ‖Q'.d‖), sq_nonneg (‖Q'.b‖ - ‖Q'.c‖)]
    dsimp [Φ]; linarith
  rw [hX'eq] at hD
  have hrad : (Φ Q').1 ^ 2 < 10000 / 3439 := dirichlet_radius hX'0 hX'1 hD
  let g' := h⁻¹ * g * h
  have hM' : ρSym g' = Character.mul Q' (Character.mul (diag l1 l2) (adj Q')) := by
    have hadj_mul (A B : Mat) : adj (Character.mul A B) = Character.mul (adj B) (adj A) := by
      apply same <;> simp [adj, Character.mul] <;> ring
    have hadj_inv : adj (ρSym h⁻¹) = ρSym h := by
      rw [ρSym_inv]; apply same <;> simp [adj]
    dsimp [g', Q']
    calc ρSym (h⁻¹ * g * h)
        = Character.mul (Character.mul (ρSym h⁻¹) (ρSym g)) (ρSym h) := by rw [ρSym_mul, ρSym_mul]
      _ = Character.mul (Character.mul (ρSym h⁻¹) (Character.mul Q (Character.mul (diag l1 l2) (adj Q)))) (ρSym h) := by
            rw [hM]
      _ = Character.mul (Character.mul (ρSym h⁻¹) Q)
            (Character.mul (diag l1 l2) (Character.mul (adj Q) (ρSym h))) := by
            simp only [Character.assoc]
      _ = Character.mul (Character.mul (ρSym h⁻¹) Q)
            (Character.mul (diag l1 l2) (adj (Character.mul (ρSym h⁻¹) Q))) := by
            rw [hadj_mul, hadj_inv]
  have hF' := F_conj_diag Q' hQ'det l1 l2
  rw [← hM'] at hF'
  -- Bound normSq (l1 + l2) = 1 and normSq (l1 - l2) = √21 < 4.583!
  have hsum_nsq : normSq (l1 + l2) = 1 := by
    rw [hsum]
    rcases htr_sym with h1 | h1 <;> rw [h1]
    · simp [normSq_apply, Rep.t]; have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num); linarith
    · simp [normSq_apply, Rep.t]; have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num); linarith
  have hdiff_nsq : normSq (l1 - l2) = Real.sqrt 21 := by
    have hsq : (l1 - l2) ^ 2 = tr (ρSym g) ^ 2 - 4 := by
      linear_combination (l1 + l2 + tr (ρSym g)) * hsum - 4 * hprod
    have hns : normSq ((l1 - l2) ^ 2) = 21 := by
      rw [hsq]
      rcases htr_sym with h1 | h1 <;> rw [h1]
      · rw [t_sq]; simp [normSq_apply, Rep.t]
        have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num); linarith
      · have h1t : (1 - t) ^ 2 - 4 = -t - 4 := by linear_combination t_sq
        rw [h1t]; simp [normSq_apply, Rep.t]
        have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num); linarith
    rw [map_pow] at hns
    have hnn : 0 ≤ normSq (l1 - l2) := normSq_nonneg _
    rw [← Real.sqrt_sq hnn, hns]
  have hamgm : (normSq Q'.a + normSq Q'.c) * (normSq Q'.b + normSq Q'.d) ≤ (Φ Q').1 ^ 2 := by
    have hsumQ : (normSq Q'.a + normSq Q'.c) + (normSq Q'.b + normSq Q'.d) = 2 * (Φ Q').1 := by
      dsimp [Φ, F, Boundary.sq]; ring
    nlinarith [sq_nonneg ((normSq Q'.a + normSq Q'.c) - (normSq Q'.b + normSq Q'.d))]
  have h21 : Real.sqrt 21 < 4583 / 1000 := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 4583 / 1000 by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hFg' : F (ρSym g') ≤ 12 := by
    rw [hF', hsum_nsq, hdiff_nsq]
    have h1le : 1 ≤ (Φ Q').1 ^ 2 := by
      rcases hq : Φ Q' with ⟨x0, x1, x2, x3⟩
      rw [hq] at hX'1; simp only [lorentz] at hX'1; nlinarith
    nlinarith [Real.sqrt_nonneg 21, hamgm, hrad, h21, h1le]
  obtain ⟨w12, hw12, heq12⟩ := ball12_complete g' hFg'
  -- Check Five.tr (Five.coeff w12) ∈ {(0, 1), (1, -1)}
  have htr12 : Five.tr (Five.coeff w12) = (0, 1) ∨ Five.tr (Five.coeff w12) = (1, -1) := by
    have htr_g' : tr (ρSym g') = tr (ρSym g) := by
      dsimp [g']; rw [ρSym_mul, ρSym_mul, Character.cycle, ← Character.assoc,
        ← ρSym_mul, mul_inv_cancel, ρSym_one, Character.id_left]
    rw [heq12, ρSym_val_eq_eval] at htr_g'
    have hte := Character.trace_eval matASym matBSym basisSym (Five.coeff w12)
    change tr (evalSym (Five.coeff w12)) = Five.eval t (Five.tr (Five.coeff w12)) at hte
    rw [htr_g'] at hte
    rcases htw : Five.tr (Five.coeff w12) with ⟨u, v⟩
    rw [htw] at hte
    rcases htr_sym with h1 | h1
    · left
      rw [h1] at hte
      have hev : Five.eval t (u, v) = Five.eval t (0, 1) := by rw [← hte]; simp [Five.eval]
      obtain ⟨rfl, rfl⟩ := eval_t_inj hev; rfl
    · right
      rw [h1] at hte
      have hev : Five.eval t (u, v) = Five.eval t (1, -1) := by rw [← hte]; simp [Five.eval]; ring
      obtain ⟨rfl, rfl⟩ := eval_t_inj hev; rfl
  have hpart : ball12Coeffs.all (fun v =>
      if Five.tr v == (0, 1) || Five.tr v == (1, -1) then
        (Partners.pairs.map (fun p => Five.coeff p.1)).contains v
      else true) = true := by
    have h := checkBall12_ok; unfold checkBall12 at h; simp only [Bool.and_eq_true] at h
    exact h.2
  have hc := List.all_eq_true.mp hpart (Five.coeff w12) (List.mem_map_of_mem hw12)
  have hcond : (Five.tr (Five.coeff w12) == (0, 1) || Five.tr (Five.coeff w12) == (1, -1)) = true := by
    rcases htr12 with h1 | h1 <;> simp [h1]
  simp only [hcond, ↓reduceIte, List.contains_iff_mem] at hc
  obtain ⟨⟨wp, up⟩, hmemp, hcw⟩ := List.mem_map.mp hc
  exact ⟨h, wp, List.mem_map.mpr ⟨(wp, up), hmemp, rfl⟩, by
    rw [heq12, ρSym_val_eq_eval, ρSym_val_eq_eval, hcw]⟩

end M036.Dirichlet
end
