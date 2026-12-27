module
public import Order.Hyperbolic3.M036.Algebra
public import Order.Hyperbolic3.M036.Words

/-!
# Explicit `SL₂(ℂ)` representation for `m036(-3, 2)`

Discharges the pure-algebraic inputs of `Boundary.Model` and `Boundary.Geometry`:
1. Explicit diagonal-frame representation `ρ : Γ → Mat` with `mul`, `one`, `unit`, `t`, `re`, `im`.
2. Trace recurrence law `trace` via `Character.traceLaw`.
3. Unconditional absence of `-I` (`ρ_sq_eq_one`) and conditional `free` from `inj`.
4. Diagonal generator eigenvalue bounds `1539/1000 < ‖l‖ < 1540/1000`, `l * μ = 1`, `ρ a = diag l μ`.
-/

@[expose] public section
noncomputable section
namespace M036.Rep

open Complex Proof Proof.L Witness.M44 Boundary Character

/-! ## Algebraic constants in `ℂ` -/

/-- The Eisenstein root `t = (1 + i√3) / 2`. -/
def t : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩

lemma t_re : 2 * t.re = 1 := by simp [t]

lemma t_im : 4 * (t.im * t.im) = 3 := by
  simp only [t]
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  linarith

lemma t_sq : t ^ 2 = t - 1 := by
  apply Complex.ext
  · simp only [t, _root_.sq, mul_re, sub_re, one_re]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    linarith
  · simp only [t, _root_.sq, mul_im, sub_im, one_im]
    ring

/-- Real part of `√(t² - 4)`. -/
def pRe : ℝ := Real.sqrt ((Real.sqrt 21 - 9 / 2) / 2)

/-- Imaginary part of `√(t² - 4)`. -/
def pIm : ℝ := Real.sqrt ((Real.sqrt 21 + 9 / 2) / 2)

private lemma sqrt21_gt_nine_halves : (9 : ℝ) / 2 < Real.sqrt 21 := by
  have h : (9 / 2 : ℝ) ^ 2 < 21 := by norm_num
  have h1 : (9 / 2 : ℝ) = Real.sqrt ((9 / 2) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
  rw [h1]
  exact Real.sqrt_lt_sqrt (by norm_num) h

lemma pRe_sq : pRe ^ 2 = (Real.sqrt 21 - 9 / 2) / 2 := by
  unfold pRe
  exact Real.sq_sqrt (by linarith [sqrt21_gt_nine_halves])

lemma pIm_sq : pIm ^ 2 = (Real.sqrt 21 + 9 / 2) / 2 := by
  unfold pIm
  exact Real.sq_sqrt (by linarith [Real.sqrt_nonneg 21])

lemma pRe_mul_pIm : pRe * pIm = Real.sqrt 3 / 4 := by
  unfold pRe pIm
  rw [← Real.sqrt_mul (by linarith [sqrt21_gt_nine_halves])]
  have h : ((Real.sqrt 21 - 9 / 2) / 2) * ((Real.sqrt 21 + 9 / 2) / 2) = 3 / 16 := by
    have h21 : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
    nlinarith
  rw [h, Real.sqrt_div (by norm_num), show Real.sqrt 16 = 4 by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

/-- Explicit square root `w₀ = √(t² - 4)`. -/
def w0 : ℂ := ⟨pRe, pIm⟩

lemma w0_sq : w0 ^ 2 = t ^ 2 - 4 := by
  rw [t_sq]
  apply Complex.ext
  · simp only [w0, _root_.sq, mul_re, sub_re, t, one_re, re_ofNat]
    linarith [pRe_sq, pIm_sq]
  · simp only [w0, _root_.sq, mul_im, sub_im, t, one_im, im_ofNat]
    linarith [pRe_mul_pIm]

lemma w0_ne_zero : w0 ≠ 0 := by
  intro h
  have him : w0.im = 0 := congrArg Complex.im h
  have hpos : 0 < pIm := Real.sqrt_pos.mpr (by linarith [Real.sqrt_nonneg 21])
  exact hpos.ne' him

/-- Larger eigenvalue `λ = (t + √(t² - 4)) / 2`. -/
def l : ℂ := (t + w0) / 2

/-- Smaller eigenvalue `μ = (t - √(t² - 4)) / 2`. -/
def μ : ℂ := (t - w0) / 2

lemma l_add_μ : l + μ = t := by simp only [l, μ]; ring
lemma l_sub_μ : l - μ = w0 := by simp only [l, μ]; ring
lemma l_ne_μ : l ≠ μ := sub_ne_zero.mp (l_sub_μ ▸ w0_ne_zero)

lemma l_mul_μ : l * μ = 1 := by
  have h : l * μ = (t ^ 2 - w0 ^ 2) / 4 := by simp only [l, μ]; ring
  rw [h, w0_sq]
  ring

/-! ## Eigenvalue modulus bounds (Item 6) -/

private lemma sqrt3_bounds : (1732 : ℝ) / 1000 < Real.sqrt 3 ∧ Real.sqrt 3 < 1733 / 1000 := by
  constructor
  · rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 1732 / 1000 by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 1733 / 1000 by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt21_bounds :
    (45825 : ℝ) / 10000 < Real.sqrt 21 ∧ Real.sqrt 21 < 45826 / 10000 := by
  constructor
  · rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 45825 / 10000 by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 45826 / 10000 by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma pRe_bounds : (203 : ℝ) / 1000 < pRe ∧ pRe < 204 / 1000 := by
  obtain ⟨hlo, hhi⟩ := sqrt21_bounds
  have hnn : 0 ≤ pRe := Real.sqrt_nonneg _
  constructor <;> nlinarith [pRe_sq]

private lemma pIm_bounds : (2131 : ℝ) / 1000 < pIm ∧ pIm < 2132 / 1000 := by
  obtain ⟨hlo, hhi⟩ := sqrt21_bounds
  have hnn : 0 ≤ pIm := Real.sqrt_nonneg _
  constructor <;> nlinarith [pIm_sq]

lemma normSq_l : normSq l = (1 + Real.sqrt 21 + pRe + Real.sqrt 3 * pIm) / 4 := by
  have hre : l.re = (1 / 2 + pRe) / 2 := by simp [l, t, w0]
  have him : l.im = (Real.sqrt 3 / 2 + pIm) / 2 := by simp [l, t, w0]
  rw [normSq_apply, hre, him]
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  nlinarith [pRe_sq, pIm_sq]

lemma l_norm_big : (1539 : ℝ) / 1000 < ‖l‖ := by
  obtain ⟨s3l, _⟩ := sqrt3_bounds
  obtain ⟨s21l, _⟩ := sqrt21_bounds
  obtain ⟨rl, _⟩ := pRe_bounds
  obtain ⟨il, _⟩ := pIm_bounds
  have hsq : ((1539 : ℝ) / 1000) ^ 2 < ‖l‖ ^ 2 := by
    rw [Complex.sq_norm, normSq_l]
    nlinarith
  nlinarith [norm_nonneg l]

lemma l_norm_small : ‖l‖ < (1540 : ℝ) / 1000 := by
  obtain ⟨_, s3h⟩ := sqrt3_bounds
  obtain ⟨_, s21h⟩ := sqrt21_bounds
  obtain ⟨_, rh⟩ := pRe_bounds
  obtain ⟨_, ih⟩ := pIm_bounds
  have hsq : ‖l‖ ^ 2 < ((1540 : ℝ) / 1000) ^ 2 := by
    rw [Complex.sq_norm, normSq_l]
    nlinarith
  nlinarith [norm_nonneg l]

/-! ## Explicit diagonal-frame generators `matA`, `matB` -/

/-- Upper-left entry `b₀ = (1 - t - μ t) / (λ - μ)` of `B`. -/
def b0 : ℂ := (1 - t - μ * t) / (l - μ)

/-- Off-diagonal entry `c₀ = √6 / (λ - μ)` of `B`. -/
def c0 : ℂ := (Real.sqrt 6 : ℂ) / (l - μ)

lemma b0_eq : (l - μ) * b0 = 1 - t - μ * t :=
  mul_div_cancel₀ _ (sub_ne_zero.mpr l_ne_μ)

lemma c0_sq : c0 ^ 2 = b0 * (t - b0) - 1 := by
  have hne : (l - μ) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr l_ne_μ)
  apply mul_left_cancel₀ hne
  have h1 : (l - μ) ^ 2 * c0 ^ 2 = 6 := by
    rw [c0, div_pow, mul_div_cancel₀ _ hne]
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
  have h2 : (l - μ) ^ 2 * (b0 * (t - b0) - 1) =
      ((l - μ) * b0) * ((l - μ) * t - (l - μ) * b0) - (l - μ) ^ 2 := by ring
  have hsq : (l - μ) ^ 2 = t ^ 2 - 4 := by
    linear_combination (l + μ + t) * l_add_μ - 4 * l_mul_μ
  have hprod : (1 - t - μ * t) * ((l - μ) * t - (1 - t - μ * t)) = t + 1 := by
    linear_combination (t * (1 - t)) * l_add_μ - t ^ 2 * l_mul_μ - (t + 2) * t_sq
  rw [h1, h2, b0_eq, hprod, hsq]
  linear_combination t_sq

lemma c0_ne_zero : c0 ≠ 0 := by
  apply div_ne_zero
  · exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne'
  · exact sub_ne_zero.mpr l_ne_μ

/-- Generator `A = diag(λ, μ)`. -/
def matA : Mat := diag l μ

/-- Generator `B = [[b₀, c₀], [c₀, t - b₀]]`. -/
def matB : Mat := ⟨b0, c0, c0, t - b0⟩

lemma basisAB : Character.Basis t matA matB where
  root := t_sq
  dx := by simp [matA, diag, det, l_mul_μ]
  dy := by
    simp only [matB, det]
    linear_combination -c0_sq
  tx := by simp [matA, diag, tr, l_add_μ]
  ty := by simp [matB, tr]
  xy := by
    simp only [matA, matB, diag, mul, tr, zero_mul, add_zero, zero_add]
    linear_combination b0_eq

/-! ## `SL₂(ℂ)` group wrapper and homomorphism `ρ : Γ →* SL2` -/

/-- Determinant-one matrices packaged as a `Group` for `PresentedGroup.toGroup`. -/
@[ext]
structure SL2 where
  val : Mat
  det_eq : det val = 1

instance : Mul SL2 :=
  ⟨fun x y => ⟨Character.mul x.val y.val, by rw [det_mul, x.det_eq, y.det_eq, mul_one]⟩⟩

instance : One SL2 :=
  ⟨⟨idM, by simp [idM, diag, det]⟩⟩

instance : Inv SL2 :=
  ⟨fun x => ⟨adj x.val, by
    have hx := x.det_eq
    simp only [adj, det] at hx ⊢
    linear_combination hx⟩⟩

@[simp] lemma sl2_one_val : (1 : SL2).val = idM := rfl
@[simp] lemma sl2_mul_val (x y : SL2) : (x * y).val = Character.mul x.val y.val := rfl
@[simp] lemma sl2_inv_val (x : SL2) : x⁻¹.val = adj x.val := rfl

instance : Group SL2 where
  mul_assoc x y z := SL2.ext (Character.assoc x.val y.val z.val)
  one_mul x := SL2.ext (Character.id_left x.val)
  mul_one x := SL2.ext (by apply same <;> simp [idM, diag, Character.mul])
  inv_mul_cancel x := SL2.ext (by
    have hx := x.det_eq
    simp only [det] at hx
    apply same <;> simp only [sl2_mul_val, sl2_inv_val, sl2_one_val, adj, Character.mul, idM, diag]
    · linear_combination hx
    · ring
    · ring
    · linear_combination hx)

/-- Generators of `SL2` corresponding to `a` (`false`) and `b` (`true`). -/
def sl2Gen : Bool → SL2
  | false => ⟨matA, basisAB.dx⟩
  | true => ⟨matB, basisAB.dy⟩

lemma sl2_ev_eq_eval (w : Word) :
    (ev sl2Gen w).val = Character.eval t matA matB (Five.coeff w) := by
  induction w using List.reverseRecOn with
  | nil =>
    apply same <;> simp [ev, Five.coeff, Character.eval, combine, Five.eval, idM, diag]
  | append_singleton v z ih =>
    rw [ev_cat, show Five.coeff (v ++ [z]) = Five.step (Five.coeff v) z by simp [Five.coeff],
      Character.next matA matB basisAB, sl2_mul_val, ih]
    congr 1
    cases z <;> simp [ev, letter, sl2Gen, matLetter]

private lemma coeff_r : Five.coeff Witness.M44.r = ((1, 0), (0, 0), (0, 0), (0, 0)) := by
  decide +kernel

private lemma coeff_s : Five.coeff Witness.M44.s = ((1, 0), (0, 0), (0, 0), (0, 0)) := by
  decide +kernel

lemma sl2_rels (w : FreeGroup Bool) (hw : w ∈ Proof.rels Witness.M44.r Witness.M44.s) :
    FreeGroup.lift sl2Gen w = 1 := by
  have he : FreeGroup.lift sl2Gen ∘ FreeGroup.of = sl2Gen := by
    funext i
    exact FreeGroup.lift_apply_of
  rcases (show w = ev FreeGroup.of Witness.M44.r ∨ w = ev FreeGroup.of Witness.M44.s by
    simpa [Proof.rels] using hw) with rfl | rfl
  · rw [ev_map, he]
    apply SL2.ext
    rw [sl2_ev_eq_eval, coeff_r, sl2_one_val]
    apply same <;> simp [Character.eval, combine, Five.eval, idM, diag]
  · rw [ev_map, he]
    apply SL2.ext
    rw [sl2_ev_eq_eval, coeff_s, sl2_one_val]
    apply same <;> simp [Character.eval, combine, Five.eval, idM, diag]

/-- Explicit homomorphism `Γ →* SL2`. -/
def ρHom : Γ →* SL2 := PresentedGroup.toGroup sl2_rels

/-- Underlying matrix representation `Γ → Mat`. -/
def ρ (g : Γ) : Mat := (ρHom g).val

lemma ρ_one : ρ 1 = idM := by
  simp [ρ]

lemma ρ_mul_mat (g h : Γ) : ρ (g * h) = Character.mul (ρ g) (ρ h) := by
  simp [ρ]

lemma ρ_inv_mat (g : Γ) : ρ g⁻¹ = adj (ρ g) := by
  simp [ρ]

lemma ρ_mul (g h : Γ) (v : Vec) :
    Boundary.act (ρ (g * h)) v = Boundary.act (ρ g) (Boundary.act (ρ h) v) := by
  rw [ρ_mul_mat]
  apply Prod.ext <;> dsimp [Boundary.act, Character.mul] <;> ring

lemma ρ_act_one (v : Vec) : Boundary.act (ρ 1) v = v := by
  rw [ρ_one]
  apply Prod.ext <;> simp [Boundary.act, idM, diag]

lemma ρ_unit (g : Γ) : (ρ g).a * (ρ g).d - (ρ g).b * (ρ g).c = 1 :=
  (ρHom g).det_eq

lemma ρ_gen_a : ρ (gen r s false) = matA := by
  change (ρHom (PresentedGroup.of false)).val = matA
  rw [ρHom, PresentedGroup.toGroup.of]
  rfl

lemma ρ_gen_b : ρ (gen r s true) = matB := by
  change (ρHom (PresentedGroup.of true)).val = matB
  rw [ρHom, PresentedGroup.toGroup.of]
  rfl

lemma ρ_val_letter (z : L) : ρ (val r s [z]) = matLetter matA matB z := by
  cases z
  · simp [val, ev, letter, ρ_gen_a, matLetter]
  · simp [val, ev, letter, ρ_gen_b, matLetter]
  · simp [val, ev, letter, ρ_inv_mat, ρ_gen_a, matLetter]
  · simp [val, ev, letter, ρ_inv_mat, ρ_gen_b, matLetter]

/-- Exact word-to-matrix formula `ρ(val w) = eval t matA matB (Five.coeff w)`. -/
lemma ρ_val_eq_eval (w : Word) :
    ρ (val r s w) = Character.eval t matA matB (Five.coeff w) := by
  have he : ρHom ∘ gen r s = sl2Gen := by
    funext i
    exact PresentedGroup.toGroup.of sl2_rels
  change (ρHom (ev (gen r s) w)).val = _
  rw [ev_map, he, sl2_ev_eq_eval]

/-- Item 2: trace recurrence law for `ρ`. -/
theorem ρ_trace (w : Word) :
    tr (ρ (val r s w)) = Five.eval t (Five.tr (Five.coeff w)) :=
  Character.traceLaw matA matB basisAB ρ ρ_one ρ_mul_mat ρ_val_letter w

/-! ## Absence of `-I` and conditional 2-torsion freeness (Item 4) -/

/-- `Five.eval t` is injective on `ℤ × ℤ` because `t.im ≠ 0`. -/
lemma eval_t_inj {u₁ v₁ u₂ v₂ : ℤ}
    (h : Five.eval t (u₁, v₁) = Five.eval t (u₂, v₂)) : u₁ = u₂ ∧ v₁ = v₂ := by
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  simp only [Five.eval, add_im, intCast_im, mul_im, intCast_re, t, zero_add, zero_mul, add_zero,
    add_re, mul_re] at him hre
  have hsq : Real.sqrt 3 / 2 ≠ 0 :=
    div_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' (by norm_num)
  have hv_r : (v₁ : ℝ) = (v₂ : ℝ) := mul_right_cancel₀ hsq him
  have hv : v₁ = v₂ := by exact_mod_cast hv_r
  subst hv
  have hu_r : (u₁ : ℝ) = (u₂ : ℝ) := by linarith
  exact ⟨by exact_mod_cast hu_r, rfl⟩

/-- Unconditionally, the image `ρ(Γ)` contains no element of order 2 (in particular `-I ∉ ρ(Γ)`). -/
theorem ρ_sq_eq_one (g : Γ) (hg : Character.mul (ρ g) (ρ g) = idM) : ρ g = idM := by
  have hsq : Character.mul (ρ g) (ρ g) = lin (ρ g) (ρ g) (-1) (tr (ρ g)) 0 :=
    Character.square (ρ g) (ρ_unit g)
  rw [hg] at hsq
  have ha := congrArg Mat.a hsq
  have hb := congrArg Mat.b hsq
  have hc := congrArg Mat.c hsq
  have hd := congrArg Mat.d hsq
  simp only [idM, diag, lin, zero_mul, add_zero] at ha hb hc hd
  have htr : tr (ρ g) ^ 2 = 4 := by
    unfold tr at ha hd ⊢
    linear_combination -(ha + hd)
  have hcases : tr (ρ g) = 2 ∨ tr (ρ g) = -2 := by
    have h0 : (tr (ρ g) - 2) * (tr (ρ g) + 2) = 0 := by linear_combination htr
    rcases mul_eq_zero.mp h0 with h | h
    · left; linear_combination h
    · right; linear_combination h
  rcases hcases with h2 | hm2
  · rw [h2] at ha hb hc hd
    apply same
    · simp only [idM, diag]; linear_combination -ha / 2
    · simp only [idM, diag]; linear_combination -hb / 2
    · simp only [idM, diag]; linear_combination -hc / 2
    · simp only [idM, diag]; linear_combination -hd / 2
  · exfalso
    obtain ⟨w, rfl⟩ := Five.represented g
    have htw := ρ_trace w
    rw [hm2] at htw
    have hinv := congrArg Prod.fst (Nine.invariant w)
    dsimp [Nine.data, Nine.need] at hinv
    rcases htrw : Five.tr (Five.coeff w) with ⟨u, v⟩
    rw [htrw] at htw hinv
    have hev : Five.eval t (u, v) = Five.eval t (-2, 0) := by
      rw [← htw]; simp [Five.eval]
    obtain ⟨rfl, rfl⟩ := eval_t_inj hev
    exact (by decide +kernel : ((-2 : Nine.F) - (0 : Nine.F)) ≠ (-1 : Nine.F)) hinv

/-- Item 4: absence of 2-torsion in `Γ`, conditional only on injectivity of `ρ`. -/
theorem free_of_inj (inj : Function.Injective ρ) : ∀ g : Γ, g ≠ 1 → g ≠ g⁻¹ := by
  intro g hg heq
  apply hg
  apply inj
  have hmul : g * g = 1 := by
    calc g * g = g * g⁻¹ := by rw [← heq]
      _ = 1 := mul_inv_cancel g
  have hsq : Character.mul (ρ g) (ρ g) = idM := by
    rw [← ρ_mul_mat, hmul, ρ_one]
  exact (ρ_sq_eq_one g hsq).trans ρ_one.symm

/-- Build `Boundary.Model` from just `inj` and `noThird`. -/
def mkModel (inj : Function.Injective ρ) (noThird : Nine.NoThird) : Boundary.Model where
  ρ := ρ
  mul := ρ_mul
  one := ρ_act_one
  unit := ρ_unit
  inj := inj
  free := free_of_inj inj
  t := t
  re := t_re
  im := t_im
  trace := ρ_trace
  noThird := noThird

end M036.Rep
end
