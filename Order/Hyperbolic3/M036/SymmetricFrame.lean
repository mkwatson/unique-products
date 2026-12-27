module
public import Order.Hyperbolic3.M036.Automorphisms

/-!
# Symmetric Hermitian frame and small-element classification

Constructs the symmetric-frame representation `ρSym : Γ →* SL2` conjugate to `Rep.ρ`,
establishes the exact `ℤ[√3]` squared-Frobenius formula `2 F(evalSym v) = a + b√3`,
finiteness of sublevel sets (discreteness), and replays `coverage.py:small()` inside the
Lean kernel (`decide +kernel`) to prove that the only elements of `ρSym(Γ)` with
`F_sym ≤ 7/2` are `{I, a, A, b, B}`.
-/

@[expose] public section
noncomputable section
namespace M036.Sym

open Complex Proof Proof.L Witness.M44 Boundary Character M036.Rep

/-! ## Symmetric-frame algebraic constants `α, β` -/

private lemma two_sqrt3_gt_three : (3 : ℝ) < 2 * Real.sqrt 3 := by
  have h : (3 : ℝ) ^ 2 < (2 * Real.sqrt 3) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [Real.sqrt_nonneg 3]

def aRe : ℝ := Real.sqrt ((2 * Real.sqrt 3 - 3) / 16)
def aIm : ℝ := Real.sqrt ((2 * Real.sqrt 3 + 3) / 16)

lemma aRe_sq : aRe ^ 2 = (2 * Real.sqrt 3 - 3) / 16 :=
  Real.sq_sqrt (by linarith [two_sqrt3_gt_three])

lemma aIm_sq : aIm ^ 2 = (2 * Real.sqrt 3 + 3) / 16 :=
  Real.sq_sqrt (by linarith [Real.sqrt_nonneg 3])

lemma aRe_mul_aIm : aRe * aIm = Real.sqrt 3 / 16 := by
  unfold aRe aIm
  rw [← Real.sqrt_mul (by linarith [two_sqrt3_gt_three])]
  have h : ((2 * Real.sqrt 3 - 3) / 16) * ((2 * Real.sqrt 3 + 3) / 16) = 3 / 256 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  rw [h, Real.sqrt_div (by norm_num), show Real.sqrt 256 = 16 by
    rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

def α : ℂ := ⟨aRe, -aIm⟩
def β : ℂ := ⟨Real.sqrt 2 * aRe, Real.sqrt 2 * aIm⟩

lemma α_sq : α ^ 2 = -(t + 1) / 4 := by
  apply Complex.ext
  · simp only [α, _root_.sq, mul_re, neg_re, add_re, div_ofNat_re, Rep.t, one_re]
    linarith [aRe_sq, aIm_sq]
  · simp only [α, _root_.sq, mul_im, neg_im, add_im, div_ofNat_im, Rep.t, one_im]
    linarith [aRe_mul_aIm]

lemma β_sq : β ^ 2 = (t - 2) / 2 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp only [β, _root_.sq, mul_re, sub_re, div_ofNat_re, Rep.t, re_ofNat]
    have h1 : Real.sqrt 2 * aRe * (Real.sqrt 2 * aRe) = (Real.sqrt 2 * Real.sqrt 2) * aRe ^ 2 := by ring
    have h3 : Real.sqrt 2 * aIm * (Real.sqrt 2 * aIm) = (Real.sqrt 2 * Real.sqrt 2) * aIm ^ 2 := by ring
    linarith [aRe_sq, aIm_sq, h1, h3, show (Real.sqrt 2 * Real.sqrt 2) * aRe ^ 2 = 2 * aRe ^ 2 by rw [h2],
      show (Real.sqrt 2 * Real.sqrt 2) * aIm ^ 2 = 2 * aIm ^ 2 by rw [h2]]
  · simp only [β, _root_.sq, mul_im, sub_im, div_ofNat_im, Rep.t, im_ofNat]
    have h1 : Real.sqrt 2 * aRe * (Real.sqrt 2 * aIm) = (Real.sqrt 2 * Real.sqrt 2) * (aRe * aIm) := by ring
    have h3 : Real.sqrt 2 * aIm * (Real.sqrt 2 * aRe) = (Real.sqrt 2 * Real.sqrt 2) * (aRe * aIm) := by ring
    rw [h1, h3, h2, aRe_mul_aIm]; ring

lemma α_mul_β : α * β = (Real.sqrt 6 : ℂ) / 4 := by
  have h6 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  apply Complex.ext
  · simp only [α, β, mul_re, div_ofNat_re, ofReal_re]
    have h1 : aRe * (Real.sqrt 2 * aRe) - -aIm * (Real.sqrt 2 * aIm) =
        Real.sqrt 2 * (aRe ^ 2 + aIm ^ 2) := by ring
    rw [h1, aRe_sq, aIm_sq]
    linarith [h6]
  · simp only [α, β, mul_im, div_ofNat_im, ofReal_im]
    ring

lemma normSq_α : normSq α = Real.sqrt 3 / 4 := by
  simp only [α, normSq_apply]
  nlinarith [aRe_sq, aIm_sq]

lemma normSq_β : normSq β = Real.sqrt 3 / 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [β, normSq_apply]
  nlinarith [aRe_sq, aIm_sq, h2]

lemma α_ne_zero : α ≠ 0 := by
  intro h
  have hn := congrArg normSq h
  rw [normSq_α, map_zero] at hn
  have hpos : (0 : ℝ) < Real.sqrt 3 / 4 := div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
  linarith

lemma β_ne_zero : β ≠ 0 := by
  intro h
  have hn := congrArg normSq h
  rw [normSq_β, map_zero] at hn
  have hpos : (0 : ℝ) < Real.sqrt 3 / 2 := div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
  linarith

/-! ## Symmetric generators and homomorphism `ρSym : Γ →* SL2` -/

def matASym : Mat := ⟨t / 2 + α, β, β, t / 2 - α⟩
def matBSym : Mat := ⟨t / 2 + α, -β, -β, t / 2 - α⟩

lemma basisSym : Character.Basis t matASym matBSym where
  root := t_sq
  dx := by
    simp only [matASym, Character.det]
    linear_combination (1 / 4 : ℂ) * t_sq - α_sq - β_sq
  dy := by
    simp only [matBSym, Character.det]
    linear_combination (1 / 4 : ℂ) * t_sq - α_sq - β_sq
  tx := by simp [matASym, tr]
  ty := by simp [matBSym, tr]
  xy := by
    simp only [matASym, matBSym, Character.mul, tr]
    linear_combination (1 / 2 : ℂ) * t_sq + 2 * α_sq - 2 * β_sq

def sl2SymGen : Bool → SL2
  | false => ⟨matASym, basisSym.dx⟩
  | true => ⟨matBSym, basisSym.dy⟩

lemma sl2Sym_ev_eq_eval (w : Word) :
    (ev sl2SymGen w).val = Character.eval t matASym matBSym (Five.coeff w) := by
  induction w using List.reverseRecOn with
  | nil =>
    apply same <;> simp [ev, Five.coeff, Character.eval, combine, Five.eval, idM, diag]
  | append_singleton v z ih =>
    rw [ev_cat, show Five.coeff (v ++ [z]) = Five.step (Five.coeff v) z by simp [Five.coeff],
      Character.next matASym matBSym basisSym, sl2_mul_val, ih]
    congr 1
    cases z <;> simp [ev, letter, sl2SymGen, matLetter]

private lemma coeff_r_sym : Five.coeff Witness.M44.r = ((1, 0), (0, 0), (0, 0), (0, 0)) := by
  decide +kernel

private lemma coeff_s_sym : Five.coeff Witness.M44.s = ((1, 0), (0, 0), (0, 0), (0, 0)) := by
  decide +kernel

lemma sl2Sym_rels (w : FreeGroup Bool) (hw : w ∈ Proof.rels Witness.M44.r Witness.M44.s) :
    FreeGroup.lift sl2SymGen w = 1 := by
  have he : FreeGroup.lift sl2SymGen ∘ FreeGroup.of = sl2SymGen := by
    funext i; exact FreeGroup.lift_apply_of
  rcases (show w = ev FreeGroup.of Witness.M44.r ∨ w = ev FreeGroup.of Witness.M44.s by
    simpa [Proof.rels] using hw) with rfl | rfl
  · rw [ev_map, he]
    apply SL2.ext
    rw [sl2Sym_ev_eq_eval, coeff_r_sym, sl2_one_val]
    apply same <;> simp [Character.eval, combine, Five.eval, idM, diag]
  · rw [ev_map, he]
    apply SL2.ext
    rw [sl2Sym_ev_eq_eval, coeff_s_sym, sl2_one_val]
    apply same <;> simp [Character.eval, combine, Five.eval, idM, diag]

def ρSymHom : Γ →* SL2 := PresentedGroup.toGroup sl2Sym_rels
def ρSym (g : Γ) : Mat := (ρSymHom g).val

lemma ρSym_one : ρSym 1 = idM := by simp [ρSym]
lemma ρSym_mul (g h : Γ) : ρSym (g * h) = Character.mul (ρSym g) (ρSym h) := by simp [ρSym]
lemma ρSym_inv (g : Γ) : ρSym g⁻¹ = adj (ρSym g) := by simp [ρSym]
lemma ρSym_det (g : Γ) : Character.det (ρSym g) = 1 := (ρSymHom g).det_eq

lemma ρSym_gen_a : ρSym (gen r s false) = matASym := by
  change (ρSymHom (PresentedGroup.of false)).val = matASym
  rw [ρSymHom, PresentedGroup.toGroup.of]; rfl

lemma ρSym_gen_b : ρSym (gen r s true) = matBSym := by
  change (ρSymHom (PresentedGroup.of true)).val = matBSym
  rw [ρSymHom, PresentedGroup.toGroup.of]; rfl

/-- Exact matrix evaluation of `Five.Four ℤ` in the symmetric frame. -/
def evalSym (v : Five.Four ℤ) : Mat := Character.eval t matASym matBSym v

lemma ρSym_val_eq_eval (w : Word) : ρSym (val r s w) = evalSym (Five.coeff w) := by
  have he : ρSymHom ∘ gen r s = sl2SymGen := by
    funext i; exact PresentedGroup.toGroup.of sl2Sym_rels
  change (ρSymHom (ev (gen r s) w)).val = _
  rw [ev_map, he, sl2Sym_ev_eq_eval]
  rfl

/-! ## Conjugacy between `ρSym` and `Rep.ρ` -/

lemma exists_conj_sym_diag :
    ∃ P : Mat, Character.det P ≠ 0 ∧
      Character.mul matASym P = Character.mul P matA ∧
      Character.mul matBSym P = Character.mul P matB := by
  let P0 : Mat := ⟨β, β, l - (t / 2 + α), μ - (t / 2 + α)⟩
  have hP0_det : Character.det P0 ≠ 0 := by
    have hd : Character.det P0 = β * (μ - l) := by dsimp [P0, Character.det]; ring
    rw [hd]
    exact mul_ne_zero β_ne_zero (sub_ne_zero.mpr l_ne_μ.symm)
  have hl_sq : l ^ 2 = t * l - 1 := by linear_combination l * l_add_μ - l_mul_μ
  have hμ_sq : μ ^ 2 = t * μ - 1 := by linear_combination μ * l_add_μ - l_mul_μ
  have hA_P0 : Character.mul matASym P0 = Character.mul P0 matA := by
    apply same <;> dsimp [matASym, P0, matA, diag, Character.mul]
    · ring
    · ring
    · linear_combination β_sq + α_sq - (1 / 4 : ℂ) * t_sq - hl_sq
    · linear_combination β_sq + α_sq - (1 / 4 : ℂ) * t_sq - hμ_sq
  let δ := Character.det P0
  let P0inv : Mat := ⟨P0.d / δ, -P0.b / δ, -P0.c / δ, P0.a / δ⟩
  have hP0_inv_l : Character.mul P0inv P0 = idM := by
    have hd : δ ≠ 0 := hP0_det
    apply same <;> dsimp [P0inv, Character.mul, idM, diag]
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hd]
      dsimp [δ, Character.det]; ring
    · ring
    · ring
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hd]
      dsimp [δ, Character.det]; ring
  have hP0_inv_r : Character.mul P0 P0inv = idM := by
    have hd : δ ≠ 0 := hP0_det
    apply same <;> dsimp [P0inv, Character.mul, idM, diag]
    · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_one_iff_eq hd]
      dsimp [δ, Character.det]; ring
    · ring
    · ring
    · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_one_iff_eq hd]
      dsimp [δ, Character.det]; ring
  have hid_r (X : Mat) : Character.mul X idM = X := by
    apply same <;> simp [idM, diag, Character.mul]
  let N : Mat := Character.mul P0inv (Character.mul matBSym P0)
  have hN_det : Character.det N = 1 := by
    have hdetP : Character.det P0inv * Character.det P0 = 1 := by
      rw [← det_mul, hP0_inv_l]; simp [idM, diag, Character.det]
    dsimp [N]; rw [det_mul, det_mul, basisSym.dy, one_mul, hdetP]
  have hN_tr : tr N = t := by
    calc tr (Character.mul P0inv (Character.mul matBSym P0))
        = tr (Character.mul (Character.mul matBSym P0) P0inv) := Character.cycle ..
      _ = tr (Character.mul matBSym (Character.mul P0 P0inv)) := by rw [Character.assoc]
      _ = tr (Character.mul matBSym idM) := by rw [hP0_inv_r]
      _ = tr matBSym := by rw [hid_r]
      _ = t := basisSym.ty
  have hN_prod_tr : l * N.a + μ * N.d = l * b0 + μ * (t - b0) := by
    have hA : matA = Character.mul P0inv (Character.mul matASym P0) := by
      rw [hA_P0, ← Character.assoc, hP0_inv_l, Character.id_left]
    have hprod : Character.mul matA N =
        Character.mul P0inv (Character.mul (Character.mul matASym matBSym) P0) := by
      calc Character.mul matA N
          = Character.mul (Character.mul P0inv (Character.mul matASym P0))
              (Character.mul P0inv (Character.mul matBSym P0)) := by rw [hA]
        _ = Character.mul P0inv (Character.mul (Character.mul matASym P0)
              (Character.mul P0inv (Character.mul matBSym P0))) := Character.assoc ..
        _ = Character.mul P0inv (Character.mul matASym
              (Character.mul P0 (Character.mul P0inv (Character.mul matBSym P0)))) := by
                rw [Character.assoc matASym P0]
        _ = Character.mul P0inv (Character.mul matASym
              (Character.mul (Character.mul P0 P0inv) (Character.mul matBSym P0))) := by
                rw [← Character.assoc P0 P0inv]
        _ = Character.mul P0inv (Character.mul matASym (Character.mul matBSym P0)) := by
                rw [hP0_inv_r, Character.id_left]
        _ = Character.mul P0inv (Character.mul (Character.mul matASym matBSym) P0) := by
                rw [← Character.assoc matASym matBSym P0]
    have h1 : tr (Character.mul matA N) = 1 - t := by
      rw [hprod]
      calc tr (Character.mul P0inv (Character.mul (Character.mul matASym matBSym) P0))
          = tr (Character.mul (Character.mul (Character.mul matASym matBSym) P0) P0inv) :=
              Character.cycle ..
        _ = tr (Character.mul (Character.mul matASym matBSym) (Character.mul P0 P0inv)) := by
              rw [Character.assoc]
        _ = tr (Character.mul (Character.mul matASym matBSym) idM) := by rw [hP0_inv_r]
        _ = tr (Character.mul matASym matBSym) := by rw [hid_r]
        _ = 1 - t := basisSym.xy
    have h2 : l * b0 + μ * (t - b0) = 1 - t := by
      simpa [matA, matB, diag, Character.mul, tr] using basisAB.xy
    rw [h2, ← h1]
    simp [matA, diag, Character.mul, tr]
  have href : b0 * (t - b0) - c0 ^ 2 = 1 := by linear_combination -c0_sq
  obtain ⟨hNa, hNd, d, hd_ne, hNb, hNc⟩ :=
    Boundary.align l_ne_μ c0_ne_zero hN_det href hN_tr hN_prod_tr
  let D : Mat := diag d 1
  refine ⟨Character.mul P0 D, ?_, ?_, ?_⟩
  · rw [det_mul, show Character.det D = d by simp [D, diag, Character.det]]
    exact mul_ne_zero hP0_det hd_ne
  · calc Character.mul matASym (Character.mul P0 D)
        = Character.mul (Character.mul matASym P0) D := (Character.assoc ..).symm
      _ = Character.mul (Character.mul P0 matA) D := by rw [hA_P0]
      _ = Character.mul P0 (Character.mul matA D) := Character.assoc ..
      _ = Character.mul P0 (Character.mul D matA) := by
            congr 1; apply same <;> (simp [D, matA, diag, Character.mul]; try ring)
      _ = Character.mul (Character.mul P0 D) matA := (Character.assoc ..).symm
  · have hBP : Character.mul matBSym P0 = Character.mul P0 N := by
      dsimp [N]; rw [← Character.assoc, hP0_inv_r, Character.id_left]
    calc Character.mul matBSym (Character.mul P0 D)
        = Character.mul (Character.mul matBSym P0) D := (Character.assoc ..).symm
      _ = Character.mul (Character.mul P0 N) D := by rw [hBP]
      _ = Character.mul P0 (Character.mul N D) := Character.assoc ..
      _ = Character.mul P0 (Character.mul D matB) := by
            congr 1
            apply same
            · dsimp [D, matB, diag, Character.mul]; rw [hNa]; ring
            · dsimp [D, matB, diag, Character.mul]; rw [hNb]; ring
            · dsimp [D, matB, diag, Character.mul]; linear_combination hNc
            · dsimp [D, matB, diag, Character.mul]; rw [hNd]; ring
      _ = Character.mul (Character.mul P0 D) matB := (Character.assoc ..).symm

lemma ρSym_conj_ρ :
    ∃ P : Mat, Character.det P ≠ 0 ∧ ∀ g : Γ,
      Character.mul (ρSym g) P = Character.mul P (Rep.ρ g) := by
  obtain ⟨P, hP, ha, hb⟩ := exists_conj_sym_diag
  refine ⟨P, hP, ?_⟩
  let δ := Character.det P
  let Pinv : Mat := ⟨P.d / δ, -P.b / δ, -P.c / δ, P.a / δ⟩
  have hPl : Character.mul Pinv P = idM := by
    have hd : δ ≠ 0 := hP
    apply same <;> dsimp [Pinv, Character.mul, idM, diag]
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hd]
      dsimp [δ, Character.det]; ring
    · ring
    · ring
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hd]
      dsimp [δ, Character.det]; ring
  have hid_r (X : Mat) : Character.mul X idM = X := by
    apply same <;> simp [idM, diag, Character.mul]
  let S : Subgroup Γ := {
    carrier := {g : Γ | Character.mul (ρSym g) P = Character.mul P (Rep.ρ g)}
    one_mem' := by simp [ρSym_one, ρ_one, Character.id_left, hid_r]
    mul_mem' := by
      intro x y hx hy
      change Character.mul (ρSym (x * y)) P = Character.mul P (Rep.ρ (x * y))
      rw [ρSym_mul, ρ_mul_mat, Character.assoc, hy, ← Character.assoc, hx, Character.assoc]
    inv_mem' := by
      intro x hx
      change Character.mul (ρSym x⁻¹) P = Character.mul P (Rep.ρ x⁻¹)
      have h1 : Character.mul (ρSym x⁻¹) (Character.mul (ρSym x) P) =
          Character.mul (ρSym x⁻¹) (Character.mul P (Rep.ρ x)) := by rw [hx]
      have hxl : Character.mul (ρSym x⁻¹) (ρSym x) = idM := by
        rw [← ρSym_mul, inv_mul_cancel, ρSym_one]
      have hxr : Character.mul (Rep.ρ x) (Rep.ρ x⁻¹) = idM := by
        rw [← ρ_mul_mat, mul_inv_cancel, ρ_one]
      rw [← Character.assoc, hxl, Character.id_left] at h1
      have h2 := congrArg (fun M => Character.mul M (Rep.ρ x⁻¹)) h1
      rw [Character.assoc (ρSym x⁻¹), Character.assoc P, hxr, hid_r] at h2
      exact h2.symm
  }
  intro g
  change g ∈ S
  apply PresentedGroup.generated_by
  intro i
  cases i
  · change Character.mul (ρSym (gen r s false)) P = Character.mul P (Rep.ρ (gen r s false))
    rw [ρSym_gen_a, ρ_gen_a, ha]
  · change Character.mul (ρSym (gen r s true)) P = Character.mul P (Rep.ρ (gen r s true))
    rw [ρSym_gen_b, ρ_gen_b, hb]

lemma ρSym_eq_idM_iff (g : Γ) : ρSym g = idM ↔ Rep.ρ g = idM := by
  obtain ⟨P, hP, hconj⟩ := ρSym_conj_ρ
  let δ := Character.det P
  let Pinv : Mat := ⟨P.d / δ, -P.b / δ, -P.c / δ, P.a / δ⟩
  have hPl : Character.mul Pinv P = idM := by
    have hd : δ ≠ 0 := hP
    apply same <;> dsimp [Pinv, Character.mul, idM, diag]
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hd]
      dsimp [δ, Character.det]; ring
    · ring
    · ring
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hd]
      dsimp [δ, Character.det]; ring
  have hPr : Character.mul P Pinv = idM := by
    have hd : δ ≠ 0 := hP
    apply same <;> dsimp [Pinv, Character.mul, idM, diag]
    · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_one_iff_eq hd]
      dsimp [δ, Character.det]; ring
    · ring
    · ring
    · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_one_iff_eq hd]
      dsimp [δ, Character.det]; ring
  have hid_r (X : Mat) : Character.mul X idM = X := by
    apply same <;> simp [idM, diag, Character.mul]
  constructor
  · intro h
    have hc := hconj g
    rw [h, Character.id_left] at hc
    have h2 := congrArg (Character.mul Pinv) hc
    rw [← Character.assoc, hPl, Character.id_left] at h2
    exact h2.symm
  · intro h
    have hc := hconj g
    rw [h, hid_r] at hc
    have h2 := congrArg (fun M => Character.mul M Pinv) hc
    rw [Character.assoc, hPr, hid_r] at h2
    exact h2

lemma ρSym_inj_iff : Function.Injective ρSym ↔ Function.Injective Rep.ρ := by
  have hker (f : Γ →* SL2) : Function.Injective (fun g => (f g).val) ↔ ∀ g, (f g).val = idM → g = 1 := by
    constructor
    · intro hinj g hg
      exact hinj (hg.trans (by change idM = (f 1).val; rw [map_one]; rfl))
    · intro hker g h hgh
      have h1 : (f (g * h⁻¹)).val = idM := by
        have hfg : f g = f h := SL2.ext hgh
        have : f (g * h⁻¹) = 1 := by rw [map_mul, map_inv, hfg, mul_inv_cancel]
        rw [this]; rfl
      exact mul_inv_eq_one.mp (hker _ h1)
  rw [show ρSym = fun g => (ρSymHom g).val from rfl,
      show Rep.ρ = fun g => (ρHom g).val from rfl,
      hker ρSymHom, hker ρHom]
  constructor <;> intro h g hg
  · exact h g ((ρSym_eq_idM_iff g).mpr hg)
  · exact h g ((ρSym_eq_idM_iff g).mp hg)

lemma ρSym_sq_eq_one (g : Γ) (hg : Character.mul (ρSym g) (ρSym g) = idM) : ρSym g = idM := by
  rw [← ρSym_mul] at hg
  have h1 := (ρSym_eq_idM_iff (g * g)).mp hg
  rw [ρ_mul_mat] at h1
  exact (ρSym_eq_idM_iff g).mpr (ρ_sq_eq_one g h1)

/-! ## Integral coordinates, exact Frobenius score, and determinant -/

def eNorm (p : Five.E ℤ) : ℤ := p.1 * p.1 + p.1 * p.2 + p.2 * p.2

def eMul (x y : Five.E ℤ) : Five.E ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)

lemma eval_eMul (x y : Five.E ℤ) :
    Five.eval t (eMul x y) = Five.eval t x * Five.eval t y := by
  simp only [Five.eval, eMul, Int.cast_sub, Int.cast_add, Int.cast_mul]
  linear_combination -(x.2 * y.2 : ℂ) * t_sq

lemma normSq_eval_t (p : Five.E ℤ) : normSq (Five.eval t p) = (eNorm p : ℝ) := by
  simp only [Five.eval, eNorm, normSq_apply, add_re, add_im, intCast_re, intCast_im,
    mul_re, mul_im, Rep.t, zero_mul, add_zero, zero_add, sub_zero, Int.cast_add, Int.cast_mul]
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  nlinarith

def coords (v : Five.Four ℤ) : Five.Four ℤ :=
  let ((u0, u1), (v0, v1), (w0, w1), (h0, h1)) := v
  ((2 * u0 - v1 - w1 + h0 + h1, 2 * u1 + v0 + v1 + w0 + w1 - h0),
   (v0 + w0 - h1, v1 + w1 + h0 + h1),
   (v0 - w0, v1 - w1),
   (h0, h1))

def score (v : Five.Four ℤ) : ℤ × ℤ :=
  let (z, s, k, h) := coords v
  (eNorm z + 6 * eNorm h, eNorm s + 2 * eNorm k)

def det4 (v : Five.Four ℤ) : Five.E ℤ :=
  let (z, s, k, h) := coords v
  eMul z z + eMul (1, 1) (eMul s s) + eMul (4, -2) (eMul k k) + eMul (6, 0) (eMul h h)

lemma coords_inj : Function.Injective coords := by
  rintro ⟨⟨u0, u1⟩, ⟨v0, v1⟩, ⟨w0, w1⟩, ⟨h0, h1⟩⟩
         ⟨⟨u0', u1'⟩, ⟨v0', v1'⟩, ⟨w0', w1'⟩, ⟨h0', h1'⟩⟩ h
  simp only [coords, Prod.mk.injEq] at h
  rcases h with ⟨⟨e1, e2⟩, ⟨e3, e4⟩, ⟨e5, e6⟩, ⟨e7, e8⟩⟩
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))) <;>
    (dsimp only; omega)

lemma evalSym_eq_coords (v : Five.Four ℤ) :
    let (z, s, k, h) := coords v
    let zc := Five.eval t z
    let sc := Five.eval t s
    let kc := Five.eval t k
    let hc := Five.eval t h
    evalSym v = ⟨zc / 2 + α * sc, β * kc - (Real.sqrt 6 / 2 : ℂ) * hc,
                 β * kc + (Real.sqrt 6 / 2 : ℂ) * hc, zc / 2 - α * sc⟩ := by
  rcases v with ⟨⟨u0, u1⟩, ⟨v0, v1⟩, ⟨w0, w1⟩, ⟨h0, h1⟩⟩
  have hAB : Character.mul matASym matBSym =
      ⟨(1 - t) / 2 + α * t, -(Real.sqrt 6 / 2 : ℂ), (Real.sqrt 6 / 2 : ℂ), (1 - t) / 2 - α * t⟩ := by
    apply same <;> simp only [matASym, matBSym, Character.mul]
    · linear_combination (1 / 4 : ℂ) * t_sq + α_sq - β_sq
    · linear_combination -2 * α_mul_β
    · linear_combination 2 * α_mul_β
    · linear_combination (1 / 4 : ℂ) * t_sq + α_sq - β_sq
  dsimp only [evalSym, Character.eval, combine, coords, Five.eval, idM, diag]
  rw [hAB]
  dsimp only [matASym, matBSym]
  apply same <;> simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  · linear_combination ((v1 + w1 - h1 : ℂ) / 2 + α * (h1 : ℂ)) * t_sq
  · ring
  · ring
  · linear_combination ((v1 + w1 - h1 : ℂ) / 2 - α * (h1 : ℂ)) * t_sq

lemma F_evalSym (v : Five.Four ℤ) :
    2 * F (evalSym v) = ((score v).1 : ℝ) + ((score v).2 : ℝ) * Real.sqrt 3 := by
  have heq := evalSym_eq_coords v
  dsimp only at heq
  rw [heq]
  have hpara (x y : ℂ) : normSq (x + y) + normSq (x - y) = 2 * normSq x + 2 * normSq y := by
    rw [normSq_add, normSq_sub]; ring
  have h6 : normSq (Real.sqrt 6 / 2 : ℂ) = 3 / 2 := by
    have h : (Real.sqrt 6 / 2 : ℂ) = ((Real.sqrt 6 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h, normSq_ofReal]
    have hs : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
    linarith
  have hF : F ⟨Five.eval t (coords v).1 / 2 + α * Five.eval t (coords v).2.1,
      β * Five.eval t (coords v).2.2.1 - (Real.sqrt 6 / 2 : ℂ) * Five.eval t (coords v).2.2.2,
      β * Five.eval t (coords v).2.2.1 + (Real.sqrt 6 / 2 : ℂ) * Five.eval t (coords v).2.2.2,
      Five.eval t (coords v).1 / 2 - α * Five.eval t (coords v).2.1⟩ =
      2 * (normSq (Five.eval t (coords v).1 / 2) + normSq (α * Five.eval t (coords v).2.1)) +
      2 * (normSq (β * Five.eval t (coords v).2.2.1) +
        normSq ((Real.sqrt 6 / 2 : ℂ) * Five.eval t (coords v).2.2.2)) := by
    simp only [F, Boundary.sq]
    have h1 := hpara (Five.eval t (coords v).1 / 2) (α * Five.eval t (coords v).2.1)
    have h2 := hpara (β * Five.eval t (coords v).2.2.1)
      ((Real.sqrt 6 / 2 : ℂ) * Five.eval t (coords v).2.2.2)
    linarith
  rw [hF, map_div₀, map_mul, map_mul, map_mul, normSq_α, normSq_β, h6,
    show normSq (2 : ℂ) = 4 by norm_num,
    normSq_eval_t, normSq_eval_t, normSq_eval_t, normSq_eval_t]
  rcases hcv : coords v with ⟨z, s, k, h⟩
  simp only [score, hcv, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  ring

lemma det_evalSym (v : Five.Four ℤ) :
    4 * Character.det (evalSym v) = Five.eval t (det4 v) := by
  have heq := evalSym_eq_coords v
  dsimp only at heq
  rw [heq]
  rcases hcv : coords v with ⟨z, s, k, h⟩
  simp only [det4, hcv, Character.det, Character.add, eval_eMul]
  have h1 : Five.eval t (1, 1) = 1 + t := by simp [Five.eval]
  have h2 : Five.eval t (4, -2) = 4 - 2 * t := by simp [Five.eval]; ring
  have h3 : Five.eval t (6, 0) = 6 := by simp [Five.eval]
  have h6 : ((Real.sqrt 6 : ℂ) / 2) ^ 2 = 3 / 2 := by
    rw [div_pow, show ((Real.sqrt 6 : ℂ)) ^ 2 = 6 by exact_mod_cast Real.sq_sqrt (by norm_num)]
    norm_num
  rw [h1, h2, h3]
  linear_combination -4 * Five.eval t s ^ 2 * α_sq - 4 * Five.eval t k ^ 2 * β_sq +
    4 * Five.eval t h ^ 2 * h6

lemma det_evalSym_eq_one_iff (v : Five.Four ℤ) :
    Character.det (evalSym v) = 1 ↔ det4 v = (4, 0) := by
  constructor
  · intro h
    have h4 : Five.eval t (det4 v) = Five.eval t (4, 0) := by
      rw [← det_evalSym, h]; simp [Five.eval]
    rcases hd : det4 v with ⟨u, w⟩
    rw [hd] at h4
    obtain ⟨rfl, rfl⟩ := eval_t_inj h4
    rfl
  · intro h
    have h4 := det_evalSym v
    rw [h] at h4
    have h4' : Five.eval t (4, 0) = 4 := by simp [Five.eval]
    rw [h4'] at h4
    linear_combination (1 / 4 : ℂ) * h4

lemma evalSym_inj : Function.Injective evalSym := by
  intro v₁ v₂ h
  apply coords_inj
  have h1 := evalSym_eq_coords v₁
  have h2 := evalSym_eq_coords v₂
  dsimp only at h1 h2
  rw [h1, h2] at h
  have ha := congrArg Mat.a h
  have hb := congrArg Mat.b h
  have hc := congrArg Mat.c h
  have hd := congrArg Mat.d h
  dsimp at ha hb hc hd
  have hz : Five.eval t (coords v₁).1 = Five.eval t (coords v₂).1 := by
    linear_combination ha + hd
  have hs : Five.eval t (coords v₁).2.1 = Five.eval t (coords v₂).2.1 := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) α_ne_zero)
    linear_combination ha - hd
  have hk : Five.eval t (coords v₁).2.2.1 = Five.eval t (coords v₂).2.2.1 := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) β_ne_zero)
    linear_combination hb + hc
  have hh : Five.eval t (coords v₁).2.2.2 = Five.eval t (coords v₂).2.2.2 := by
    have h6 : (Real.sqrt 6 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne'
    apply mul_left_cancel₀ h6
    linear_combination hc - hb
  rcases hcv1 : coords v₁ with ⟨⟨z1, z2⟩, ⟨s1, s2⟩, ⟨k1, k2⟩, ⟨h1', h2'⟩⟩
  rcases hcv2 : coords v₂ with ⟨⟨z1', z2'⟩, ⟨s1', s2'⟩, ⟨k1', k2'⟩, ⟨h1'', h2''⟩⟩
  rw [hcv1, hcv2] at hz hs hk hh
  obtain ⟨rfl, rfl⟩ := eval_t_inj hz
  obtain ⟨rfl, rfl⟩ := eval_t_inj hs
  obtain ⟨rfl, rfl⟩ := eval_t_inj hk
  obtain ⟨rfl, rfl⟩ := eval_t_inj hh
  rfl

/-! ## Discreteness: every sublevel set `{v | F(evalSym v) ≤ M}` is finite -/

lemma eNorm_nonneg (p : Five.E ℤ) : 0 ≤ eNorm p := by
  unfold eNorm
  nlinarith [sq_nonneg (2 * p.1 + p.2), sq_nonneg p.2]

lemma eNorm_bound (p : Five.E ℤ) (B : ℤ) (h : eNorm p ≤ B) :
    3 * p.1 ^ 2 ≤ 4 * B ∧ 3 * p.2 ^ 2 ≤ 4 * B := by
  unfold eNorm at h
  constructor <;> nlinarith [sq_nonneg (p.1 + 2 * p.2), sq_nonneg (2 * p.1 + p.2)]

lemma finite_eNorm_le (B : ℤ) : {p : Five.E ℤ | eNorm p ≤ B}.Finite := by
  have hsub : {p : Five.E ℤ | eNorm p ≤ B} ⊆
      (Set.Icc (-(4 * B + 1)) (4 * B + 1)) ×ˢ (Set.Icc (-(4 * B + 1)) (4 * B + 1)) := by
    intro ⟨u, w⟩ h
    obtain ⟨h1, h2⟩ := eNorm_bound (u, w) B h
    have hB : 0 ≤ B := le_trans (eNorm_nonneg (u, w)) h
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  exact ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).subset hsub

lemma finite_sublevel (M : ℝ) : {v : Five.Four ℤ | F (evalSym v) ≤ M}.Finite := by
  let B : ℤ := Int.ceil (2 * M) + 1
  have hsub : {v : Five.Four ℤ | F (evalSym v) ≤ M} ⊆
      coords ⁻¹' ({p | eNorm p ≤ B} ×ˢ {p | eNorm p ≤ B} ×ˢ
        {p | eNorm p ≤ B} ×ˢ {p | eNorm p ≤ B}) := by
    intro v hv
    change F (evalSym v) ≤ M at hv
    have hF := F_evalSym v
    have hs1 : (score v).1 = eNorm (coords v).1 + 6 * eNorm (coords v).2.2.2 := rfl
    have hs2 : (score v).2 = eNorm (coords v).2.1 + 2 * eNorm (coords v).2.2.1 := rfl
    have hn1 : 0 ≤ eNorm (coords v).1 := eNorm_nonneg _
    have hn2 : 0 ≤ eNorm (coords v).2.1 := eNorm_nonneg _
    have hn3 : 0 ≤ eNorm (coords v).2.2.1 := eNorm_nonneg _
    have hn4 : 0 ≤ eNorm (coords v).2.2.2 := eNorm_nonneg _
    have hsq3 : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have h2M : (2 * M : ℝ) ≤ B := by
      dsimp [B]; push_cast; linarith [Int.le_ceil (2 * M)]
    have hsum : ((score v).1 : ℝ) + ((score v).2 : ℝ) ≤ B := by
      have hs2_nn : (0 : ℝ) ≤ (score v).2 := by exact_mod_cast (by omega : 0 ≤ (score v).2)
      nlinarith
    have hsum_int : (score v).1 + (score v).2 ≤ B := by exact_mod_cast hsum
    change eNorm (coords v).1 ≤ B ∧ eNorm (coords v).2.1 ≤ B ∧
      eNorm (coords v).2.2.1 ≤ B ∧ eNorm (coords v).2.2.2 ≤ B
    exact ⟨by omega, by omega, by omega, by omega⟩
  have hfin : ({p | eNorm p ≤ B} ×ˢ {p | eNorm p ≤ B} ×ˢ
      {p | eNorm p ≤ B} ×ˢ {p | eNorm p ≤ B}).Finite :=
    (finite_eNorm_le B).prod ((finite_eNorm_le B).prod ((finite_eNorm_le B).prod (finite_eNorm_le B)))
  exact hfin.preimage (coords_inj.injOn) |>.subset hsub

/-! ## Replay of `coverage.py:small()` via `decide +kernel` -/

def smallCoeffs : List (Five.Four ℤ) :=
  let base := [Five.coeff [], Five.coeff [a], Five.coeff [A], Five.coeff [b], Five.coeff [B]]
  base ++ base.map (fun v => -v)

/-- Reconstruct `v` from `(z, s, k, h)` if integral, checking `det4 v = (4, 0)` and
`2 F(v) ≤ 7` (exact integer check `(7 - a) ≥ 0 ∧ (7 - a)² ≥ 3 b²`). -/
def isSmallCandidate (z s k h : Five.E ℤ) : Bool :=
  let (x, y) := z
  let (i, j) := s
  let (p, q) := k
  let (h0, h1) := h
  let v02 := i + h1 + p
  let w02 := i + h1 - p
  let v12 := j - h0 - h1 + q
  let w12 := j - h0 - h1 - q
  if v02 % 2 != 0 || w02 % 2 != 0 || v12 % 2 != 0 || w12 % 2 != 0 then false
  else
    let v0 := v02 / 2
    let w0 := w02 / 2
    let v1 := v12 / 2
    let w1 := w12 / 2
    let u02 := x + v1 + w1 - h0 - h1
    let u12 := y - v0 - v1 - w0 - w1 + h0
    if u02 % 2 != 0 || u12 % 2 != 0 then false
    else
      let v : Five.Four ℤ := ((u02 / 2, u12 / 2), (v0, v1), (w0, w1), (h0, h1))
      let sc := score v
      let rem := 7 - sc.1
      decide (0 ≤ rem ∧ 3 * sc.2 * sc.2 ≤ rem * rem ∧ det4 v = (4, 0)) &&
        !(smallCoeffs.contains v)

def box2 : List (Five.E ℤ) :=
  ([-2, -1, 0, 1, 2] : List ℤ).flatMap fun u =>
    ([-2, -1, 0, 1, 2] : List ℤ).map fun w => (u, w)

def eNormLe (n : ℤ) : List (Five.E ℤ) :=
  box2.filter (fun p => decide (eNorm p ≤ n))

def checkSmallHK (h k : Five.E ℤ) : Bool :=
  (eNormLe 4).all fun s =>
    if eNorm s + 2 * eNorm k > 4 then true
    else
      (eNormLe 6).all fun z =>
        if eNorm z + 6 * eNorm h > 6 then true
        else !isSmallCandidate z s k h

def checkSmallH (h : Five.E ℤ) : Bool :=
  (eNormLe 2).all fun k => checkSmallHK h k

def checkSmallAll : Bool :=
  (eNormLe 1).all fun h => checkSmallH h

private lemma eNormLe1_eq :
    eNormLe 1 = [(-1, 0), (-1, 1), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0)] := by
  decide +kernel

private lemma eNormLe2_eq :
    eNormLe 2 = [(-1, 0), (-1, 1), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0)] := by
  decide +kernel

private lemma small_h0 : checkSmallH (-1, 0) = true := by decide +kernel
private lemma small_h1 : checkSmallH (-1, 1) = true := by decide +kernel
private lemma small_h2 : checkSmallH (0, -1) = true := by decide +kernel
private lemma small_h4 : checkSmallH (0, 1) = true := by decide +kernel
private lemma small_h5 : checkSmallH (1, -1) = true := by decide +kernel
private lemma small_h6 : checkSmallH (1, 0) = true := by decide +kernel

private lemma small_h3_k0 : checkSmallHK (0, 0) (-1, 0) = true := by decide +kernel
private lemma small_h3_k1 : checkSmallHK (0, 0) (-1, 1) = true := by decide +kernel
private lemma small_h3_k2 : checkSmallHK (0, 0) (0, -1) = true := by decide +kernel
private lemma small_h3_k3 : checkSmallHK (0, 0) (0, 0) = true := by decide +kernel
private lemma small_h3_k4 : checkSmallHK (0, 0) (0, 1) = true := by decide +kernel
private lemma small_h3_k5 : checkSmallHK (0, 0) (1, -1) = true := by decide +kernel
private lemma small_h3_k6 : checkSmallHK (0, 0) (1, 0) = true := by decide +kernel

private lemma small_h3 : checkSmallH (0, 0) = true := by
  unfold checkSmallH
  rw [eNormLe2_eq]
  simp only [List.all_cons, List.all_nil, Bool.and_true,
    small_h3_k0, small_h3_k1, small_h3_k2, small_h3_k3, small_h3_k4, small_h3_k5, small_h3_k6]

lemma checkSmallAll_ok : checkSmallAll = true := by
  unfold checkSmallAll
  rw [eNormLe1_eq]
  simp only [List.all_cons, List.all_nil, Bool.and_true,
    small_h0, small_h1, small_h2, small_h3, small_h4, small_h5, small_h6]

private lemma mem_box2 {p : Five.E ℤ} (h : eNorm p ≤ 6) : p ∈ box2 := by
  obtain ⟨u, w⟩ := p
  obtain ⟨hu, hw⟩ := eNorm_bound (u, w) 6 h
  have hu2 : -2 ≤ u ∧ u ≤ 2 := by constructor <;> nlinarith
  have hw2 : -2 ≤ w ∧ w ≤ 2 := by constructor <;> nlinarith
  obtain ⟨ul, uh⟩ := hu2
  obtain ⟨wl, wh⟩ := hw2
  interval_cases u <;> interval_cases w <;> decide +kernel

private lemma mem_eNormLe {p : Five.E ℤ} {n : ℤ} (hn : n ≤ 6) (h : eNorm p ≤ n) :
    p ∈ eNormLe n := by
  simp only [eNormLe, List.mem_filter, decide_eq_true_eq]
  exact ⟨mem_box2 (le_trans h hn), h⟩

lemma small_four_classification (v : Five.Four ℤ)
    (hdet : det4 v = (4, 0)) (hF : 2 * F (evalSym v) ≤ 7) :
    v ∈ smallCoeffs := by
  rw [F_evalSym] at hF
  have hsq3_lo : (17 : ℝ) / 10 < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 17 / 10 by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rcases hcv : coords v with ⟨z, s, k, h⟩
  have hsc : score v = (eNorm z + 6 * eNorm h, eNorm s + 2 * eNorm k) := by
    simp [score, hcv]
  rw [hsc] at hF
  dsimp only at hF
  have hnz := eNorm_nonneg z
  have hns := eNorm_nonneg s
  have hnk := eNorm_nonneg k
  have hnh := eNorm_nonneg h
  have hsc1_le : eNorm z + 6 * eNorm h ≤ 7 := by
    have : ((eNorm z + 6 * eNorm h : ℤ) : ℝ) ≤ 7 := by
      have : (0 : ℝ) ≤ ((eNorm s + 2 * eNorm k : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ eNorm s + 2 * eNorm k)
      nlinarith
    exact_mod_cast this
  have hsc2_le : eNorm s + 2 * eNorm k ≤ 4 := by
    have : ((eNorm s + 2 * eNorm k : ℤ) : ℝ) * (17 / 10) ≤ 7 := by
      have h1 : (0 : ℝ) ≤ ((eNorm z + 6 * eNorm h : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ eNorm z + 6 * eNorm h)
      have h2 : (0 : ℝ) ≤ ((eNorm s + 2 * eNorm k : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ eNorm s + 2 * eNorm k)
      nlinarith
    have : (17 : ℤ) * (eNorm s + 2 * eNorm k) ≤ 70 := by
      have h17 : ((17 * (eNorm s + 2 * eNorm k) : ℤ) : ℝ) ≤ 70 := by
        push_cast at this ⊢; linarith
      exact_mod_cast h17
    omega
  -- Rule out eNorm z + 6 * eNorm h = 7 (forces s = k = h = 0 and eNorm z = 7, impossible for det4 = (4, 0))
  have hsc1_le6 : eNorm z + 6 * eNorm h ≤ 6 := by
    by_contra h7
    have heq7 : eNorm z + 6 * eNorm h = 7 := by omega
    have hsc2_0 : eNorm s + 2 * eNorm k = 0 := by
      have h2 : (0 : ℝ) ≤ ((eNorm s + 2 * eNorm k : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ eNorm s + 2 * eNorm k)
      have hle0 : ((eNorm s + 2 * eNorm k : ℤ) : ℝ) ≤ 0 := by
        have h7r : ((eNorm z + 6 * eNorm h : ℤ) : ℝ) = 7 := by exact_mod_cast heq7
        nlinarith
      have : eNorm s + 2 * eNorm k ≤ 0 := by exact_mod_cast hle0
      omega
    have hns0 : eNorm s = 0 := by omega
    have hnk0 : eNorm k = 0 := by omega
    have eNorm_zero_iff (p : Five.E ℤ) (hp : eNorm p = 0) : p = (0, 0) := by
      obtain ⟨u, w⟩ := p
      obtain ⟨h1, h2⟩ := eNorm_bound (u, w) 0 (le_of_eq hp)
      have : u = 0 := by nlinarith
      have : w = 0 := by nlinarith
      simp_all
    have hs0 : s = (0, 0) := eNorm_zero_iff s hns0
    have hk0 : k = (0, 0) := eNorm_zero_iff k hnk0
    have hh0 : h = (0, 0) := by
      by_cases h1 : eNorm h = 0
      · exact eNorm_zero_iff h h1
      · have : eNorm h = 1 := by omega
        have : eNorm z = 1 := by omega
        -- Check all eNorm z = 1, eNorm h = 1 have det4 ≠ (4, 0):
        -- Actually eNorm(z^2 + 6 h^2) has normSq |z^2 + 6 h^2| ≥ 6 - 1 = 5 > 4!
        have hz_n : normSq (Five.eval t z) = 1 := by rw [normSq_eval_t]; exact_mod_cast ‹eNorm z = 1›
        have hh_n : normSq (Five.eval t h) = 1 := by rw [normSq_eval_t]; exact_mod_cast ‹eNorm h = 1›
        have hdet_c : Five.eval t (det4 v) = Five.eval t z ^ 2 + 6 * Five.eval t h ^ 2 := by
          simp only [det4, hcv, hs0, hk0, Character.add, eval_eMul]
          have h0 : Five.eval t (0, 0) = 0 := by simp [Five.eval]
          have h6 : Five.eval t (6, 0) = 6 := by simp [Five.eval]
          rw [h0, h6]; ring
        rw [hdet] at hdet_c
        have h4 : Five.eval t (4, 0) = 4 := by simp [Five.eval]
        rw [h4] at hdet_c
        have hnorm4 : ‖(4 : ℂ)‖ = 4 := by norm_num
        have hnz1 : ‖Five.eval t z ^ 2‖ = 1 := by
          rw [norm_pow, Complex.sq_norm, hz_n]
        have hnh6 : ‖(6 : ℂ) * Five.eval t h ^ 2‖ = 6 := by
          rw [norm_mul, norm_pow, Complex.sq_norm, hh_n, show ‖(6 : ℂ)‖ = 6 by norm_num]
          ring
        have h6eq : (6 : ℂ) * Five.eval t h ^ 2 = 4 - Five.eval t z ^ 2 := by
          linear_combination -hdet_c
        have hle := norm_sub_le (4 : ℂ) (Five.eval t z ^ 2)
        rw [← h6eq, hnh6, hnorm4, hnz1] at hle
        linarith
    have hdet_z : Five.eval t z ^ 2 = 4 := by
      have hdet_c : Five.eval t (det4 v) = Five.eval t z ^ 2 := by
        simp only [det4, hcv, hs0, hk0, hh0, Character.add, eval_eMul]
        have h0 : Five.eval t (0, 0) = 0 := by simp [Five.eval]
        rw [h0]; ring
      rw [hdet] at hdet_c
      have h4 : Five.eval t (4, 0) = 4 := by simp [Five.eval]
      rw [h4] at hdet_c
      exact hdet_c.symm
    have hz7 : eNorm z = 7 := by
      have hh0n : eNorm h = 0 := by rw [hh0]; rfl
      omega
    have hnsq := congrArg normSq hdet_z
    rw [map_pow, normSq_eval_t, show normSq (4 : ℂ) = 16 by norm_num] at hnsq
    have hz7r : (eNorm z : ℝ) = 7 := by exact_mod_cast hz7
    rw [hz7r] at hnsq
    norm_num at hnsq
  -- Now h ∈ eNormLe 1, k ∈ eNormLe 2, s ∈ eNormLe 4, z ∈ eNormLe 6!
  have hh_mem : h ∈ eNormLe 1 := mem_eNormLe (by norm_num) (by omega)
  have hk_mem : k ∈ eNormLe 2 := mem_eNormLe (by norm_num) (by omega)
  have hs_mem : s ∈ eNormLe 4 := mem_eNormLe (by norm_num) (by omega)
  have hz_mem : z ∈ eNormLe 6 := mem_eNormLe (by norm_num) (by omega)
  have hall := List.all_eq_true.mp checkSmallAll_ok h hh_mem
  have hall := List.all_eq_true.mp hall k hk_mem
  have hall := List.all_eq_true.mp hall s hs_mem
  have hcond1 : ¬ (eNorm s + 2 * eNorm k > 4) := by omega
  simp only [hcond1, ↓reduceIte] at hall
  have hall := List.all_eq_true.mp hall z hz_mem
  have hcond2 : ¬ (eNorm z + 6 * eNorm h > 6) := by omega
  simp only [hcond2, ↓reduceIte, Bool.not_eq_true'] at hall
  -- Now show isSmallCandidate z s k h = !(smallCoeffs.contains v)
  have hrem_sq : 3 * (score v).2 * (score v).2 ≤ (7 - (score v).1) * (7 - (score v).1) := by
    have hr : ((score v).2 : ℝ) * Real.sqrt 3 ≤ (7 - (score v).1 : ℝ) := by
      rw [hsc]; dsimp only; push_cast at hF ⊢; linarith
    have hnn : (0 : ℝ) ≤ (score v).2 * Real.sqrt 3 := by
      rw [hsc]; exact mul_nonneg (by exact_mod_cast (by omega : 0 ≤ eNorm s + 2 * eNorm k)) (Real.sqrt_nonneg _)
    have hsq : (((score v).2 : ℝ) * Real.sqrt 3) ^ 2 ≤ ((7 - (score v).1 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hnn hr 2
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
    have hsq' : ((3 * (score v).2 * (score v).2 : ℤ) : ℝ) ≤
        (((7 - (score v).1) * (7 - (score v).1) : ℤ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hsq'
  rcases v with ⟨⟨u0, u1⟩, ⟨v0, v1⟩, ⟨w0, w1⟩, ⟨h0, h1⟩⟩
  rcases z with ⟨x, y⟩; rcases s with ⟨i, j⟩; rcases k with ⟨p, q⟩; rcases h with ⟨h0', h1'⟩
  simp only [coords, Prod.mk.injEq] at hcv
  rcases hcv with ⟨⟨hx, hy⟩, ⟨hi, hj⟩, ⟨hp, hq⟩, ⟨hd, hD⟩⟩
  subst hx hy hi hj hp hq hd hD
  have hcheck : isSmallCandidate (2 * u0 - v1 - w1 + h0 + h1, 2 * u1 + v0 + v1 + w0 + w1 - h0)
      (v0 + w0 - h1, v1 + w1 + h0 + h1) (v0 - w0, v1 - w1) (h0, h1) =
      !(smallCoeffs.contains ((u0, u1), (v0, v1), (w0, w1), (h0, h1))) := by
    unfold isSmallCandidate
    have hv02 : v0 + w0 - h1 + h1 + (v0 - w0) = 2 * v0 := by ring
    have hw02 : v0 + w0 - h1 + h1 - (v0 - w0) = 2 * w0 := by ring
    have hv12 : v1 + w1 + h0 + h1 - h0 - h1 + (v1 - w1) = 2 * v1 := by ring
    have hw12 : v1 + w1 + h0 + h1 - h0 - h1 - (v1 - w1) = 2 * w1 := by ring
    have hu02 : 2 * u0 - v1 - w1 + h0 + h1 + v1 + w1 - h0 - h1 = 2 * u0 := by ring
    have hu12 : 2 * u1 + v0 + v1 + w0 + w1 - h0 - v0 - v1 - w0 - w1 + h0 = 2 * u1 := by ring
    have hmod (n : ℤ) : (2 * n) % 2 = 0 := Int.mul_emod_right 2 n
    have hdiv (n : ℤ) : (2 * n) / 2 = n := Int.mul_ediv_cancel_left n (by norm_num)
    simp only [hv02, hw02, hv12, hw12, hmod, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte, hdiv, hu02, hu12]
    have hcond : decide (0 ≤ 7 - (score ((u0, u1), (v0, v1), (w0, w1), (h0, h1))).1 ∧
        3 * (score ((u0, u1), (v0, v1), (w0, w1), (h0, h1))).2 *
          (score ((u0, u1), (v0, v1), (w0, w1), (h0, h1))).2 ≤
          (7 - (score ((u0, u1), (v0, v1), (w0, w1), (h0, h1))).1) *
          (7 - (score ((u0, u1), (v0, v1), (w0, w1), (h0, h1))).1) ∧
        det4 ((u0, u1), (v0, v1), (w0, w1), (h0, h1)) = (4, 0)) = true := by
      rw [decide_eq_true_eq]
      exact ⟨by rw [hsc]; omega, hrem_sq, hdet⟩
    rw [hcond, Bool.true_and]
  rw [hcheck] at hall
  simp only [Bool.not_eq_false', List.contains_iff_mem] at hall
  exact hall

/-- Negation of `Four ℤ` negates `evalSym`. -/
lemma evalSym_neg (v : Five.Four ℤ) :
    evalSym (-v) = ⟨-(evalSym v).a, -(evalSym v).b, -(evalSym v).c, -(evalSym v).d⟩ := by
  rcases v with ⟨⟨u0, u1⟩, ⟨v0, v1⟩, ⟨w0, w1⟩, ⟨h0, h1⟩⟩
  apply same <;> simp [evalSym, Character.eval, combine, Five.eval] <;> ring

/-- Complete classification of small elements (`F_sym ≤ 7/2`) in `ρSym(Γ)`. -/
theorem small_elements (g : Γ) (hF : F (ρSym g) ≤ 7 / 2) :
    ρSym g = idM ∨ ρSym g = matASym ∨ ρSym g = adj matASym ∨
      ρSym g = matBSym ∨ ρSym g = adj matBSym := by
  obtain ⟨w, rfl⟩ := Five.represented g
  have hev := ρSym_val_eq_eval w
  have hdet : det4 (Five.coeff w) = (4, 0) :=
    (det_evalSym_eq_one_iff _).mp (hev ▸ ρSym_det (val r s w))
  have hmem : Five.coeff w ∈ smallCoeffs :=
    small_four_classification (Five.coeff w) hdet (by rw [← hev]; linarith)
  have hneg_rule (w₀ : Word) (h : Five.coeff w = -Five.coeff w₀) : False := by
    have hm : ρSym (val r s w) =
        ⟨-(ρSym (val r s w₀)).a, -(ρSym (val r s w₀)).b,
         -(ρSym (val r s w₀)).c, -(ρSym (val r s w₀)).d⟩ := by
      rw [hev, h, evalSym_neg, ← ρSym_val_eq_eval w₀]
    have hprod : ρSym (val r s w * (val r s w₀)⁻¹) = ⟨-1, 0, 0, -1⟩ := by
      rw [ρSym_mul, ρSym_inv, hm]
      have hdet0 := ρSym_det (val r s w₀)
      simp only [Character.det] at hdet0
      apply same <;> simp only [adj, Character.mul]
      · linear_combination -hdet0
      · ring
      · ring
      · linear_combination -hdet0
    have hsq : Character.mul (ρSym (val r s w * (val r s w₀)⁻¹))
        (ρSym (val r s w * (val r s w₀)⁻¹)) = idM := by
      rw [hprod]; apply same <;> simp [Character.mul, idM, diag, idM]
    have hid := ρSym_sq_eq_one _ hsq
    rw [hprod] at hid
    have ha := congrArg Mat.a hid
    dsimp [idM, diag] at ha
    norm_num at ha
  simp only [smallCoeffs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map] at hmem
  rcases hmem with (h | h | h | h | h) | ⟨u, hu, hu_eq⟩
  · left; rw [hev, h, ← ρSym_val_eq_eval []]; exact ρSym_one
  · right; left; rw [hev, h, ← ρSym_val_eq_eval [a]]
    simp [val, ev, letter, ρSym_gen_a]
  · right; right; left; rw [hev, h, ← ρSym_val_eq_eval [A]]
    simp [val, ev, letter, ρSym_inv, ρSym_gen_a]
  · right; right; right; left; rw [hev, h, ← ρSym_val_eq_eval [b]]
    simp [val, ev, letter, ρSym_gen_b]
  · right; right; right; right; rw [hev, h, ← ρSym_val_eq_eval [B]]
    simp [val, ev, letter, ρSym_inv, ρSym_gen_b]
  · rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact False.elim (hneg_rule [] hu_eq.symm)
    · exact False.elim (hneg_rule [a] hu_eq.symm)
    · exact False.elim (hneg_rule [A] hu_eq.symm)
    · exact False.elim (hneg_rule [b] hu_eq.symm)
    · exact False.elim (hneg_rule [B] hu_eq.symm)

/-- `F (ρSym g) = 2` iff `ρSym g = idM`, and `2 ≤ F (ρSym g)` for all `g`. -/
lemma two_le_F_ρSym (g : Γ) : 2 ≤ F (ρSym g) := by
  have hdet := ρSym_det g
  simp only [Character.det] at hdet
  have h1 : 1 = normSq ((ρSym g).a * (ρSym g).d - (ρSym g).b * (ρSym g).c) := by
    rw [hdet, map_one]
  -- Wait: F m = |a|^2 + |b|^2 + |c|^2 + |d|^2 ≥ 2|ad - bc| = 2!
  have hle : ‖(ρSym g).a * (ρSym g).d - (ρSym g).b * (ρSym g).c‖ ≤
      ‖(ρSym g).a‖ * ‖(ρSym g).d‖ + ‖(ρSym g).b‖ * ‖(ρSym g).c‖ := by
    calc ‖(ρSym g).a * (ρSym g).d - (ρSym g).b * (ρSym g).c‖
        ≤ ‖(ρSym g).a * (ρSym g).d‖ + ‖(ρSym g).b * (ρSym g).c‖ := norm_sub_le _ _
      _ = ‖(ρSym g).a‖ * ‖(ρSym g).d‖ + ‖(ρSym g).b‖ * ‖(ρSym g).c‖ := by rw [norm_mul, norm_mul]
  rw [hdet, norm_one] at hle
  have hF : F (ρSym g) = ‖(ρSym g).a‖ ^ 2 + ‖(ρSym g).b‖ ^ 2 + ‖(ρSym g).c‖ ^ 2 + ‖(ρSym g).d‖ ^ 2 := by
    simp only [F, Boundary.sq, Complex.sq_norm]; ring
  nlinarith [sq_nonneg (‖(ρSym g).a‖ - ‖(ρSym g).d‖), sq_nonneg (‖(ρSym g).b‖ - ‖(ρSym g).c‖)]

lemma F_ρSym_eq_two_iff (g : Γ) : F (ρSym g) = 2 ↔ ρSym g = idM := by
  constructor
  · intro hF
    rcases small_elements g (by linarith) with h | h | h | h | h
    · exact h
    all_goals
      exfalso
      have hsc : F (ρSym g) = (1 + 3 * Real.sqrt 3) / 2 := by
        have h1 : F (evalSym (Five.coeff [a])) = (1 + 3 * Real.sqrt 3) / 2 := by
          have := F_evalSym (Five.coeff [a])
          have hs : score (Five.coeff [a]) = (1, 3) := by decide +kernel
          rw [hs] at this; norm_num at this; linarith
        have h2 : F (evalSym (Five.coeff [A])) = (1 + 3 * Real.sqrt 3) / 2 := by
          have := F_evalSym (Five.coeff [A])
          have hs : score (Five.coeff [A]) = (1, 3) := by decide +kernel
          rw [hs] at this; norm_num at this; linarith
        have h3 : F (evalSym (Five.coeff [b])) = (1 + 3 * Real.sqrt 3) / 2 := by
          have := F_evalSym (Five.coeff [b])
          have hs : score (Five.coeff [b]) = (1, 3) := by decide +kernel
          rw [hs] at this; norm_num at this; linarith
        have h4 : F (evalSym (Five.coeff [B])) = (1 + 3 * Real.sqrt 3) / 2 := by
          have := F_evalSym (Five.coeff [B])
          have hs : score (Five.coeff [B]) = (1, 3) := by decide +kernel
          rw [hs] at this; norm_num at this; linarith
        first
        | (rw [h, ← show ρSym (val r s [a]) = matASym by simp [val, ev, letter, ρSym_gen_a],
              ρSym_val_eq_eval]; exact h1)
        | (rw [h, ← show ρSym (val r s [A]) = adj matASym by simp [val, ev, letter, ρSym_inv, ρSym_gen_a],
              ρSym_val_eq_eval]; exact h2)
        | (rw [h, ← show ρSym (val r s [b]) = matBSym by simp [val, ev, letter, ρSym_gen_b],
              ρSym_val_eq_eval]; exact h3)
        | (rw [h, ← show ρSym (val r s [B]) = adj matBSym by simp [val, ev, letter, ρSym_inv, ρSym_gen_b],
              ρSym_val_eq_eval]; exact h4)
      have hsq3 : (1 : ℝ) < Real.sqrt 3 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
  · intro h
    rw [h]
    simp [F, Boundary.sq, idM, diag]
    norm_num

end M036.Sym
end
