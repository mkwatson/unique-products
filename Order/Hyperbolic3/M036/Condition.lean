module
public import Order.Hyperbolic3.M036.Faithfulness
public import Order.Hyperbolic3.M036.Algebra

/-!
# Symmetric-to-diagonal condition number bound (`F (ρSym g) ≤ (7 / 4) * F (Rep.ρ g)`)

Constructs the complex orthogonal matrix `S = [[x, -y], [y, x]]` (`x² + y² = 1`) diagonalizing
`matASym`, proves the 5-line operator-norm bound `F (S * M * S⁻¹) ≤ (r + v)² * F M` where
`r = ‖x‖² + ‖y‖²` and `v = √(r² - 1)`, derives `√21 * (2 r² - 1) = 3 √3` directly from the
parallelogram law on `matASym = (t / 2) I + ((l - μ) / 2) (S diag(1, -1) S⁻¹)`, and applies
`Boundary.condition` to prove `∀ g : Γ, F (ρSym g) ≤ (7 / 4) * F (Rep.ρ g)`.
-/

@[expose] public section
noncomputable section

namespace M036.Condition

open Proof Proof.L Witness.M44 Boundary Complex Character
open M036.Rep M036.Sym M036.Dirichlet

/-- Polar square root in `ℂ` (pure `Real.sqrt`, zero complex `sqrt`). -/
lemma exists_csqrt (z : ℂ) : ∃ s : ℂ, s ^ 2 = z := by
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
      have hnn : 0 ≤ u * Real.sqrt ((r - z.re) / 2) :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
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
      have hnn : 0 ≤ Real.sqrt ((r + z.re) / 2) * v :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      dsimp [u]; split_ifs with him
      · nlinarith
      · nlinarith

/-- Operator-norm bound for a complex orthogonal matrix `S = [[x, -y], [y, x]]` (`x² + y² = 1`):
`sq (act S u) ≤ (r + v) * sq u` where `r = |x|² + |y|²` and `v = √(r² - 1)`. -/
lemma ortho_op_sq (x y : ℂ) (hxy : x ^ 2 + y ^ 2 = 1) (u : Vec) :
    let S : Mat := ⟨x, -y, y, x⟩
    let r : ℝ := normSq x + normSq y
    let v : ℝ := Real.sqrt (r ^ 2 - 1)
    Boundary.sq (Boundary.act S u) ≤ (r + v) * Boundary.sq u := by
  intro S r v
  have hr_ge : 1 ≤ r := by
    have h1 : (1 : ℝ) = ‖x ^ 2 + y ^ 2‖ := by rw [hxy, norm_one]
    have h2 : ‖x ^ 2 + y ^ 2‖ ≤ ‖x ^ 2‖ + ‖y ^ 2‖ := norm_add_le _ _
    rw [norm_pow, norm_pow, Complex.sq_norm, Complex.sq_norm] at h2
    dsimp [r]; linarith
  have hv_sq : v ^ 2 = r ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hv_nn : 0 ≤ v := Real.sqrt_nonneg _
  let w : ℂ := starRingEnd ℂ x * (-y) + starRingEnd ℂ y * x
  have hw_nsq : normSq w = r ^ 2 - 1 := by
    have h1 : normSq (x ^ 2 + y ^ 2) = 1 := by rw [hxy, map_one]
    rcases x with ⟨xr, xi⟩; rcases y with ⟨yr, yi⟩
    simp only [w, r, normSq_apply, _root_.sq, add_re, add_im, mul_re, mul_im,
      neg_re, neg_im, conj_re, conj_im] at h1 ⊢
    linear_combination -h1
  have hexp : Boundary.sq (Boundary.act S u) =
      r * Boundary.sq u + 2 * (w * starRingEnd ℂ u.1 * u.2).re := by
    rcases x with ⟨xr, xi⟩; rcases y with ⟨yr, yi⟩; rcases u with ⟨⟨u1r, u1i⟩, ⟨u2r, u2i⟩⟩
    simp only [S, r, w, Boundary.sq, Boundary.act, normSq_apply, add_re, add_im, mul_re, mul_im,
      neg_re, neg_im, conj_re, conj_im]
    ring
  have hre : (w * starRingEnd ℂ u.1 * u.2).re ≤ v * ‖u.1‖ * ‖u.2‖ := by
    have h1 := Complex.re_le_norm (w * starRingEnd ℂ u.1 * u.2)
    rw [norm_mul, norm_mul, Complex.norm_conj] at h1
    have hwn : ‖w‖ = v := by
      have hsq : ‖w‖ ^ 2 = v ^ 2 := by rw [Complex.sq_norm, hw_nsq, hv_sq]
      nlinarith [norm_nonneg w, hv_nn]
    rw [hwn] at h1; exact h1
  have hamgm : 2 * (‖u.1‖ * ‖u.2‖) ≤ Boundary.sq u := by
    simp only [Boundary.sq, ← Complex.sq_norm]
    nlinarith [sq_nonneg (‖u.1‖ - ‖u.2‖)]
  rw [hexp]
  nlinarith [mul_le_mul_of_nonneg_left hamgm hv_nn]

/-- Conjugating any `M` by `S = [[x, -y], [y, x]]` (`x² + y² = 1`) scales `F` by at most `(r + v)²`. -/
lemma F_conj_ortho (x y : ℂ) (hxy : x ^ 2 + y ^ 2 = 1) (M : Mat) :
    let S : Mat := ⟨x, -y, y, x⟩
    let r : ℝ := normSq x + normSq y
    let v : ℝ := Real.sqrt (r ^ 2 - 1)
    F (Character.mul S (Character.mul M (adj S))) ≤ (r + v) ^ 2 * F M := by
  intro S r v
  have hr_ge : 1 ≤ r := by
    have h1 : (1 : ℝ) = ‖x ^ 2 + y ^ 2‖ := by rw [hxy, norm_one]
    have h2 : ‖x ^ 2 + y ^ 2‖ ≤ ‖x ^ 2‖ + ‖y ^ 2‖ := norm_add_le _ _
    rw [norm_pow, norm_pow, Complex.sq_norm, Complex.sq_norm] at h2
    dsimp [r]; linarith
  have hrv_nn : 0 ≤ r + v := add_nonneg (by linarith) (Real.sqrt_nonneg _)
  -- Step 1: F (S * N) ≤ (r + v) * F N (apply ortho_op_sq to the two columns of N)
  have hleft (N : Mat) : F (Character.mul S N) ≤ (r + v) * F N := by
    have hc1 := ortho_op_sq x y hxy (N.a, N.c)
    have hc2 := ortho_op_sq x y hxy (N.b, N.d)
    have hF1 : F (Character.mul S N) =
        Boundary.sq (Boundary.act S (N.a, N.c)) + Boundary.sq (Boundary.act S (N.b, N.d)) := by
      simp only [F, Boundary.sq, Boundary.act, Character.mul]; ring
    have hF2 : F N = Boundary.sq (N.a, N.c) + Boundary.sq (N.b, N.d) := by
      simp only [F, Boundary.sq]; ring
    rw [hF1, hF2]; linarith
  -- Step 2: F (N * adj S) ≤ (r + v) * F N (apply ortho_op_sq with (x, y) to the two rows of N)
  have hright (N : Mat) : F (Character.mul N (adj S)) ≤ (r + v) * F N := by
    have h1 := ortho_op_sq x y hxy (N.a, N.b)
    have h2 := ortho_op_sq x y hxy (N.c, N.d)
    have hF1 : F (Character.mul N (adj S)) =
        Boundary.sq (Boundary.act S (N.a, N.b)) +
        Boundary.sq (Boundary.act S (N.c, N.d)) := by
      simp only [F, Boundary.sq, Boundary.act, Character.mul, adj, S]
      congr 1 <;> congr 1 <;> congr 1 <;> ring
    rw [hF1]; unfold F; linarith
  calc F (Character.mul S (Character.mul M (adj S)))
      ≤ (r + v) * F (Character.mul M (adj S)) := hleft _
    _ ≤ (r + v) * ((r + v) * F M) := mul_le_mul_of_nonneg_left (hright M) hrv_nn
    _ = (r + v) ^ 2 * F M := by ring

/-- Exact Frobenius norm of `S * diag(1, -1) * S⁻¹` for complex orthogonal `S = [[x, -y], [y, x]]`. -/
lemma F_ortho_diag (x y : ℂ) (hxy : x ^ 2 + y ^ 2 = 1) :
    let S : Mat := ⟨x, -y, y, x⟩
    let r : ℝ := normSq x + normSq y
    F (Character.mul S (Character.mul (diag 1 (-1)) (adj S))) = 4 * r ^ 2 - 2 := by
  intro S r
  have h1 : normSq (x ^ 2 + y ^ 2) = 1 := by rw [hxy, map_one]
  rcases x with ⟨xr, xi⟩; rcases y with ⟨yr, yi⟩
  simp only [S, r, F, Boundary.sq, Character.mul, diag, adj, normSq_apply, _root_.sq,
    add_re, add_im, mul_re, mul_im, neg_re, neg_im, one_re, one_im, zero_re, zero_im] at h1 ⊢
  linear_combination -2 * h1

/-- Exact symmetric-to-diagonal condition-number bound: `F (ρSym g) ≤ (7 / 4) * F (Rep.ρ g)`. -/
theorem sym_le_seven_fourths_diag (g : Γ) :
    F (ρSym g) ≤ (7 / 4 : ℝ) * F (Rep.ρ g) := by
  -- Construct orthogonal S = [[x, -y], [y, x]] diagonalizing matASym
  let δ : ℂ := (l - μ) / 2
  have hδ_ne : δ ≠ 0 := by
    dsimp [δ]; exact div_ne_zero (sub_ne_zero.mpr l_ne_μ) two_ne_zero
  have hδ_sq : δ ^ 2 = (t - 5) / 4 := by
    have h1 : (l - μ) ^ 2 = t ^ 2 - 4 := by
      linear_combination (l + μ + t) * l_add_μ - 4 * l_mul_μ
    dsimp [δ]; linear_combination (1 / 4 : ℂ) * h1 + (1 / 4 : ℂ) * t_sq
  have hαβ : α ^ 2 + β ^ 2 = δ ^ 2 := by
    have hd : Character.det matASym = 1 := by
      rw [← ρSym_gen_a]; exact ρSym_det _
    simp only [matASym, Character.det] at hd
    linear_combination -hd + (1 / 4 : ℂ) * t_sq - hδ_sq
  have hδα_ne : δ - α ≠ 0 := by
    intro h0
    have hαeq : α = δ := by linear_combination -h0
    have hβ0 : β ^ 2 = 0 := by linear_combination hαβ - (α + δ) * hαeq
    have hβz : β = 0 := sq_eq_zero_iff.mp hβ0
    have hα0 : α = 0 := by
      have : normSq β = 0 := by rw [hβz, map_zero]
      have hnb : normSq β = 2 * normSq α := by
        simp only [β, α, normSq_apply]
        have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        nlinarith
      have hna : normSq α = 0 := by linarith
      exact normSq_eq_zero.mp hna
    have hα2 := congrArg Complex.re α_sq
    rw [hα0] at hα2
    simp [Rep.t] at hα2
    norm_num at hα2
  obtain ⟨s, hs⟩ := exists_csqrt (2 * δ * (δ - α))
  have hs_ne : s ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hs
    exact mul_ne_zero (mul_ne_zero two_ne_zero hδ_ne) hδα_ne hs.symm
  let x : ℂ := β / s
  let y : ℂ := (δ - α) / s
  have hxy : x ^ 2 + y ^ 2 = 1 := by
    dsimp [x, y]
    rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hs_ne), hs]
    linear_combination hαβ
  let S : Mat := ⟨x, -y, y, x⟩
  have hSdet : Character.det S = 1 := by
    dsimp [S, Character.det]; linear_combination hxy
  have hSinv : Character.mul S (adj S) = idM := by
    simp only [Character.det] at hSdet
    apply same <;> simp only [Character.mul, adj, idM, diag]
    · linear_combination hSdet
    · ring
    · ring
    · linear_combination hSdet
  have hSinvL : Character.mul (adj S) S = idM := by
    simp only [Character.det] at hSdet
    apply same <;> simp only [Character.mul, adj, idM, diag]
    · linear_combination hSdet
    · ring
    · ring
    · linear_combination hSdet
  have hSA : Character.mul matASym S = Character.mul S matA := by
    have hl : t / 2 + δ = l := by dsimp [δ]; linear_combination -(1 / 2 : ℂ) * l_add_μ
    have hμ : t / 2 - δ = μ := by dsimp [δ]; linear_combination -(1 / 2 : ℂ) * l_add_μ
    apply same <;> simp only [matASym, matA, S, Character.mul, diag, mul_zero, add_zero, zero_add]
    · dsimp [x, y]; field_simp [hs_ne]; rw [← hl]; ring
    · dsimp [x, y]; field_simp [hs_ne]; rw [← hμ]; dsimp only [δ] at hαβ ⊢; linear_combination 2 * hαβ
    · dsimp [x, y]; field_simp [hs_ne]; rw [← hl]; dsimp only [δ] at hαβ ⊢; linear_combination 2 * hαβ
    · dsimp [x, y]; field_simp [hs_ne]; rw [← hμ]; ring
  -- Compute B' = adj S * matBSym * S: symmetric, trace t, det 1, tr(matA * B') = 1 - t
  let B' := Character.mul (adj S) (Character.mul matBSym S)
  have hB'_sym : B'.b = B'.c := by
    dsimp [B', adj, S, matBSym, Character.mul]; ring
  have hB'_det : Character.det B' = 1 := by
    have hdB : Character.det matBSym = 1 := by rw [← ρSym_gen_b]; exact ρSym_det _
    have hdS' : Character.det (adj S) = 1 := by
      simp only [adj, Character.det] at hSdet ⊢; linear_combination hSdet
    dsimp [B']; rw [det_mul, det_mul, hdS', hdB, hSdet, one_mul, one_mul]
  have hB'_tr : tr B' = t := by
    have htrB : tr matBSym = t := by simp [tr, matBSym]
    have hid_r (Z : Mat) : Character.mul Z idM = Z := by apply same <;> simp [idM, diag, Character.mul]
    dsimp [B']
    rw [Character.cycle, Character.assoc, hSinv, hid_r, htrB]
  have hAB'_tr : tr (Character.mul matA B') = 1 - t := by
    have hAB_sym : tr (Character.mul matASym matBSym) = 1 - t := basisSym.xy
    have hA_eq : matA = Character.mul (adj S) (Character.mul matASym S) := by
      rw [hSA, ← Character.assoc, hSinvL, Character.id_left]
    calc tr (Character.mul matA B')
        = tr (Character.mul (Character.mul (adj S) (Character.mul matASym S))
            (Character.mul (adj S) (Character.mul matBSym S))) := by rw [hA_eq]
      _ = tr (Character.mul (adj S) (Character.mul (Character.mul matASym matBSym) S)) := by
            congr 1
            calc Character.mul (Character.mul (adj S) (Character.mul matASym S))
                  (Character.mul (adj S) (Character.mul matBSym S))
                = Character.mul (adj S) (Character.mul matASym
                    (Character.mul (Character.mul S (adj S)) (Character.mul matBSym S))) := by
                  simp only [Character.assoc]
              _ = Character.mul (adj S) (Character.mul matASym (Character.mul matBSym S)) := by
                  rw [hSinv, Character.id_left]
              _ = Character.mul (adj S) (Character.mul (Character.mul matASym matBSym) S) := by
                  simp only [Character.assoc]
      _ = tr (Character.mul (Character.mul matASym matBSym) (Character.mul S (adj S))) := by
            rw [Character.cycle, Character.assoc]
      _ = 1 - t := by
            rw [hSinv]
            have hid_r (Z : Mat) : Character.mul Z idM = Z := by apply same <;> simp [idM, diag, Character.mul]
            rw [hid_r, hAB_sym]
  -- By Boundary.align, B'.a = b0, B'.d = t - b0, and B'.b * B'.c = c0²
  have htr_ref : l * b0 + μ * (t - b0) = 1 - t := by
    have h1 := b0_eq
    linear_combination h1
  have hAB'_eq : l * B'.a + μ * B'.d = l * b0 + μ * (t - b0) := by
    rw [htr_ref, ← hAB'_tr]
    simp [tr, Character.mul, matA, diag]
  obtain ⟨hBa, hBd, d, hd_ne, hBb, hBc⟩ :=
    Boundary.align l_ne_μ c0_ne_zero hB'_det (by linear_combination -c0_sq) hB'_tr hAB'_eq
  have hd_sq : d ^ 2 = 1 := by
    have heq : d * c0 = c0 / d := by
      rw [← hBb, hB'_sym]
      exact (eq_div_iff hd_ne).mpr (by linear_combination hBc)
    have h1 : d ^ 2 * c0 = c0 := by
      have := congrArg (· * d) heq
      field_simp [hd_ne] at this
      linear_combination this
    exact mul_right_cancel₀ c0_ne_zero (by linear_combination h1)
  -- Either d = 1 (so B' = matB) or d = -1 (so B' = diag(1,-1) * matB * diag(1,-1))
  let Dsign : Mat := if d = 1 then idM else diag 1 (-1)
  have hDsign_inv : Character.mul Dsign Dsign = idM := by
    dsimp [Dsign]; split_ifs
    · apply same <;> simp [idM, diag, Character.mul]
    · apply same <;> simp [idM, diag, Character.mul]
  have hDsign_A : Character.mul Dsign (Character.mul matA Dsign) = matA := by
    dsimp [Dsign]; split_ifs
    · apply same <;> simp [idM, diag, matA, Character.mul]
    · apply same <;> simp [diag, matA, Character.mul]
  have hDsign_B : Character.mul Dsign (Character.mul matB Dsign) = B' := by
    have hd_cases : d = 1 ∨ d = -1 := by
      have : (d - 1) * (d + 1) = 0 := by linear_combination hd_sq
      rcases mul_eq_zero.mp this with h1 | h2
      · left; exact sub_eq_zero.mp h1
      · right; linear_combination h2
    dsimp [Dsign]; split_ifs with h1
    · rw [h1, one_mul] at hBb hBc
      apply same <;> simp [idM, diag, matB, Character.mul, hBa, hBd, hBb, hBc]
    · have hdm : d = -1 := hd_cases.resolve_left h1
      rw [hdm] at hBb hBc
      have hBc' : B'.c = -c0 := by linear_combination -hBc
      apply same <;> simp [diag, matB, Character.mul, hBa, hBd, hBb, hBc']
  -- Therefore for EVERY g ∈ Γ, ρSym g = S * (Dsign * Rep.ρ g * Dsign) * adj S!
  have hρ_mul (u w : Γ) : Rep.ρ (u * w) = Character.mul (Rep.ρ u) (Rep.ρ w) :=
    Rep.ρ_mul_mat u w
  have hconj_all : ∀ g' : Γ,
      ρSym g' = Character.mul S (Character.mul (Character.mul Dsign (Character.mul (Rep.ρ g') Dsign)) (adj S)) := by
    intro g'
    let H : Subgroup Γ := {
      carrier := {u : Γ | ρSym u = Character.mul S
        (Character.mul (Character.mul Dsign (Character.mul (Rep.ρ u) Dsign)) (adj S))}
      one_mem' := by
        change ρSym 1 = _
        rw [ρSym_one, ρ_one]
        have hid_l (Z : Mat) : Character.mul idM Z = Z := Character.id_left Z
        rw [hid_l, hDsign_inv, hid_l, hSinv]
      mul_mem' := by
        intro u w hu hw
        change ρSym (u * w) = _
        rw [ρSym_mul, hρ_mul, hu, hw]
        calc Character.mul
              (Character.mul S (Character.mul (Character.mul Dsign (Character.mul (Rep.ρ u) Dsign)) (adj S)))
              (Character.mul S (Character.mul (Character.mul Dsign (Character.mul (Rep.ρ w) Dsign)) (adj S)))
            = Character.mul S (Character.mul (Character.mul Dsign (Character.mul (Rep.ρ u) Dsign))
                (Character.mul (Character.mul (adj S) S)
                  (Character.mul (Character.mul Dsign (Character.mul (Rep.ρ w) Dsign)) (adj S)))) := by
              simp only [Character.assoc]
          _ = Character.mul S (Character.mul Dsign (Character.mul (Rep.ρ u)
                (Character.mul (Character.mul Dsign Dsign) (Character.mul (Rep.ρ w) (Character.mul Dsign (adj S)))))) := by
              rw [hSinvL, Character.id_left]; simp only [Character.assoc]
          _ = Character.mul S (Character.mul (Character.mul Dsign
                (Character.mul (Character.mul (Rep.ρ u) (Rep.ρ w)) Dsign)) (adj S)) := by
              rw [hDsign_inv, Character.id_left]; simp only [Character.assoc]
      inv_mem' := by
        intro u hu
        change ρSym u⁻¹ = _
        have h1 : Character.mul (ρSym u) (ρSym u⁻¹) = idM := by
          rw [← ρSym_mul, mul_inv_cancel, ρSym_one]
        have h2 : Character.mul (ρSym u)
            (Character.mul S (Character.mul (Character.mul Dsign (Character.mul (Rep.ρ u⁻¹) Dsign)) (adj S))) = idM := by
          rw [hu]
          calc Character.mul
                (Character.mul S (Character.mul (Character.mul Dsign (Character.mul (Rep.ρ u) Dsign)) (adj S)))
                (Character.mul S (Character.mul (Character.mul Dsign (Character.mul (Rep.ρ u⁻¹) Dsign)) (adj S)))
              = Character.mul S (Character.mul Dsign (Character.mul (Rep.ρ u)
                  (Character.mul (Character.mul Dsign Dsign)
                    (Character.mul (Rep.ρ u⁻¹) (Character.mul Dsign (adj S)))))) := by
                have hstep : Character.mul (adj S) S = idM := hSinvL
                calc _ = Character.mul S (Character.mul (Character.mul Dsign (Character.mul (Rep.ρ u) Dsign))
                      (Character.mul (Character.mul (adj S) S)
                        (Character.mul (Character.mul Dsign (Character.mul (Rep.ρ u⁻¹) Dsign)) (adj S)))) := by
                      simp only [Character.assoc]
                  _ = _ := by rw [hstep, Character.id_left]; simp only [Character.assoc]
            _ = Character.mul S (Character.mul Dsign (Character.mul (Character.mul (Rep.ρ u) (Rep.ρ u⁻¹))
                  (Character.mul Dsign (adj S)))) := by
                rw [hDsign_inv, Character.id_left]; simp only [Character.assoc]
            _ = idM := by
                rw [← hρ_mul, mul_inv_cancel, ρ_one, Character.id_left,
                  ← Character.assoc Dsign, hDsign_inv, Character.id_left, hSinv]
        have h3 := congrArg (Character.mul (ρSym u⁻¹)) (h1.trans h2.symm)
        rw [← Character.assoc, ← Character.assoc, ← ρSym_mul, inv_mul_cancel, ρSym_one,
          Character.id_left, Character.id_left] at h3
        exact h3
    }
    change g' ∈ H
    apply PresentedGroup.generated_by
    intro i
    change ρSym (gen r Witness.M44.s i) =
      Character.mul S (Character.mul (Character.mul Dsign
        (Character.mul (Rep.ρ (gen r Witness.M44.s i)) Dsign)) (adj S))
    cases i
    · rw [ρSym_gen_a, ρ_gen_a, hDsign_A, ← Character.assoc, ← hSA, Character.assoc, hSinv]
      apply same <;> simp [idM, diag, Character.mul]
    · rw [ρSym_gen_b, ρ_gen_b, hDsign_B]
      dsimp [B']
      calc matBSym = Character.mul idM (Character.mul matBSym idM) := by
            apply same <;> simp [idM, diag, Character.mul]
        _ = Character.mul (Character.mul S (adj S)) (Character.mul matBSym (Character.mul S (adj S))) := by
            rw [hSinv]
        _ = Character.mul S (Character.mul (Character.mul (adj S) (Character.mul matBSym S)) (adj S)) := by
            simp only [Character.assoc]
  -- Bound F (ρSym g) ≤ (r + v)² * F (Rep.ρ g)
  let r : ℝ := normSq x + normSq y
  let v : ℝ := Real.sqrt (r ^ 2 - 1)
  have hFD : F (Character.mul Dsign (Character.mul (Rep.ρ g) Dsign)) = F (Rep.ρ g) := by
    dsimp [Dsign]; split_ifs
    · simp [F, Boundary.sq, idM, diag, Character.mul]
    · simp [F, Boundary.sq, diag, Character.mul, normSq_neg]
  have hFle : F (ρSym g) ≤ (r + v) ^ 2 * F (Rep.ρ g) := by
    rw [hconj_all g, ← hFD]
    exact F_conj_ortho x y hxy _
  -- Now prove √21 * (2 r² - 1) = 3 √3 and apply Boundary.condition!
  have hA_decomp : matASym =
      let J := Character.mul S (Character.mul (diag 1 (-1)) (adj S))
      ⟨t / 2 + δ * J.a, δ * J.b, δ * J.c, t / 2 + δ * J.d⟩ := by
    have hdiag : matA = ⟨t / 2 + δ * 1, 0, 0, t / 2 + δ * (-1)⟩ := by
      apply same <;> simp only [matA, diag, δ]
      · linear_combination (1 / 2 : ℂ) * l_add_μ
      · linear_combination (1 / 2 : ℂ) * l_add_μ
    have h1 : matASym = Character.mul S (Character.mul matA (adj S)) := by
      rw [← Character.assoc, ← hSA, Character.assoc, hSinv]
      apply same <;> simp [idM, diag, Character.mul]
    rw [h1, hdiag]
    have hS1 := congrArg Mat.a hSinv; have hS2 := congrArg Mat.b hSinv
    have hS3 := congrArg Mat.c hSinv; have hS4 := congrArg Mat.d hSinv
    simp only [Character.mul, adj, idM, diag] at hS1 hS2 hS3 hS4
    apply same <;> simp only [Character.mul, diag, adj, S]
    · linear_combination (t / 2) * hS1
    · linear_combination (t / 2) * hS2
    · linear_combination (t / 2) * hS3
    · linear_combination (t / 2) * hS4
  have hFA_J : F matASym = 1 / 2 + normSq δ * (4 * r ^ 2 - 2) := by
    let J := Character.mul S (Character.mul (diag 1 (-1)) (adj S))
    have hJtr : J.d = -J.a := by dsimp [J, S, adj, diag, Character.mul]; ring
    have hFJ : F J = 4 * r ^ 2 - 2 := F_ortho_diag x y hxy
    have ht2 : normSq (t / 2) = 1 / 4 := by
      have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      simp [normSq_apply, Rep.t]; linarith
    have hpara (u w : ℂ) : normSq (u + w) + normSq (u - w) = 2 * normSq u + 2 * normSq w := by
      rw [normSq_add, normSq_sub]; ring
    rw [hA_decomp]
    change F ⟨t / 2 + δ * J.a, δ * J.b, δ * J.c, t / 2 + δ * J.d⟩ = _
    rw [hJtr]
    have hsub : t / 2 + δ * -J.a = t / 2 - δ * J.a := by ring
    rw [hsub]
    simp only [F, Boundary.sq]
    have hp := hpara (t / 2) (δ * J.a)
    rw [normSq_mul] at hp
    rw [normSq_mul, normSq_mul]
    have hFJ' : normSq J.a + normSq J.b + normSq J.c + normSq J.d = 4 * r ^ 2 - 2 := by
      simp only [F, Boundary.sq] at hFJ; linarith
    rw [hJtr, normSq_neg] at hFJ'
    linear_combination hp + 2 * ht2 + normSq δ * hFJ'
  have hFA_val : F matASym = (1 + 3 * Real.sqrt 3) / 2 := by
    have h1 := F_evalSym (Five.coeff [a])
    have hs : score (Five.coeff [a]) = (1, 3) := by decide +kernel
    rw [hs] at h1
    have h2 : evalSym (Five.coeff [a]) = matASym := by
      rw [← ρSym_val_eq_eval [a]]; simp [val, ev, letter, ρSym_gen_a]
    rw [h2] at h1; norm_num at h1; linarith
  have hδ_nsq : normSq δ = Real.sqrt 21 / 4 := by
    have hns : normSq (δ ^ 2) = 21 / 16 := by
      rw [hδ_sq]
      have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      simp [normSq_apply, Rep.t]; linarith
    rw [map_pow] at hns
    have hnn : 0 ≤ normSq δ := normSq_nonneg _
    have hsq : (normSq δ) ^ 2 = (Real.sqrt 21 / 4) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith
    nlinarith [Real.sqrt_nonneg 21]
  have hcond_eq : Real.sqrt 21 * (2 * r ^ 2 - 1) = 3 * Real.sqrt 3 := by
    rw [hFA_val, hδ_nsq] at hFA_J; linarith
  have hr_ge : 1 ≤ r := by
    have h1 : (1 : ℝ) = ‖x ^ 2 + y ^ 2‖ := by rw [hxy, norm_one]
    have h2 : ‖x ^ 2 + y ^ 2‖ ≤ ‖x ^ 2‖ + ‖y ^ 2‖ := norm_add_le _ _
    rw [norm_pow, norm_pow, Complex.sq_norm, Complex.sq_norm] at h2
    dsimp [r]; linarith
  have h21_lo : (4.58 : ℝ) < Real.sqrt 21 := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 4.58 by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3_hi : Real.sqrt 3 < (1.733 : ℝ) := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 1.733 by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h74 : (r + v) ^ 2 < 7 / 4 :=
    Boundary.condition r v (Real.sqrt 21) (Real.sqrt 3) (by linarith) (Real.sqrt_nonneg _)
      h21_lo h3_hi hcond_eq (Real.sq_sqrt (by nlinarith))
  have hFg_nn : 0 ≤ F (Rep.ρ g) := add_nonneg (positive _) (positive _)
  nlinarith

end M036.Condition
end
