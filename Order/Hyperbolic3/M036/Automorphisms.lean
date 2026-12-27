module
public import Order.Hyperbolic3.M036.Representation

/-!
# Automorphisms of `Γ` and partner/normalizer changes of frame

Unconditionally discharges:
1. Item 9 (`H.powers`): the diagonal normalizer `σ : Γ ≃* Γ` (`a ↦ a, b ↦ a⁻² b⁻¹ a⁻¹`)
   and all integer powers `σ^k` with `R v = (v.1, (-l)^k * v.2)`.
2. Item 8 (partner rigidity, replacing hyperbolic covolume): explicit automorphisms
   `swap`, `inv`, `sigma`, `tau` (certified by `Proof.cert` in `Γ`) and a `decide +kernel`
   table showing all 48 short words in `Partners.pairs` carry a `Boundary.Change` to `a`.
-/

@[expose] public section
noncomputable section
namespace M036.Auto

open Complex Proof Proof.L Witness.M44 Boundary Character M036.Rep

/-! ## Word substitution and `PresentedGroup` endomorphisms via `Proof.cert` -/

/-- Substitute words for the two generators `a, b` (with inverses via `back`). -/
def substWord (wa wb : Word) : Word → Word
  | [] => []
  | a :: w => wa ++ substWord wa wb w
  | b :: w => wb ++ substWord wa wb w
  | A :: w => back wa ++ substWord wa wb w
  | B :: w => back wb ++ substWord wa wb w

lemma ev_substWord {H : Type} [Group H] (f : Bool → H) (wa wb : Word) (w : Word) :
    ev f (substWord wa wb w) =
      ev (fun i => if i then ev f wb else ev f wa) w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    cases c <;> simp [substWord, ev_cat, ev, letter, ev_back, ih]

/-- Build an endomorphism `Γ →* Γ` from generator words `wa, wb` and `Proof.cert` scripts
checking the two relators. -/
def mkEndo (wa wb : Word) (pr ps : Script)
    (hr : Proof.cert r s (substWord wa wb r) [] [] pr = true)
    (hs : Proof.cert r s (substWord wa wb s) [] [] ps = true) : Γ →* Γ :=
  PresentedGroup.toGroup (f := fun i => cond i (val r s wb) (val r s wa)) (by
    intro w hw
    have he : FreeGroup.lift (fun i => cond i (val r s wb) (val r s wa)) ∘ FreeGroup.of =
        (fun i => cond i (val r s wb) (val r s wa)) := by
      funext i; exact FreeGroup.lift_apply_of
    rcases (show w = ev FreeGroup.of r ∨ w = ev FreeGroup.of s by
      simpa [Proof.rels] using hw) with rfl | rfl
    · rw [ev_map, he]
      have hsub : ev (fun i => cond i (val r s wb) (val r s wa)) r =
          ev (gen r s) (substWord wa wb r) := by
        simpa [val, Bool.cond_eq_ite] using (ev_substWord (gen r s) wa wb r).symm
      rw [hsub]
      have h := Proof.cert_spec r s hr
      simpa [val, ev] using h
    · rw [ev_map, he]
      have hsub : ev (fun i => cond i (val r s wb) (val r s wa)) s =
          ev (gen r s) (substWord wa wb s) := by
        simpa [val, Bool.cond_eq_ite] using (ev_substWord (gen r s) wa wb s).symm
      rw [hsub]
      have h := Proof.cert_spec r s hs
      simpa [val, ev] using h)

lemma mkEndo_gen_a (wa wb : Word) (pr ps : Script) (hr hs) :
    mkEndo wa wb pr ps hr hs (gen r s false) = val r s wa := by
  change PresentedGroup.toGroup _ (PresentedGroup.of false) = _
  rw [PresentedGroup.toGroup.of]
  rfl

lemma mkEndo_gen_b (wa wb : Word) (pr ps : Script) (hr hs) :
    mkEndo wa wb pr ps hr hs (gen r s true) = val r s wb := by
  change PresentedGroup.toGroup _ (PresentedGroup.of true) = _
  rw [PresentedGroup.toGroup.of]
  rfl

lemma mkEndo_val (wa wb : Word) (pr ps : Script) (hr hs) (w : Word) :
    mkEndo wa wb pr ps hr hs (val r s w) = val r s (substWord wa wb w) := by
  have he : mkEndo wa wb pr ps hr hs ∘ gen r s =
      (fun i => if i then val r s wb else val r s wa) := by
    funext i
    cases i
    · exact mkEndo_gen_a wa wb pr ps hr hs
    · exact mkEndo_gen_b wa wb pr ps hr hs
  unfold val
  rw [ev_map, he]
  exact (ev_substWord (gen r s) wa wb w).symm

/-- Two endomorphisms of `Γ` agree if they agree on the two generators `a` and `b`. -/
lemma endo_ext {φ ψ : Γ →* Γ}
    (ha : φ (gen r s false) = ψ (gen r s false))
    (hb : φ (gen r s true) = ψ (gen r s true)) : φ = ψ := by
  apply MonoidHom.ext
  intro x
  change x ∈ φ.eqLocus ψ
  apply PresentedGroup.generated_by
  intro i
  cases i
  · exact ha
  · exact hb

/-- Build an automorphism `Γ ≃* Γ` from mutually inverse endomorphisms checked on generators. -/
def mkAuto (φ ψ : Γ →* Γ)
    (l_a : ψ (φ (gen r s false)) = gen r s false)
    (l_b : ψ (φ (gen r s true)) = gen r s true)
    (r_a : φ (ψ (gen r s false)) = gen r s false)
    (r_b : φ (ψ (gen r s true)) = gen r s true) : Γ ≃* Γ where
  toFun := φ
  invFun := ψ
  left_inv x := congrArg (fun f => f x) (endo_ext (φ := ψ.comp φ) (ψ := MonoidHom.id Γ) l_a l_b)
  right_inv x := congrArg (fun f => f x) (endo_ext (φ := φ.comp ψ) (ψ := MonoidHom.id Γ) r_a r_b)
  map_mul' := φ.map_mul

/-! ## The four basic automorphisms: `swap`, `inv`, `sigma`, `tau` -/

def swapHom : Γ →* Γ :=
  mkEndo [b] [a] [(0, 0)] [(6, 197), (1, 64)] (by decide +kernel) (by decide +kernel)

def swapAuto : Γ ≃* Γ :=
  mkAuto swapHom swapHom
    (by simp [swapHom, mkEndo_gen_a, mkEndo_gen_b, val, ev, letter])
    (by simp [swapHom, mkEndo_gen_a, mkEndo_gen_b, val, ev, letter])
    (by simp [swapHom, mkEndo_gen_a, mkEndo_gen_b, val, ev, letter])
    (by simp [swapHom, mkEndo_gen_a, mkEndo_gen_b, val, ev, letter])

def invHom : Γ →* Γ :=
  mkEndo [A] [B] [(0, 5)] [(0, 139)] (by decide +kernel) (by decide +kernel)

def invAuto : Γ ≃* Γ :=
  mkAuto invHom invHom
    (by simp [invHom, mkEndo_gen_a, val, ev, letter])
    (by simp [invHom, mkEndo_gen_b, val, ev, letter])
    (by simp [invHom, mkEndo_gen_a, val, ev, letter])
    (by simp [invHom, mkEndo_gen_b, val, ev, letter])

def sigmaHom : Γ →* Γ :=
  mkEndo [a] [A, A, B, A]
    [(0, 65), (0, 201), (0, 69)]
    [(17, 5), (15, 136), (10, 5), (4, 129), (0, 4)]
    (by decide +kernel) (by decide +kernel)

def siginvHom : Γ →* Γ :=
  mkEndo [a] [A, B, A, A]
    [(1, 65), (1, 201), (0, 70)]
    [(16, 5), (14, 136), (9, 5), (3, 129), (0, 3)]
    (by decide +kernel) (by decide +kernel)

def sigmaAuto : Γ ≃* Γ :=
  mkAuto sigmaHom siginvHom
    (by simp [sigmaHom, siginvHom, mkEndo_gen_a, val, ev, letter])
    (by
      rw [show sigmaHom (gen r s true) = val r s [A, A, B, A] from mkEndo_gen_b ..,
        siginvHom, mkEndo_val]
      have h : Proof.cert r s (substWord [a] [A, B, A, A] [A, A, B, A]) [] [b] [] = true := by
        decide +kernel
      simpa [val, ev, letter] using Proof.cert_spec r s h)
    (by simp [sigmaHom, siginvHom, mkEndo_gen_a, val, ev, letter])
    (by
      rw [show siginvHom (gen r s true) = val r s [A, B, A, A] from mkEndo_gen_b ..,
        sigmaHom, mkEndo_val]
      have h : Proof.cert r s (substWord [a] [A, A, B, A] [A, B, A, A]) [] [b] [] = true := by
        decide +kernel
      simpa [val, ev, letter] using Proof.cert_spec r s h)

def tauHom : Γ →* Γ :=
  mkEndo [a, b] [A, B, A]
    [(1, 201), (0, 70)]
    [(12, 5), (6, 129), (2, 4)]
    (by decide +kernel) (by decide +kernel)

def tauinvHom : Γ →* Γ :=
  mkEndo [A, B] [b, a, a]
    [(0, 132), (1, 0)]
    [(10, 64), (4, 197), (0, 73)]
    (by decide +kernel) (by decide +kernel)

def tauAuto : Γ ≃* Γ :=
  mkAuto tauHom tauinvHom
    (by
      rw [show tauHom (gen r s false) = val r s [a, b] from mkEndo_gen_a ..,
        tauinvHom, mkEndo_val]
      have h : Proof.cert r s (substWord [A, B] [b, a, a] [a, b]) [] [a] [] = true := by
        decide +kernel
      simpa [val, ev, letter] using Proof.cert_spec r s h)
    (by
      rw [show tauHom (gen r s true) = val r s [A, B, A] from mkEndo_gen_b ..,
        tauinvHom, mkEndo_val]
      have h : Proof.cert r s (substWord [A, B] [b, a, a] [A, B, A]) [] [b] [] = true := by
        decide +kernel
      simpa [val, ev, letter] using Proof.cert_spec r s h)
    (by
      rw [show tauinvHom (gen r s false) = val r s [A, B] from mkEndo_gen_a ..,
        tauHom, mkEndo_val]
      have h : Proof.cert r s (substWord [a, b] [A, B, A] [A, B]) [] [a] [] = true := by
        decide +kernel
      simpa [val, ev, letter] using Proof.cert_spec r s h)
    (by
      rw [show tauinvHom (gen r s true) = val r s [b, a, a] from mkEndo_gen_b ..,
        tauHom, mkEndo_val]
      have h : Proof.cert r s (substWord [a, b] [A, B, A] [b, a, a]) [] [b] [] = true := by
        decide +kernel
      simpa [val, ev, letter] using Proof.cert_spec r s h)

/-! ## `AutoChange`: reusable covariant transformations of `Boundary.Model` -/

/-- An automorphism of `Γ` paired with a covariant `Vec → Vec` transformation scaling `‖wedge‖`. -/
structure AutoChange (M : Model) where
  σ : Γ ≃* Γ
  R : Vec → Vec
  cov : ∀ k v, atG M (σ k) (R v) = R (atG M k v)
  c : ℝ
  pos : 0 < c
  det : ∀ x y, ‖wedge (R x) (R y)‖ = c * ‖wedge x y‖

namespace AutoChange

variable {M : Model}

def id : AutoChange M where
  σ := MulEquiv.refl Γ
  R := _root_.id
  cov _ _ := rfl
  c := 1
  pos := one_pos
  det _ _ := by simp

def comp (B A : AutoChange M) : AutoChange M where
  σ := A.σ.trans B.σ
  R := B.R ∘ A.R
  cov k v := by
    change atG M (B.σ (A.σ k)) (B.R (A.R v)) = B.R (A.R (atG M k v))
    rw [B.cov, A.cov]
  c := B.c * A.c
  pos := mul_pos B.pos A.pos
  det x y := by
    change ‖wedge (B.R (A.R x)) (B.R (A.R y))‖ = B.c * A.c * ‖wedge x y‖
    rw [B.det, A.det, mul_assoc]

def toChange (A : AutoChange M) {g h : Γ} (hgh : A.σ g = h) : Change M g h where
  σ := A.σ
  send := hgh
  R := A.R
  cov := A.cov
  c := A.c
  pos := A.pos
  det := A.det

/-- Build `AutoChange` from a `ℂ`-linear matrix action `R = act P` with `det P ≠ 0`
checking covariance on the two generators `a, b`. -/
def ofMatrix (hρ : M.ρ = Rep.ρ) (σ : Γ ≃* Γ) (P : Mat) (hP : Character.det P ≠ 0)
    (ha : Character.mul (Rep.ρ (σ (gen r s false))) P = Character.mul P matA)
    (hb : Character.mul (Rep.ρ (σ (gen r s true))) P = Character.mul P matB) :
    AutoChange M where
  σ := σ
  R := Boundary.act P
  cov := by
    intro k
    have hmem : k ∈ ({x : Γ | ∀ v, atG M (σ x) (Boundary.act P v) =
        Boundary.act P (atG M x v)} : Set Γ) := by
      let S : Subgroup Γ := {
        carrier := {x : Γ | ∀ v, atG M (σ x) (Boundary.act P v) =
            Boundary.act P (atG M x v)}
        one_mem' := by intro v; simp [map_one]
        mul_mem' := by
          intro x y hx hy v
          rw [map_mul, at_mul, at_mul, hy, hx]
        inv_mem' := by
          intro x hx v
          have h1 := hx (atG M x⁻¹ v)
          rw [← at_mul, mul_inv_cancel, at_one] at h1
          have h2 := congrArg (atG M (σ x⁻¹)) h1
          rw [← at_mul, ← map_mul, inv_mul_cancel, map_one, at_one] at h2
          exact h2.symm
      }
      change k ∈ S
      apply PresentedGroup.generated_by
      intro i v
      change Boundary.act (M.ρ (σ (gen r s i))) (Boundary.act P v) =
        Boundary.act P (Boundary.act (M.ρ (gen r s i)) v)
      rw [hρ]
      have hact (X Y : Mat) (u : Vec) :
          Boundary.act X (Boundary.act Y u) = Boundary.act (Character.mul X Y) u := by
        apply Prod.ext <;> dsimp [Boundary.act, Character.mul] <;> ring
      rw [hact, hact]
      cases i
      · rw [ρ_gen_a, ha]
      · rw [ρ_gen_b, hb]
    exact hmem
  c := ‖Character.det P‖
  pos := norm_pos_iff.mpr hP
  det x y := by
    have hw : wedge (Boundary.act P x) (Boundary.act P y) = Character.det P * wedge x y := by
      dsimp [wedge, Boundary.act, Character.det]; ring
    rw [hw, norm_mul]

/-- Complex conjugation on vectors and matrices. -/
def conjVec (v : Vec) : Vec := (starRingEnd ℂ v.1, starRingEnd ℂ v.2)

def conjMat (m : Mat) : Mat :=
  ⟨starRingEnd ℂ m.a, starRingEnd ℂ m.b, starRingEnd ℂ m.c, starRingEnd ℂ m.d⟩

lemma act_conjMat (m : Mat) (v : Vec) :
    Boundary.act (conjMat m) (conjVec v) = conjVec (Boundary.act m v) := by
  apply Prod.ext <;> simp [Boundary.act, conjMat, conjVec]

lemma wedge_conjVec (x y : Vec) :
    wedge (conjVec x) (conjVec y) = starRingEnd ℂ (wedge x y) := by
  simp [wedge, conjVec]

/-- Build `AutoChange` from an antilinear action `R v = act P (conjVec v)`. -/
def ofConjMatrix (hρ : M.ρ = Rep.ρ) (σ : Γ ≃* Γ) (P : Mat) (hP : Character.det P ≠ 0)
    (ha : Character.mul (Rep.ρ (σ (gen r s false))) P = Character.mul P (conjMat matA))
    (hb : Character.mul (Rep.ρ (σ (gen r s true))) P = Character.mul P (conjMat matB)) :
    AutoChange M where
  σ := σ
  R v := Boundary.act P (conjVec v)
  cov := by
    intro k
    let S : Subgroup Γ := {
      carrier := {x : Γ | ∀ v, atG M (σ x) (Boundary.act P (conjVec v)) =
          Boundary.act P (conjVec (atG M x v))}
      one_mem' := by intro v; simp [map_one]
      mul_mem' := by
        intro x y hx hy v
        rw [map_mul, at_mul, at_mul, hy, hx]
      inv_mem' := by
        intro x hx v
        have h1 := hx (atG M x⁻¹ v)
        rw [← at_mul, mul_inv_cancel, at_one] at h1
        have h2 := congrArg (atG M (σ x⁻¹)) h1
        rw [← at_mul, ← map_mul, inv_mul_cancel, map_one, at_one] at h2
        exact h2.symm
    }
    change k ∈ S
    apply PresentedGroup.generated_by
    intro i v
    change Boundary.act (M.ρ (σ (gen r s i))) (Boundary.act P (conjVec v)) =
      Boundary.act P (conjVec (Boundary.act (M.ρ (gen r s i)) v))
    rw [hρ, ← act_conjMat]
    have hact (X Y : Mat) (u : Vec) :
        Boundary.act X (Boundary.act Y u) = Boundary.act (Character.mul X Y) u := by
      apply Prod.ext <;> dsimp [Boundary.act, Character.mul] <;> ring
    rw [hact, hact]
    cases i
    · rw [ρ_gen_a, ha]
    · rw [ρ_gen_b, hb]
  c := ‖Character.det P‖
  pos := norm_pos_iff.mpr hP
  det x y := by
    have hw : wedge (Boundary.act P (conjVec x)) (Boundary.act P (conjVec y)) =
        Character.det P * starRingEnd ℂ (wedge x y) := by
      rw [← wedge_conjVec]
      dsimp [wedge, Boundary.act, Character.det]; ring
    rw [hw, norm_mul, Complex.norm_conj]

/-- Inner conjugation `x ↦ g * x * g⁻¹` as an `AutoChange`. -/
def conjChange (g : Γ) : AutoChange M where
  σ := MulAut.conj g
  R := atG M g
  cov k v := by
    change atG M (g * k * g⁻¹) (atG M g v) = atG M g (atG M k v)
    rw [← at_mul, mul_assoc, inv_mul_cancel, mul_one, at_mul]
  c := 1
  pos := one_pos
  det x y := by rw [one_mul, Boundary.preserve M]

end AutoChange

/-! ## Concrete `AutoChange` for `sigma`, `swap`, `inv`, `tau` and their inverses -/

section Concrete

private lemma t_sub_b0_eq : t - b0 = l ^ 3 * b0 :=
  Boundary.diagonal t_sq l_add_μ l_mul_μ l_ne_μ b0_eq

/-- Diagonal matrix `diag 1 (-l)` implementing `sigmaAuto`. -/
def matSigma : Mat := diag 1 (-l)

lemma det_matSigma : Character.det matSigma ≠ 0 := by
  simp only [matSigma, diag, Character.det, one_mul, zero_mul, sub_zero, neg_ne_zero]
  exact left_ne_zero_of_mul_eq_one l_mul_μ

lemma matSigma_a :
    Character.mul (Rep.ρ (sigmaAuto (gen r s false))) matSigma =
      Character.mul matSigma matA := by
  have h : sigmaAuto (gen r s false) = gen r s false := by
    change sigmaHom (gen r s false) = _
    simp [sigmaHom, mkEndo_gen_a, val, ev, letter]
  rw [h, ρ_gen_a]
  apply same <;> simp [matSigma, matA, diag, Character.mul]
  ring

lemma matSigma_b :
    Character.mul (Rep.ρ (sigmaAuto (gen r s true))) matSigma =
      Character.mul matSigma matB := by
  have h : sigmaAuto (gen r s true) = val r s [A, A, B, A] := by
    change sigmaHom (gen r s true) = _; exact mkEndo_gen_b ..
  rw [h]
  have hval : Rep.ρ (val r s [A, A, B, A]) =
      Character.mul (Character.mul (adj matA) (adj matA))
        (Character.mul (adj matB) (adj matA)) := by
    change Rep.ρ ((gen r s false)⁻¹ * ((gen r s false)⁻¹ * ((gen r s true)⁻¹ *
      ((gen r s false)⁻¹ * 1)))) = _
    simp only [mul_one, ρ_mul_mat, ρ_inv_mat, ρ_gen_a, ρ_gen_b, Character.assoc]
  rw [hval]
  have hn := Boundary.normalizer (c := c0) l_mul_μ t_sub_b0_eq
  have ha := congrArg Prod.fst hn
  have hb := congrArg (fun p => p.2.1) hn
  have hc := congrArg (fun p => p.2.2.1) hn
  have hd := congrArg (fun p => p.2.2.2) hn
  have hml : l * μ = 1 := l_mul_μ
  apply same
  · simp only [matSigma, matA, matB, diag, adj, Character.mul]
    linear_combination ha
  · simp only [matSigma, matA, matB, diag, adj, Character.mul]
    linear_combination (-l) * hb + c0 * hml
  · simp only [matSigma, matA, matB, diag, adj, Character.mul]
    linear_combination hc
  · simp only [matSigma, matA, matB, diag, adj, Character.mul]
    linear_combination (-l) * hd

/-- `AutoChange` for `sigmaAuto`, with `R v = (v.1, -l * v.2)`. -/
def sigmaChange {M : Model} (hρ : M.ρ = Rep.ρ) : AutoChange M :=
  AutoChange.ofMatrix hρ sigmaAuto matSigma det_matSigma (matSigma_a) (matSigma_b)

/-- Diagonal matrix `diag 1 (-μ)` implementing `sigmaAuto.symm`. -/
def matSiginv : Mat := diag 1 (-μ)

lemma det_matSiginv : Character.det matSiginv ≠ 0 := by
  simp only [matSiginv, diag, Character.det, one_mul, zero_mul, sub_zero, neg_ne_zero]
  exact right_ne_zero_of_mul_eq_one l_mul_μ

lemma matSiginv_cov {M : Model} (hρ : M.ρ = Rep.ρ) (k : Γ) (v : Vec) :
    atG M (sigmaAuto.symm k) (Boundary.act matSiginv v) =
      Boundary.act matSiginv (atG M k v) := by
  have h1 : Boundary.act matSigma (Boundary.act matSiginv v) = v := by
    apply Prod.ext <;> simp [Boundary.act, matSigma, matSiginv, diag]
    linear_combination v.2 * l_mul_μ
  have h2 : ∀ u, Boundary.act matSiginv (Boundary.act matSigma u) = u := by
    intro u
    apply Prod.ext <;> simp [Boundary.act, matSigma, matSiginv, diag]
    linear_combination u.2 * l_mul_μ
  have hc := (sigmaChange hρ).cov (sigmaAuto.symm k) (Boundary.act matSiginv v)
  simp only [sigmaChange, AutoChange.ofMatrix, MulEquiv.apply_symm_apply] at hc
  rw [h1] at hc
  have h3 := congrArg (Boundary.act matSiginv) hc
  rw [h2] at h3
  exact h3.symm

def siginvChange {M : Model} (hρ : M.ρ = Rep.ρ) : AutoChange M where
  σ := sigmaAuto.symm
  R := Boundary.act matSiginv
  cov := matSiginv_cov hρ
  c := ‖Character.det matSiginv‖
  pos := norm_pos_iff.mpr det_matSiginv
  det x y := by
    have hw : wedge (Boundary.act matSiginv x) (Boundary.act matSiginv y) =
        Character.det matSiginv * wedge x y := by
      dsimp [wedge, Boundary.act, Character.det]; ring
    rw [hw, norm_mul]

/-- Item 9: all integer powers of the diagonal normalizer. -/
theorem powers {M : Model} (hρ : M.ρ = Rep.ρ) (k : ℤ) :
    ∃ e : Change M (gen r s false) (gen r s false), ∃ d : ℂ,
      ‖d‖ = ‖l‖ ^ k ∧ ∀ v, e.R v = (v.1, d * v.2) := by
  have hpow_nat : ∀ n : ℕ, ∃ A : AutoChange M,
      A.σ (gen r s false) = gen r s false ∧
      ∀ v, A.R v = (v.1, (-l) ^ n * v.2) := by
    intro n
    induction n with
    | zero =>
      exact ⟨AutoChange.id, rfl, fun v => by simp [AutoChange.id]⟩
    | succ n ih =>
      obtain ⟨A, ha, hR⟩ := ih
      refine ⟨AutoChange.comp (sigmaChange hρ) A, ?_, ?_⟩
      · change sigmaAuto (A.σ (gen r s false)) = gen r s false
        rw [ha]
        change sigmaHom (gen r s false) = gen r s false
        simp [sigmaHom, mkEndo_gen_a, val, ev, letter]
      · intro v
        change Boundary.act matSigma (A.R v) = (v.1, (-l) ^ (n + 1) * v.2)
        rw [hR]
        apply Prod.ext <;> (simp [Boundary.act, matSigma, diag, pow_succ]; try ring)
  have hpow_neg : ∀ n : ℕ, ∃ A : AutoChange M,
      A.σ (gen r s false) = gen r s false ∧
      ∀ v, A.R v = (v.1, (-μ) ^ n * v.2) := by
    intro n
    induction n with
    | zero =>
      exact ⟨AutoChange.id, rfl, fun v => by simp [AutoChange.id]⟩
    | succ n ih =>
      obtain ⟨A, ha, hR⟩ := ih
      refine ⟨AutoChange.comp (siginvChange hρ) A, ?_, ?_⟩
      · change sigmaAuto.symm (A.σ (gen r s false)) = gen r s false
        rw [ha]
        change siginvHom (gen r s false) = gen r s false
        simp [siginvHom, mkEndo_gen_a, val, ev, letter]
      · intro v
        change Boundary.act matSiginv (A.R v) = (v.1, (-μ) ^ (n + 1) * v.2)
        rw [hR]
        apply Prod.ext <;> (simp [Boundary.act, matSiginv, diag, pow_succ]; try ring)
  cases k with
  | ofNat n =>
    obtain ⟨A, ha, hR⟩ := hpow_nat n
    refine ⟨A.toChange ha, (-l) ^ n, ?_, hR⟩
    simp
  | negSucc n =>
    obtain ⟨A, ha, hR⟩ := hpow_neg (n + 1)
    refine ⟨A.toChange ha, (-μ) ^ (n + 1), ?_, hR⟩
    have hμ : ‖μ‖ = ‖l‖⁻¹ := by
      have h1 := congrArg norm l_mul_μ
      rw [norm_mul, norm_one] at h1
      exact eq_inv_of_mul_eq_one_right h1
    simp [hμ, zpow_negSucc]

/-- Matrix `[[0, 1], [-1, 0]]` implementing `invAuto`. -/
def matInv : Mat := ⟨0, 1, -1, 0⟩

lemma det_matInv : Character.det matInv ≠ 0 := by
  simp [matInv, Character.det]

def invChange {M : Model} (hρ : M.ρ = Rep.ρ) : AutoChange M :=
  AutoChange.ofMatrix hρ invAuto matInv det_matInv
    (by
      have h : invAuto (gen r s false) = (gen r s false)⁻¹ := by
        change invHom (gen r s false) = _
        simp [invHom, mkEndo_gen_a, val, ev, letter]
      rw [h, ρ_inv_mat, ρ_gen_a]
      apply same <;> simp [matInv, matA, diag, adj, Character.mul])
    (by
      have h : invAuto (gen r s true) = (gen r s true)⁻¹ := by
        change invHom (gen r s true) = _
        simp [invHom, mkEndo_gen_b, val, ev, letter]
      rw [h, ρ_inv_mat, ρ_gen_b]
      apply same <;> simp [matInv, matB, adj, Character.mul])

/-- Matrix `[[c₀, λ - b₀], [λ - b₀, -c₀]]` implementing `swapAuto`. -/
def matSwap : Mat := ⟨c0, l - b0, l - b0, -c0⟩

lemma det_matSwap : Character.det matSwap ≠ 0 := by
  have hdet : Character.det matSwap = 4 - 2 * t := by
    simp only [matSwap, Character.det]
    have h1 : (l - b0) ^ 2 + c0 ^ 2 = 2 * t - 4 := by
      have hl2 : l ^ 2 = t * l - 1 := by linear_combination l * l_add_μ - l_mul_μ
      linear_combination c0_sq + hl2 - b0 * l_add_μ - b0_eq + t * l_add_μ + t_sq
    linear_combination -h1
  rw [hdet]
  intro h
  have hre := congrArg Complex.re h
  simp only [sub_re, re_ofNat, mul_re, im_ofNat, Rep.t, zero_mul, sub_zero, zero_re] at hre
  linarith

def swapChange {M : Model} (hρ : M.ρ = Rep.ρ) : AutoChange M :=
  AutoChange.ofMatrix hρ swapAuto matSwap det_matSwap
    (by
      have h : swapAuto (gen r s false) = gen r s true := by
        change swapHom (gen r s false) = _
        simp [swapHom, mkEndo_gen_a, val, ev, letter]
      rw [h, ρ_gen_b]
      have hl2 : l ^ 2 = t * l - 1 := by linear_combination l * l_add_μ - l_mul_μ
      apply same <;> simp only [matSwap, matA, matB, diag, Character.mul]
      · ring
      · linear_combination -c0_sq + b0 * l_add_μ - l_mul_μ
      · linear_combination c0_sq - hl2
      · linear_combination c0 * l_add_μ)
    (by
      have h : swapAuto (gen r s true) = gen r s false := by
        change swapHom (gen r s true) = _
        simp [swapHom, mkEndo_gen_b, val, ev, letter]
      rw [h, ρ_gen_a]
      have hl2 : l ^ 2 = t * l - 1 := by linear_combination l * l_add_μ - l_mul_μ
      apply same <;> simp only [matSwap, matA, matB, diag, Character.mul]
      · ring
      · linear_combination -c0_sq + hl2
      · linear_combination c0_sq - b0 * l_add_μ + l_mul_μ
      · linear_combination -c0 * l_add_μ)

/-! ### `tauChange` and `tauinvChange` via `Boundary.align` -/

private lemma conj_t : starRingEnd ℂ t = 1 - t := by
  apply Complex.ext <;> (simp [Rep.t]; try ring)

private lemma conj_l_add_μ : starRingEnd ℂ l + starRingEnd ℂ μ = 1 - t := by
  rw [← map_add, l_add_μ, conj_t]

private lemma conj_l_mul_μ : starRingEnd ℂ l * starRingEnd ℂ μ = 1 := by
  rw [← map_mul, l_mul_μ, map_one]

private lemma conj_l_ne_μ : starRingEnd ℂ l ≠ starRingEnd ℂ μ := by
  intro h
  exact l_ne_μ ((starRingEnd ℂ).injective h)

lemma exists_matTau :
    ∃ Q : Mat, Character.det Q ≠ 0 ∧
      Character.mul (Rep.ρ (tauAuto (gen r s false))) Q =
        Character.mul Q (AutoChange.conjMat matA) ∧
      Character.mul (Rep.ρ (tauAuto (gen r s true))) Q =
        Character.mul Q (AutoChange.conjMat matB) := by
  let l' := starRingEnd ℂ l
  let μ' := starRingEnd ℂ μ
  let t' := starRingEnd ℂ t
  let b0' := starRingEnd ℂ b0
  let c0' := starRingEnd ℂ c0
  let M1 := Character.mul matA matB
  let M2 := Character.mul (adj matA) (Character.mul (adj matB) (adj matA))
  have hτa : Rep.ρ (tauAuto (gen r s false)) = M1 := by
    have h : tauAuto (gen r s false) = val r s [a, b] := by
      change tauHom (gen r s false) = _; exact mkEndo_gen_a ..
    rw [h]
    change Rep.ρ (gen r s false * (gen r s true * 1)) = _
    simp [ρ_mul_mat, ρ_gen_a, ρ_gen_b, M1]
  have hτb : Rep.ρ (tauAuto (gen r s true)) = M2 := by
    have h : tauAuto (gen r s true) = val r s [A, B, A] := by
      change tauHom (gen r s true) = _; exact mkEndo_gen_b ..
    rw [h]
    change Rep.ρ ((gen r s false)⁻¹ * ((gen r s true)⁻¹ * ((gen r s false)⁻¹ * 1))) = _
    simp [ρ_mul_mat, ρ_inv_mat, ρ_gen_a, ρ_gen_b, M2]
  rw [hτa, hτb]
  -- Step 1: Diagonalize M1 via P0
  let P0 : Mat := ⟨l * c0, l * c0, l' - l * b0, μ' - l * b0⟩
  have hP0_det : Character.det P0 ≠ 0 := by
    have hd : Character.det P0 = l * c0 * (μ' - l') := by
      dsimp [P0, Character.det]; ring
    rw [hd]
    exact mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul_eq_one l_mul_μ) c0_ne_zero)
      (sub_ne_zero.mpr conj_l_ne_μ.symm)
  have hM1_tr : l * b0 + μ * (t - b0) = 1 - t := by
    have h := basisAB.xy
    simpa [matA, matB, diag, Character.mul, tr] using h
  have hl'_sq : l' ^ 2 = (1 - t) * l' - 1 := by
    linear_combination l' * conj_l_add_μ - conj_l_mul_μ
  have hμ'_sq : μ' ^ 2 = (1 - t) * μ' - 1 := by
    linear_combination μ' * conj_l_add_μ - conj_l_mul_μ
  have hM1_P0 : Character.mul M1 P0 = Character.mul P0 (AutoChange.conjMat matA) := by
    apply same <;>
      dsimp [M1, P0, matA, matB, diag, Character.mul, AutoChange.conjMat, l', μ'] <;>
      simp only [map_zero, mul_zero, zero_mul, add_zero, zero_add]
    · ring
    · ring
    · linear_combination (l * μ) * c0_sq - l_mul_μ + l' * hM1_tr - hl'_sq
    · linear_combination (l * μ) * c0_sq - l_mul_μ + μ' * hM1_tr - hμ'_sq
  -- Step 2: Form N = P0⁻¹ * M2 * P0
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
  let N : Mat := Character.mul P0inv (Character.mul M2 P0)
  have hN_det : Character.det N = 1 := by
    have hdetP : Character.det P0inv * Character.det P0 = 1 := by
      rw [← det_mul, hP0_inv_l]; simp [idM, diag, Character.det]
    have hdetM2 : Character.det M2 = 1 := by
      have h1 : Character.det (adj matA) = 1 := by
        have hx := basisAB.dx; simp only [adj, Character.det] at hx ⊢; linear_combination hx
      have h2 : Character.det (adj matB) = 1 := by
        have hy := basisAB.dy; simp only [adj, Character.det] at hy ⊢; linear_combination hy
      dsimp [M2]; rw [det_mul, det_mul, h1, h2]; ring
    dsimp [N]
    rw [det_mul, det_mul, hdetM2, one_mul, hdetP]
  have hN_tr : tr N = t' := by
    have hconj : tr N = tr M2 := by
      calc tr (Character.mul P0inv (Character.mul M2 P0))
          = tr (Character.mul (Character.mul M2 P0) P0inv) := Character.cycle ..
        _ = tr (Character.mul M2 (Character.mul P0 P0inv)) := by rw [Character.assoc]
        _ = tr (Character.mul M2 idM) := by rw [hP0_inv_r]
        _ = tr M2 := by rw [hid_r]
    rw [hconj]
    have htr2 : tr (Rep.ρ (val r s [A, B, A])) = Five.eval t (Five.tr (Five.coeff [A, B, A])) :=
      ρ_trace [A, B, A]
    have h2 : Rep.ρ (val r s [A, B, A]) = M2 := by
      change Rep.ρ ((gen r s false)⁻¹ * ((gen r s true)⁻¹ * ((gen r s false)⁻¹ * 1))) = _
      simp [ρ_mul_mat, ρ_inv_mat, ρ_gen_a, ρ_gen_b, M2]
    rw [h2] at htr2
    have hfc : Five.tr (Five.coeff [A, B, A]) = (1, -1) := by decide +kernel
    rw [htr2, hfc, show t' = 1 - t from conj_t]
    simp [Five.eval]; ring
  have hN_prod_tr : l' * N.a + μ' * N.d = l' * b0' + μ' * (t' - b0') := by
    have h1 : tr (Character.mul (AutoChange.conjMat matA) N) = tr (Character.mul M1 M2) := by
      have hA : AutoChange.conjMat matA = Character.mul P0inv (Character.mul M1 P0) := by
        rw [hM1_P0, ← Character.assoc, hP0_inv_l, Character.id_left]
      have hprod : Character.mul (AutoChange.conjMat matA) N =
          Character.mul P0inv (Character.mul (Character.mul M1 M2) P0) := by
        calc Character.mul (AutoChange.conjMat matA) N
            = Character.mul (Character.mul P0inv (Character.mul M1 P0))
                (Character.mul P0inv (Character.mul M2 P0)) := by rw [hA]
          _ = Character.mul P0inv (Character.mul (Character.mul M1 P0)
                (Character.mul P0inv (Character.mul M2 P0))) := Character.assoc ..
          _ = Character.mul P0inv (Character.mul M1
                (Character.mul P0 (Character.mul P0inv (Character.mul M2 P0)))) := by
                  rw [Character.assoc M1 P0]
          _ = Character.mul P0inv (Character.mul M1
                (Character.mul (Character.mul P0 P0inv) (Character.mul M2 P0))) := by
                  rw [← Character.assoc P0 P0inv]
          _ = Character.mul P0inv (Character.mul M1 (Character.mul M2 P0)) := by
                  rw [hP0_inv_r, Character.id_left]
          _ = Character.mul P0inv (Character.mul (Character.mul M1 M2) P0) := by
                  rw [← Character.assoc M1 M2 P0]
      rw [hprod]
      calc tr (Character.mul P0inv (Character.mul (Character.mul M1 M2) P0))
          = tr (Character.mul (Character.mul (Character.mul M1 M2) P0) P0inv) := Character.cycle ..
        _ = tr (Character.mul (Character.mul M1 M2) (Character.mul P0 P0inv)) := by
              rw [Character.assoc]
        _ = tr (Character.mul (Character.mul M1 M2) idM) := by rw [hP0_inv_r]
        _ = tr (Character.mul M1 M2) := by rw [hid_r]
    have h2 : tr (Character.mul M1 M2) = t := by
      have htr12 : tr (Rep.ρ (val r s [a, b, A, B, A])) =
          Five.eval t (Five.tr (Five.coeff [a, b, A, B, A])) := ρ_trace [a, b, A, B, A]
      have heq : Rep.ρ (val r s [a, b, A, B, A]) = Character.mul M1 M2 := by
        change Rep.ρ (gen r s false * (gen r s true * ((gen r s false)⁻¹ *
          ((gen r s true)⁻¹ * ((gen r s false)⁻¹ * 1))))) = _
        simp [ρ_mul_mat, ρ_inv_mat, ρ_gen_a, ρ_gen_b, M1, M2, Character.assoc]
      rw [heq] at htr12
      have hfc : Five.tr (Five.coeff [a, b, A, B, A]) = (0, 1) := by decide +kernel
      rw [htr12, hfc]
      simp [Five.eval]
    have h3 : l' * b0' + μ' * (t' - b0') = t := by
      have hc := congrArg (starRingEnd ℂ) hM1_tr
      simp only [map_add, map_mul, map_sub, map_one] at hc
      change l' * b0' + μ' * (t' - b0') = 1 - t' at hc
      rw [hc, show t' = 1 - t from conj_t]
      ring
    rw [h3, ← h2, ← h1]
    simp [AutoChange.conjMat, matA, diag, Character.mul, tr, l', μ']
  -- Step 3: Apply Boundary.align!
  have hc0'_ne : c0' ≠ 0 := by
    intro h
    exact c0_ne_zero ((starRingEnd ℂ).injective (by simpa [c0'] using h))
  have href : b0' * (t' - b0') - c0' ^ 2 = 1 := by
    have hc := congrArg (starRingEnd ℂ) c0_sq
    simp only [map_pow, map_sub, map_mul, map_one] at hc
    linear_combination -hc
  obtain ⟨hNa, hNd, d, hd_ne, hNb, hNc⟩ :=
    Boundary.align conj_l_ne_μ hc0'_ne hN_det href hN_tr hN_prod_tr
  -- Step 4: Q = P0 * diag d 1
  let D : Mat := diag d 1
  refine ⟨Character.mul P0 D, ?_, ?_, ?_⟩
  · rw [det_mul]
    have hdD : Character.det D = d := by simp [D, diag, Character.det]
    rw [hdD]
    exact mul_ne_zero hP0_det hd_ne
  · calc Character.mul M1 (Character.mul P0 D)
        = Character.mul (Character.mul M1 P0) D := (Character.assoc ..).symm
      _ = Character.mul (Character.mul P0 (AutoChange.conjMat matA)) D := by rw [hM1_P0]
      _ = Character.mul P0 (Character.mul (AutoChange.conjMat matA) D) := Character.assoc ..
      _ = Character.mul P0 (Character.mul D (AutoChange.conjMat matA)) := by
            congr 1; apply same <;> (simp [D, AutoChange.conjMat, matA, diag, Character.mul]; try ring)
      _ = Character.mul (Character.mul P0 D) (AutoChange.conjMat matA) := (Character.assoc ..).symm
  · have hM2P : Character.mul M2 P0 = Character.mul P0 N := by
      dsimp [N]
      rw [← Character.assoc, hP0_inv_r, Character.id_left]
    calc Character.mul M2 (Character.mul P0 D)
        = Character.mul (Character.mul M2 P0) D := (Character.assoc ..).symm
      _ = Character.mul (Character.mul P0 N) D := by rw [hM2P]
      _ = Character.mul P0 (Character.mul N D) := Character.assoc ..
      _ = Character.mul P0 (Character.mul D (AutoChange.conjMat matB)) := by
            congr 1
            apply same
            · dsimp [D, AutoChange.conjMat, matB, diag, Character.mul]; rw [hNa]; dsimp [b0']; ring
            · dsimp [D, AutoChange.conjMat, matB, diag, Character.mul]; rw [hNb]; dsimp [c0']; ring
            · dsimp [D, AutoChange.conjMat, matB, diag, Character.mul]; linear_combination hNc
            · dsimp [D, AutoChange.conjMat, matB, diag, Character.mul]; rw [hNd, map_sub]; dsimp [t', b0']; ring
      _ = Character.mul (Character.mul P0 D) (AutoChange.conjMat matB) := (Character.assoc ..).symm

def matTau : Mat := Classical.choose exists_matTau

lemma matTau_spec :
    Character.det matTau ≠ 0 ∧
      Character.mul (Rep.ρ (tauAuto (gen r s false))) matTau =
        Character.mul matTau (AutoChange.conjMat matA) ∧
      Character.mul (Rep.ρ (tauAuto (gen r s true))) matTau =
        Character.mul matTau (AutoChange.conjMat matB) :=
  Classical.choose_spec exists_matTau

def tauChange {M : Model} (hρ : M.ρ = Rep.ρ) : AutoChange M :=
  AutoChange.ofConjMatrix hρ tauAuto matTau matTau_spec.1 matTau_spec.2.1 matTau_spec.2.2

/-- Inverse of `tauChange`: `R' v = conjVec (act matTau⁻¹ v)`. -/
def matTauInv : Mat :=
  let δ := Character.det matTau
  ⟨matTau.d / δ, -matTau.b / δ, -matTau.c / δ, matTau.a / δ⟩

lemma det_matTauInv : Character.det matTauInv ≠ 0 := by
  have hδ := matTau_spec.1
  have h : Character.det matTauInv = (Character.det matTau)⁻¹ := by
    dsimp [matTauInv, Character.det]
    field_simp [hδ]
  rw [h]
  exact inv_ne_zero hδ

lemma tauinvChange_cov {M : Model} (hρ : M.ρ = Rep.ρ) (k : Γ) (v : Vec) :
    atG M (tauAuto.symm k) (AutoChange.conjVec (Boundary.act matTauInv v)) =
      AutoChange.conjVec (Boundary.act matTauInv (atG M k v)) := by
  have hδ := matTau_spec.1
  have hlr : ∀ u, Boundary.act matTau (Boundary.act matTauInv u) = u := by
    intro u
    apply Prod.ext <;> dsimp [Boundary.act, matTauInv] <;> field_simp [hδ] <;>
      dsimp [Character.det] <;> ring
  have hrl : ∀ u, Boundary.act matTauInv (Boundary.act matTau u) = u := by
    intro u
    apply Prod.ext <;> dsimp [Boundary.act, matTauInv] <;> field_simp [hδ] <;>
      dsimp [Character.det] <;> ring
  have hconj2 : ∀ u, AutoChange.conjVec (AutoChange.conjVec u) = u := by
    intro u; apply Prod.ext <;> simp [AutoChange.conjVec]
  have hc := (tauChange hρ).cov (tauAuto.symm k) (AutoChange.conjVec (Boundary.act matTauInv v))
  simp only [tauChange, AutoChange.ofConjMatrix, MulEquiv.apply_symm_apply, hconj2, hlr] at hc
  have h2 := congrArg (fun u => AutoChange.conjVec (Boundary.act matTauInv u)) hc
  simp only [hrl, hconj2] at h2
  exact h2.symm

def tauinvChange {M : Model} (hρ : M.ρ = Rep.ρ) : AutoChange M where
  σ := tauAuto.symm
  R v := AutoChange.conjVec (Boundary.act matTauInv v)
  cov := tauinvChange_cov hρ
  c := ‖Character.det matTauInv‖
  pos := norm_pos_iff.mpr det_matTauInv
  det x y := by
    rw [AutoChange.wedge_conjVec, Complex.norm_conj]
    have hw : wedge (Boundary.act matTauInv x) (Boundary.act matTauInv y) =
        Character.det matTauInv * wedge x y := by
      dsimp [wedge, Boundary.act, Character.det]; ring
    rw [hw, norm_mul]

end Concrete

/-! ## All 48 short words in `Partners.pairs` carry a `Boundary.Change` to `a` (Item 8) -/

inductive AutoStep where
  | cb | cB | sw | iv | sg | sI | tu | tI
  deriving DecidableEq

def applyStepWord : AutoStep → Word → Word
  | .cb, w => red ([b] ++ w ++ [B])
  | .cB, w => red ([B] ++ w ++ [b])
  | .sw, w => red (substWord [b] [a] w)
  | .iv, w => red (substWord [A] [B] w)
  | .sg, w => red (substWord [a] [A, A, B, A] w)
  | .sI, w => red (substWord [a] [A, B, A, A] w)
  | .tu, w => red (substWord [a, b] [A, B, A] w)
  | .tI, w => red (substWord [A, B] [b, a, a] w)

def applyPathWord : List AutoStep → Word → Word
  | [], w => w
  | s :: rest, w => applyPathWord rest (applyStepWord s w)

def stepAuto : AutoStep → Γ ≃* Γ
  | .cb => MulAut.conj (gen r s true)
  | .cB => MulAut.conj (gen r s true)⁻¹
  | .sw => swapAuto
  | .iv => invAuto
  | .sg => sigmaAuto
  | .sI => sigmaAuto.symm
  | .tu => tauAuto
  | .tI => tauAuto.symm

lemma stepAuto_val (st : AutoStep) (w : Word) :
    stepAuto st (val r s w) = val r s (applyStepWord st w) := by
  cases st
  · simp [stepAuto, applyStepWord, val, ev_red, ev_cat, ev, letter, MulAut.conj_apply, mul_assoc]
  · simp [stepAuto, applyStepWord, val, ev_red, ev_cat, ev, letter, mul_assoc]
  · change swapHom (val r s w) = val r s (red (substWord [b] [a] w))
    rw [swapHom, mkEndo_val]; exact (ev_red _ _).symm
  · change invHom (val r s w) = val r s (red (substWord [A] [B] w))
    rw [invHom, mkEndo_val]; exact (ev_red _ _).symm
  · change sigmaHom (val r s w) = val r s (red (substWord [a] [A, A, B, A] w))
    rw [sigmaHom, mkEndo_val]; exact (ev_red _ _).symm
  · change siginvHom (val r s w) = val r s (red (substWord [a] [A, B, A, A] w))
    rw [siginvHom, mkEndo_val]; exact (ev_red _ _).symm
  · change tauHom (val r s w) = val r s (red (substWord [a, b] [A, B, A] w))
    rw [tauHom, mkEndo_val]; exact (ev_red _ _).symm
  · change tauinvHom (val r s w) = val r s (red (substWord [A, B] [b, a, a] w))
    rw [tauinvHom, mkEndo_val]; exact (ev_red _ _).symm

def stepInvChange {M : Model} (hρ : M.ρ = Rep.ρ) : AutoStep → AutoChange M
  | .cb => AutoChange.conjChange (gen r s true)⁻¹
  | .cB => AutoChange.conjChange (gen r s true)
  | .sw => swapChange hρ
  | .iv => invChange hρ
  | .sg => siginvChange hρ
  | .sI => sigmaChange hρ
  | .tu => tauinvChange hρ
  | .tI => tauChange hρ

lemma stepInvChange_spec {M : Model} (hρ : M.ρ = Rep.ρ) (st : AutoStep) (x : Γ) :
    (stepInvChange hρ st).σ (stepAuto st x) = x := by
  cases st
  · simp [stepInvChange, stepAuto, AutoChange.conjChange, MulAut.conj_apply, mul_assoc]
  · simp [stepInvChange, stepAuto, AutoChange.conjChange, MulAut.conj_apply, mul_assoc]
  · exact swapAuto.symm_apply_apply x
  · exact invAuto.symm_apply_apply x
  · exact sigmaAuto.symm_apply_apply x
  · exact sigmaAuto.apply_symm_apply x
  · exact tauAuto.symm_apply_apply x
  · exact tauAuto.apply_symm_apply x

def pathInvChange {M : Model} (hρ : M.ρ = Rep.ρ) : List AutoStep → AutoChange M
  | [] => AutoChange.id
  | st :: rest => AutoChange.comp (stepInvChange hρ st) (pathInvChange hρ rest)

lemma pathInvChange_spec {M : Model} (hρ : M.ρ = Rep.ρ) (path : List AutoStep) (w : Word) :
    (pathInvChange hρ path).σ (val r s (applyPathWord path w)) = val r s w := by
  induction path generalizing w with
  | nil => rfl
  | cons st rest ih =>
    simp only [pathInvChange, applyPathWord, AutoChange.comp, MulEquiv.trans_apply]
    rw [ih, ← stepAuto_val, stepInvChange_spec]

/-- Verified table of automorphism paths and relator scripts for all 48 words in `Partners.pairs`. -/
def partnerCerts : List (Word × List AutoStep × Script) := [
  ([a], [], []),
  ([A], [.iv], []),
  ([b], [.sw], []),
  ([B], [.sw, .iv], []),
  ([a,b], [.tu], []),
  ([b,a], [.cb, .tu], []),
  ([A,B], [.tI], []),
  ([B,A], [.iv, .tu], []),
  ([a,b,a], [.tI, .sI], []),
  ([b,a,b], [.sw, .sg, .tI], []),
  ([A,B,A], [.sw, .tu], []),
  ([B,A,B], [.sw, .tu, .sw], []),
  ([a,a,b,a], [.sw, .iv, .sI], []),
  ([a,b,a,a], [.sw, .iv, .sg], []),
  ([A,A,B,A], [.sw, .sg], []),
  ([A,B,A,A], [.sw, .sI], []),
  ([b,a,b,b], [.sw, .iv, .sg, .sw], []),
  ([b,b,a,b], [.sw, .iv, .sI, .sw], []),
  ([B,A,B,B], [.sw, .sI, .sw], []),
  ([B,B,A,B], [.sw, .sg, .sw], []),
  ([a,a,b], [.sw, .tI, .cB], []),
  ([a,B,A], [.cB, .sw, .iv], []),
  ([a,A,B,A,A], [.tu, .sI], []),
  ([A,b,a], [.cB, .sw], []),
  ([A,A,B], [.cb, .tu, .sg], []),
  ([A,a,b,a,a], [.sw, .tI], []),
  ([b,b,a], [.sw, .sI, .tI], []),
  ([b,A,B], [.cB, .iv], []),
  ([b,B,A,B,B], [.tu, .sI, .sw], []),
  ([B,a,b], [.cB], []),
  ([B,B,A], [.sw, .sg, .tu], []),
  ([B,b,a,b,b], [.sw, .tI, .sw], []),
  ([a,b,A], [.cb, .sw], []),
  ([a,b,a,a,b,a,a], [.sw, .sg, .sw, .tu], []),
  ([b,a,B], [.cb], []),
  ([b,a,a,a,b,a,a], [.tu, .sI, .sw, .sg], []),
  ([A,B,a], [.cb, .sw, .iv], []),
  ([A,B,A,A,B,A,A], [.sw, .sg, .tI, .sI], []),
  ([B,A,b], [.cb, .iv], []),
  ([B,A,A,A,B,A,A], [.sw, .tI, .sw, .sI], []),
  ([a,b,a,a,a,b,a], [.sw, .sg, .tu, .sg], []),
  ([b,a,b,b,b,a,b], [.sw, .sg, .sw, .tu, .cb], [(3, 64)]),
  ([A,B,A,A,A,B,A], [.sw, .sI, .tI, .sI], []),
  ([B,A,B,B,B,A,B], [.sw, .sg, .sw, .sg, .tI], []),
  ([a,a,b,a,a,b,a], [.sw, .sI, .tu, .sg], []),
  ([a,b,a,a,b,a,b,b], [.sw, .sg, .tI, .sg], [(1, 129), (0, 1)]),
  ([b,a,b,b,a,b,a,a], [.sw, .sg, .sw, .tI], [(5, 129), (0, 5)]),
  ([b,b,a,b,b,a,b], [.sw, .sg, .tu, .sI], [(0, 64)])]

def checkPartnerCert (entry : Word × List AutoStep × Script) : Bool :=
  Proof.cert r s (applyPathWord entry.2.1 [a]) [] entry.1 entry.2.2

private lemma all_split {α : Type*} (p : α → Bool) (l : List α) (n : Nat)
    (h1 : (l.take n).all p = true) (h2 : (l.drop n).all p = true) :
    l.all p = true := by
  rw [← List.take_append_drop n l, List.all_append, h1, h2]
  rfl

private lemma pc_fst : partnerCerts.map Prod.fst = Partners.pairs.map Prod.fst := by decide +kernel
private lemma pc_0 : (partnerCerts.take 6).all checkPartnerCert = true := by decide +kernel
private lemma pc_1 : ((partnerCerts.drop 6).take 6).all checkPartnerCert = true := by decide +kernel
private lemma pc_2 : ((partnerCerts.drop 12).take 6).all checkPartnerCert = true := by decide +kernel
private lemma pc_3 : ((partnerCerts.drop 18).take 6).all checkPartnerCert = true := by decide +kernel
private lemma pc_4 : ((partnerCerts.drop 24).take 6).all checkPartnerCert = true := by decide +kernel
private lemma pc_5 : ((partnerCerts.drop 30).take 6).all checkPartnerCert = true := by decide +kernel
private lemma pc_6 : ((partnerCerts.drop 36).take 4).all checkPartnerCert = true := by decide +kernel
private lemma pc_7 : ((partnerCerts.drop 40).take 4).all checkPartnerCert = true := by decide +kernel
private lemma pc_8 : ((partnerCerts.drop 44).take 2).all checkPartnerCert = true := by decide +kernel
private lemma pc_9 : (partnerCerts.drop 46).all checkPartnerCert = true := by decide +kernel

lemma partnerCerts_ok :
    partnerCerts.map Prod.fst = Partners.pairs.map Prod.fst ∧
    partnerCerts.all checkPartnerCert = true := by
  refine ⟨pc_fst, ?_⟩
  refine all_split checkPartnerCert partnerCerts 6 pc_0 ?_
  refine all_split checkPartnerCert (partnerCerts.drop 6) 6 pc_1 ?_
  refine all_split checkPartnerCert (partnerCerts.drop 12) 6 pc_2 ?_
  refine all_split checkPartnerCert (partnerCerts.drop 18) 6 pc_3 ?_
  refine all_split checkPartnerCert (partnerCerts.drop 24) 6 pc_4 ?_
  refine all_split checkPartnerCert (partnerCerts.drop 30) 6 pc_5 ?_
  refine all_split checkPartnerCert (partnerCerts.drop 36) 4 pc_6 ?_
  refine all_split checkPartnerCert (partnerCerts.drop 40) 4 pc_7 ?_
  exact all_split checkPartnerCert (partnerCerts.drop 44) 2 pc_8 pc_9

/-- Item 8 (unconditional): every one of the 48 words in `Partners.pairs` carries a
`Boundary.Change` to `a`, without hyperbolic covolume or `M.inj`. -/
theorem partner_of_mem {M : Model} (hρ : M.ρ = Rep.ρ)
    {w : Word} (hw : w ∈ Partners.pairs.map Prod.fst) :
    Nonempty (Change M (val r s w) (gen r s false)) := by
  rw [← partnerCerts_ok.1] at hw
  obtain ⟨⟨w', path, sc⟩, hmem, rfl⟩ := List.mem_map.mp hw
  have hok : checkPartnerCert (w', path, sc) = true :=
    List.all_eq_true.mp partnerCerts_ok.2 _ hmem
  have heq : val r s (applyPathWord path [a]) = val r s w' := by
    simpa [val, ev] using Proof.cert_spec r s hok
  have hsend : (pathInvChange hρ path).σ (val r s w') = gen r s false := by
    rw [← heq, pathInvChange_spec]
    simp [val, ev, letter]
  exact ⟨(pathInvChange hρ path).toChange hsend⟩

/-- Build `Boundary.Frame M` unconditionally once every `Short M g` is conjugate
to one of the 48 words in `Partners.pairs` (discharging items 6, 8, 9 completely). -/
def mkFrame {M : Model} (hρ : M.ρ = Rep.ρ)
    (hlist : ∀ g, Short M g → ∃ x : Γ, ∃ w ∈ Partners.pairs.map Prod.fst,
      x * g * x⁻¹ = val r s w) : Frame M where
  a := gen r s false
  l := l
  μ := μ
  big := l_norm_big
  small := l_norm_small
  inv := l_mul_μ
  matrix := by rw [hρ, ρ_gen_a]; rfl
  powers := powers hρ
  partner := by
    intro g hg
    obtain ⟨x, w, hw, hconj⟩ := hlist g hg
    obtain ⟨e⟩ := partner_of_mem hρ hw
    refine ⟨{
      σ := (MulAut.conj x).trans e.σ
      send := by
        change e.σ (x * g * x⁻¹) = gen r s false
        rw [hconj, e.send]
      R := e.R ∘ atG M x
      cov := by
        intro k v
        change atG M (e.σ (x * k * x⁻¹)) (e.R (atG M x v)) = e.R (atG M x (atG M k v))
        rw [e.cov, ← at_mul, mul_assoc, inv_mul_cancel, mul_one, at_mul]
      c := e.c
      pos := e.pos
      det := by
        intro u v
        change ‖wedge (e.R (atG M x u)) (e.R (atG M x v))‖ = e.c * ‖wedge u v‖
        rw [e.det, Boundary.preserve M]
    }⟩

end M036.Auto
end
