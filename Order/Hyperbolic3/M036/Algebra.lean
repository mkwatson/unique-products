module
public import Order.Hyperbolic3.M036.Partners
public import Order.Hyperbolic3.M036.Certificate

/-! Algebra for the two normalizations. The geometric hypotheses in
conclusion only require an axis list, rigidity, and the action of the
diagonal normalizer. -/
@[expose] public section
noncomputable section
namespace Boundary
open Complex Classical

theorem diagonal {l u t b : ℂ} (root : t^2=t-1) (sum : l+u=t) (inv : l*u=1)
    (ne : l ≠ u) (eq : (l-u)*b=1-t-u*t) : t-b=l^3*b := by
  have e : l^2-t*l+1=0 := by linear_combination l * sum - inv
  have f : l^3*u=l^2 := by linear_combination l^2*inv
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  linear_combination -(1+l^3) * eq + t*f + (1+l)*l*root - (1+l)*(1-t)*e

/-- Matrix entries of a⁻² b⁻¹ a⁻¹ coincide with conjugation by diag(1,−l). -/
theorem normalizer {l u t b c : ℂ} (inv : l*u=1) (e : t-b=l^3*b) :
    (u^2*(t-b)*u, u^2*(-c)*l, l^2*(-c)*u, l^2*b*l) =
      (b,-u*c,-l*c,t-b) := by
  rw [e]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · change u^2*(l^3*b)*u=b
    linear_combination b*(l^2*u^2+l*u+1)*inv
  · change u^2*(-c)*l= -u*c
    linear_combination -u*c*inv
  · change l^2*(-c)*u= -l*c
    linear_combination -l*c*inv
  · change l^2*b*l=l^3*b
    ring

/-- Diagonal entries and the product of off-diagonals determine the
second generator up to rescaling the two eigenspaces. -/
theorem align {l u x y v w b c t : ℂ} (ne : l ≠ u) (hc : c ≠ 0)
    (det : x*y-v*w=1) (ref : b*(t-b)-c^2=1)
    (e : x+y=t) (f : l*x+u*y=l*b+u*(t-b)) :
    x=b ∧ y=t-b ∧ ∃ d : ℂ, d ≠ 0 ∧ v=d*c ∧ d*w=c := by
  have ex : x=b := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination f-u*e
  have ey : y=t-b := by linear_combination e-ex
  rw [ex,ey] at det
  have k : v*w=c^2 := by linear_combination ref-det
  have hv : v ≠ 0 := by
    intro z
    rw [z,zero_mul] at k
    exact pow_ne_zero 2 hc k.symm
  refine ⟨ex,ey,v/c,div_ne_zero hv hc,(div_mul_cancel₀ _ hc).symm,?_⟩
  rw [div_mul_eq_mul_div,k,pow_two, mul_div_cancel_right₀ _ hc]

/-- Bounds for the squared condition number of the orthogonal diagonalizer.
Here r is the common squared column length and v²=r²−1. -/
theorem condition (r v d e : ℝ) (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hd : 4.58 < d) (he : e < 1.733) (h : d*(2*r^2-1)=3*e)
    (s : v^2=r^2-1) : (r+v)^2 < 7/4 := by
  have a : r^2 < 1.068 := by
    by_contra! k
    nlinarith [mul_le_mul_of_nonneg_left k (by linarith : 0 ≤ d)]
  have ha : r < 1.034 := by nlinarith
  have hb : v < 0.261 := by nlinarith
  nlinarith [sq_nonneg (r+v),mul_self_le_mul_self (by linarith : 0 ≤ r+v)
    (by linarith : r+v ≤ 1.295)]

theorem axis (d r : ℝ) (hd : 0 ≤ d) (upper : d < 4.583) (b : r ≤ 6561/3439) :
    (1+d)/2+d*r < 12 := by
  linarith [mul_le_mul_of_nonneg_left b hd]

/-- The parameter box used by verify.cpp has all the points of Region. -/
theorem box {t u : ℂ} (h : Region t u) :
    |t.re| ≤ 2 ∧ |t.im| ≤ 2 ∧ |u.re| ≤ 2 ∧ |u.im| ≤ 2 := by
  have a : ‖t‖ ≤ 2 := by linarith [h.2.1]
  have b : ‖u‖ ≤ 2 := by linarith [h.2.2.2.1]
  exact ⟨(abs_re_le_norm t).trans a,(abs_im_le_norm t).trans a,
    (abs_re_le_norm u).trans b,(abs_im_le_norm u).trans b⟩

open Proof Witness.M44
/-- These hypotheses isolate the geometric conjugacy and the
Dirichlet enumeration from the arithmetic checks of the trace partners. -/
structure Geometry (M : Model) where
  a : Γ
  l : ℂ
  μ : ℂ
  big : 1539/1000 < ‖l‖
  small : ‖l‖ < 1540/1000
  inv : l*μ = 1
  matrix : M.ρ a = diag l μ
  list : ∀ g, Short M g → ∃ w ∈ Partners.pairs.map Prod.fst,
    ∃ e : Γ ≃* Γ, e g = val r s w ∧ ∀ x, tr (M.ρ (e x)) = tr (M.ρ x)
  rigidity : ∀ g k, Short M g → tr (M.ρ k) = tr (M.ρ g) →
    tr (M.ρ (g*k)) = 1-tr (M.ρ g) → Nonempty (Change M g a)
  powers : ∀ k : ℤ, ∃ e : Change M a a, ∃ d : ℂ,
    ‖d‖ = ‖l‖ ^ k ∧ ∀ v, e.R v = (v.1,d*v.2)

variable {M : Model}
def frame (H : Geometry M) : Frame M where
  a := H.a
  l := H.l
  μ := H.μ
  big := H.big
  small := H.small
  inv := H.inv
  matrix := H.matrix
  powers := H.powers
  partner := by
    intro g short
    obtain ⟨w,hw,e,he,trace⟩ := H.list g short
    obtain ⟨k,hk,kp⟩ := Partners.character M hw
    obtain ⟨j,rfl⟩ := e.surjective k
    rw [←he,trace,trace] at hk
    rw [←he,←map_mul,trace,trace] at kp
    exact H.rigidity g j short hk kp

theorem conclusion (H : Geometry M) (pool : Finset Γ) (full : Full M pool)
    (cover : Cover (frame H) pool) : UniqueProds Γ ∧ ¬ Extreme.Diffuse Γ :=
  separation (frame H) pool full cover

end Boundary
