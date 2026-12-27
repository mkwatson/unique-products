module
public import Order.Hyperbolic3.M036.Boundary

/-! Norm estimates used for the finite list of possible mates. All the
bounds are stated without division, so weak inequalities at the boundary
of a parameter box cause no exceptional case. -/
@[expose] public section
noncomputable section
namespace Boundary
open Complex
local notation "cc" => starRingEnd ℂ

def dot (x y : Vec) : ℂ := x.1*cc y.1+x.2*cc y.2
def sq (x : Vec) : ℝ := normSq x.1 + normSq x.2
def size (x : Vec) : ℝ := Real.sqrt (sq x)
def F (m : Mat) : ℝ := sq (m.a,m.b)+sq (m.c,m.d)
lemma positive (x : Vec) : 0 ≤ sq x := add_nonneg (normSq_nonneg _) (normSq_nonneg _)
lemma size_sq (x : Vec) : size x ^ 2 = sq x := Real.sq_sqrt (positive x)
lemma spos (x : Vec) : 0 ≤ size x := Real.sqrt_nonneg _
lemma scaled (z : ℂ) (x : Vec) : sq (scale z x) = normSq z * sq x := by
  simp only [sq,scale,normSq_mul,mul_add]

theorem gram (x y : Vec) : normSq (wedge x y) + normSq (dot x y) = sq x * sq y := by
  simp only [wedge,dot,sq,normSq_sub,normSq_add,normSq_conj,map_mul,
    starRingEnd_self_apply]
  rw [show x.1*y.2*(cc x.2*cc y.1)= x.1*cc y.1*(cc x.2*y.2) by ring]
  ring

theorem cauchy (x y : Vec) : ‖dot x y‖ ≤ size x * size y := by
  apply le_of_sq_le_sq _ (mul_nonneg (spos x) (spos y))
  rw [mul_pow,size_sq,size_sq,Complex.sq_norm]
  linarith only [gram x y,normSq_nonneg (wedge x y)]

theorem det_le (x y : Vec) : ‖wedge x y‖ ≤ size x * size y := by
  apply le_of_sq_le_sq _ (mul_nonneg (spos x) (spos y))
  rw [mul_pow,size_sq,size_sq,Complex.sq_norm]
  linarith only [gram x y,normSq_nonneg (dot x y)]

theorem operator (m : Mat) (x : Vec) : sq (act m x) ≤ F m * sq x := by
  have one (a b : ℂ) : normSq (a*x.1+b*x.2) ≤ sq (a,b)*sq x := by
    have z := gram (a,b) (cc x.1,cc x.2)
    have e := normSq_nonneg (wedge (a,b) (cc x.1,cc x.2))
    rw [show sq (cc x.1,cc x.2)=sq x by simp [sq]] at z
    simp only [dot,starRingEnd_self_apply] at z
    linarith only [e,z]
  rw [F,add_mul]
  exact add_le_add (one _ _) (one _ _)

def comb (a b : ℂ) (x y : Vec) : Vec := (a*x.1-b*y.1,a*x.2-b*y.2)
lemma expand (a b : ℂ) (x y : Vec) :
    sq (comb a b x y) = normSq a*sq x + normSq b*sq y - 2*(a*cc b*dot x y).re := by
  simp only [comb,sq,dot,normSq_sub,map_mul]
  rw [show a*x.1*(cc b*cc y.1)=a*cc b*(x.1*cc y.1) by ring,
    show a*x.2*(cc b*cc y.2)=a*cc b*(x.2*cc y.2) by ring,mul_add (a*cc b),add_re]
  ring
lemma lower (z : ℂ) : -‖z‖ ≤ z.re := (abs_le.mp (abs_re_le_norm z)).1

/-- Inverting the two anchor columns bounds every vector on the other side. -/
theorem cap (v x y : Vec) (D : ℝ) (hx : ‖wedge v x‖ ≤ D) (hy : ‖wedge v y‖ ≤ D) :
    sq v * normSq (wedge x y) ≤ D^2 * (sq x + sq y + 2*‖dot x y‖) := by
  have eq : comb (wedge v y) (wedge v x) x y = scale (wedge x y) v := by
    apply Prod.ext <;> simp only [comb,wedge,scale] <;> ring
  rw [mul_comm,←scaled,←eq,expand]
  have e := lower (wedge v y * cc (wedge v x) * dot x y)
  rw [norm_mul,norm_mul,norm_conj] at e
  have a := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have b := pow_le_pow_left₀ (norm_nonneg _) hy 2
  rw [Complex.sq_norm] at a b
  have c := mul_le_mul hy hx (norm_nonneg _) ((norm_nonneg _).trans hy)
  linarith only [e,mul_le_mul_of_nonneg_right a (positive y),mul_le_mul_of_nonneg_right b (positive x),
    mul_le_mul_of_nonneg_right c (norm_nonneg (dot x y))]

lemma inversion (m : Mat) (x y : Vec) :
    F m * normSq (wedge x y) = sq (act m x)*sq y + sq (act m y)*sq x -
      2*(dot y x * dot (act m x) (act m y)).re := by
  let u := act m x
  let v := act m y
  have h₁ : comb y.2 x.2 u v = scale (wedge x y) (m.a,m.c) := by
    apply Prod.ext <;> dsimp [comb,scale,wedge,u,v,act] <;> ring
  have h₂ : comb y.1 x.1 u v = scale (wedge x y) (-m.b,-m.d) := by
    apply Prod.ext <;> dsimp [comb,scale,wedge,u,v,act] <;> ring
  have e : F m = sq (m.a,m.c) + sq (-m.b,-m.d) := by
    simp only [F,sq,normSq_neg]; ring
  rw [e,mul_comm,mul_add,←scaled,←scaled,←h₁,←h₂,expand,expand]
  change _ = sq u * sq y + sq v * sq x - 2 * (dot y x * dot u v).re
  rw [show dot y x = y.1*cc x.1+y.2*cc x.2 from rfl, add_mul (y.1*cc x.1), add_re]
  simp only [sq]
  ring

/-- Uniform Frobenius bound for any motion that can repeat a cell. -/
theorem ceiling (m : Mat) (x y : Vec) (K L : ℝ)
    (hx : size (act m x) ≤ K) (hy : size (act m y) ≤ L) :
    F m * normSq (wedge x y) ≤ K^2*sq y+L^2*sq x+2*K*L*‖dot y x‖ := by
  rw [inversion]
  have a := pow_le_pow_left₀ (spos _) hx 2
  have b := pow_le_pow_left₀ (spos _) hy 2
  rw [size_sq] at a b
  have c := (cauchy (act m x) (act m y)).trans
    (mul_le_mul hx hy (spos _) ((spos _).trans hx))
  have e := lower (dot y x * dot (act m x) (act m y))
  rw [norm_mul] at e
  linarith only [e,mul_le_mul_of_nonneg_right a (positive y),mul_le_mul_of_nonneg_right b (positive x),
     mul_le_mul_of_nonneg_left c (norm_nonneg (dot y x))]

end Boundary
