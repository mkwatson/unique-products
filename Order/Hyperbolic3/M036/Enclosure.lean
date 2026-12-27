module
public import Order.Hyperbolic3.M036.Estimates

/-! Analytic bounds for checking the integer enclosures. -/
@[expose] public section
noncomputable section
namespace Boundary
open Complex

lemma triangle (x y : Vec) : size (x+y) ≤ size x + size y := by
  apply le_of_sq_le_sq _ (add_nonneg (spos _) (spos _))
  rw [add_sq,size_sq,size_sq,size_sq]
  have h := (re_le_norm (dot x y)).trans (cauchy x y)
  simp only [sq,Prod.fst_add,Prod.snd_add,normSq_add]
  simp only [dot,add_re] at h
  linarith

lemma size_scale (a : ℂ) (x : Vec) : size (scale a x) = ‖a‖*size x := by
  have h : size (scale a x)^2=(‖a‖*size x)^2 := by
    rw [mul_pow,size_sq,size_sq,scaled,Complex.sq_norm]
  exact (sq_eq_sq₀ (spos _) (mul_nonneg (norm_nonneg _) (spos _))).mp h

lemma op_size (m : Mat) (x : Vec) : size (act m x) ≤ Real.sqrt (F m) * size x := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (spos x))
  rw [size_sq,mul_pow,size_sq,Real.sq_sqrt (show 0 ≤ F m from add_nonneg (positive _) (positive _))]
  exact operator m x

def diff (m n : Mat) : Mat := ⟨m.a-n.a,m.b-n.b,m.c-n.c,m.d-n.d⟩

/-- Forward error including matrix and vector rounding. -/
lemma propagate (m n : Mat) (x v y : Vec) (e s : ℝ)
    (hx : size (x-v) ≤ e) (hm : Real.sqrt (F (diff m n)) ≤ 4*s)
    (hy : size (act n v - y) ≤ 2*s) :
    size (act m x - y) ≤ Real.sqrt (F m)*e + 4*s*size v + 2*s := by
  have a : act m x-y = act m (x-v)+act (diff m n) v + (act n v-y) := by
    apply Prod.ext <;> simp [act,diff] <;> ring
  rw [a]
  refine (triangle _ _).trans (add_le_add ((triangle _ _).trans (add_le_add ?_ ?_)) hy)
  · exact (op_size _ _).trans (mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg _))
  · exact (op_size _ _).trans (mul_le_mul_of_nonneg_right hm (spos _))

lemma det_change (x y v w : Vec) :
    ‖wedge x y - wedge v w‖ ≤ size (x-v)*size y + size (y-w)*size v := by
  rw [show wedge x y - wedge v w = wedge (x-v) y + wedge v (y-w) by
       simp [wedge]; ring,mul_comm (size (y-w))]
  exact (norm_add_le _ _).trans (add_le_add (det_le _ _) (det_le _ _))

lemma inner_change (x y v w : Vec) :
    ‖dot x y - dot v w‖ ≤ size (x-v)*size y + size (y-w)*size v := by
  rw [show dot x y - dot v w = dot (x-v) y + dot v (y-w) by
       simp [dot]; ring,mul_comm (size (y-w))]
  exact (norm_add_le _ _).trans (add_le_add (cauchy _ _) (cauchy _ _))

lemma deviation (x v w : Vec) (a : ℂ) (r e : ℝ) (ha : ‖a‖ ≤ r)
    (h : size (x-(v+scale a w)) ≤ (1+r)*e) :
    size (x-v) ≤ e+r*(size w+e) := by
  have id : x-v=x-(v+scale a w)+scale a w := by abel
  rw [id]
  refine (triangle _ _).trans ?_
  rw [size_scale]
  linarith only [h,mul_le_mul_of_nonneg_right ha (spos w)]

lemma affine (v w p q : Vec) (a b : ℂ) (r : ℝ) (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) :
    ‖wedge (v+scale a p) (w+scale b q)-wedge v w‖ ≤
      r*(‖wedge p w‖+‖wedge v q‖+r*‖wedge p q‖) := by
  have e : wedge (v+scale a p) (w+scale b q)-wedge v w =
      a*wedge p w+b*wedge v q+(a*b)*wedge p q := by
    simp [wedge,scale]; ring
  rw [e,mul_add,mul_add,←mul_assoc]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  · rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul ha hb (norm_nonneg _)
      ((norm_nonneg _).trans ha)) (norm_nonneg _)

/-- One scalar half-width splits into two closed children. -/
lemma halve (t v b : ℝ) (h : |v-t| ≤ b) :
    |v-(t-b/2)| ≤ b/2 ∨ |v-(t+b/2)| ≤ b/2 := by
  rw [abs_le] at h
  rcases le_total v t with a|a
  · left; rw [abs_le]; constructor <;> linarith
  · right; rw [abs_le]; constructor <;> linarith

lemma disc (z : ℂ) (b r : ℝ) (h : |z.re| ≤ b) (k : |z.im| ≤ b)
    (hr : 0 ≤ r) (e : 2*b^2 ≤ r^2) : ‖z‖ ≤ r := by
  apply le_of_sq_le_sq _ hr
  rw [Complex.sq_norm,normSq_apply]
  have a := pow_le_pow_left₀ (abs_nonneg _) h 2
  have c := pow_le_pow_left₀ (abs_nonneg _) k 2
  rw [sq_abs] at a c
  linarith

end Boundary
