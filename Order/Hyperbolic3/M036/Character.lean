module
public import Order.Hyperbolic3.M036.Boundary

/-! Recover the character directly from the two marked relators.
The inputs are a determinant-one lift, independence of I,x,y and
the exclusion of elliptic traces. -/
@[expose] public section
noncomputable section
namespace Character
open Boundary

def mul (x y : Mat) : Mat :=
  ⟨x.a*y.a+x.b*y.c, x.a*y.b+x.b*y.d, x.c*y.a+x.d*y.c, x.c*y.b+x.d*y.d⟩
def adj (x : Mat) : Mat := ⟨x.d,-x.b,-x.c,x.a⟩
def det (x : Mat) := x.a*x.d-x.b*x.c
def lin (x y : Mat) (i u v : ℂ) : Mat :=
  ⟨i+u*x.a+v*y.a,u*x.b+v*y.b,u*x.c+v*y.c,i+u*x.d+v*y.d⟩
def sub (z : ℂ) (x y : Mat) : Mat :=
  ⟨z*x.a-y.a,z*x.b-y.b,z*x.c-y.c,z*x.d-y.d⟩
def mid (x y : Mat) := mul (mul x y) x
def two (x : Mat) := mul x x
def three (x : Mat) := mul (two x) x

lemma same {x y : Mat} (a : x.a=y.a) (b : x.b=y.b) (c : x.c=y.c) (d : x.d=y.d) :
    x=y := by cases x; cases y; simp_all

lemma cycle (x y : Mat) : tr (mul x y)=tr (mul y x) := by simp [mul,tr]; ring
lemma det_mul (x y : Mat) : det (mul x y)=det x * det y := by simp [det,mul]; ring
lemma sandwich (x y : Mat) (h : det x=1) :
    mid x y = sub (tr (mul x y)) x (adj y) := by
  have e : mid x y = sub (tr (mul x y)) x (lin (adj y) y 0 (det x) 0) := by
    apply same <;> dsimp [mid,mul,sub,tr,adj,lin,det] <;> ring
  simpa [h,lin] using e
lemma square (x : Mat) (h : det x=1) : two x=lin x x (-1) (tr x) 0 := by
  have e : two x=lin x x (-det x) (tr x) 0 := by
    apply same <;> dsimp [two,lin,det,mul,tr] <;> ring
  rwa [h] at e
lemma tr2 (x y : Mat) (h : det x=1) :
    tr (mul (two x) y) = tr x * tr (mul x y) - tr y := by
  rw [square x h]; dsimp [tr,mul,lin]; ring
lemma cube (x : Mat) (h : det x=1) :
    three x=lin x x (-tr x) (tr x^2-1) 0 := by
  have e : three x=lin x (two x) 0 (-1) (tr x) := by
    unfold three
    nth_rw 1 [square x h]
    apply same <;> dsimp [two,lin,mul,tr] <;> ring
  rw [e,square x h]
  apply same <;> dsimp [lin] <;> ring

lemma longWord (x y : Mat) (h : det x=1) :
    mid (two x) y =
    lin x y (-tr x*tr (mul x y)) (tr x*(tr x*tr (mul x y)-tr y)) 1 := by
  have k : det (two x)=1 := by simp [two,det_mul,h]
  rw [sandwich _ _ k,tr2 x y h,square x h]
  apply same <;> dsimp [lin,sub,adj,tr] <;> ring

lemma inside (x y : Mat) (hx : det x=1) (hy : det y=1) :
    mid x (two y) =
    lin x y (1-tr y^2) (tr y*tr (mul x y)-tr x) (tr y) := by
  rw [sandwich _ _ hx,cycle x (two y),tr2 y x hy,cycle y x,square y hy]
  apply same <;> dsimp [lin,sub,adj,tr] <;> ring

def Independent (x y : Mat) := ∀ i j k l m n, lin x y i j k = lin x y l m n →
    i=l ∧ j=m ∧ k=n
lemma exchange (x y : Mat) (i j k : ℂ) : lin y x i j k = lin x y i k j := by
  apply same <;> dsimp [lin] <;> ring

private lemma recover_lhs (x y : Mat) (j v : ℂ) :
    sub j (lin x y (1 - tr y ^ 2) v (tr y)) (adj (lin y y (-tr y) (tr y ^ 2 - 1) 0)) =
      lin x y (j * (1 - tr y ^ 2) - (tr y ^ 3 - 2 * tr y)) (j * v) (j * tr y + tr y ^ 2 - 1) := by
  apply same <;> dsimp [sub, adj, lin, tr] <;> ring

private lemma recover_rhs (x y : Mat) (v : ℂ) (t : tr x = tr y) :
    adj (lin y x (1 - tr x ^ 2) v (tr x)) = lin x y (1 + tr x * v) (-tr x) (-v) := by
  apply same <;> dsimp [adj, lin]
  all_goals first | ring1 | (unfold tr at t ⊢; linear_combination -v * t)

theorem recover (x y : Mat) (hx : det x=1) (hy : det y=1)
    (ind : Independent x y) (nz : tr (mul x y) ≠ 0) (ell : tr x ^ 2 ≠ 1)
    (r : mid (two x) y = mid (two y) x)
    (s : mid (mid x (two y)) (three y) = adj (mid y (two x))) :
    tr x = tr y ∧ tr x ^ 2 = tr x-1 ∧ tr (mul x y) = 1-tr x := by
  rw [longWord x y hx,longWord y x hy,cycle y x,exchange x y] at r
  obtain ⟨e,a,_⟩ := ind _ _ _ _ _ _ r
  have t : tr x=tr y := neg_injective (mul_right_cancel₀ nz e)
  rw [←t] at a
  let u := tr x
  let v := u*tr (mul x y)-u
  have uv : u*v=1 := a
  have unit : det (mid x (two y))=1 := by simp [mid,two,det_mul,hx,hy]
  let j := tr (mul (mid x (two y)) (three y))
  rw [sandwich _ _ unit] at s
  change sub j _ _ = _ at s
  rw [inside x y hx hy,inside y x hy hx,cycle y x,cube y hy,←t] at s
  have lhs : sub j (lin x y (1-u^2) v u) (adj (lin y y (-u) (u^2-1) 0)) =
      lin x y (j*(1-u^2)-(u^3-2*u)) (j*v) (j*u+u^2-1) := by
    simpa only [u, t] using recover_lhs x y j v
  have rhs : adj (lin y x (1-u^2) v u) = lin x y (1+u*v) (-u) (-v) :=
    recover_rhs x y v t
  rw [lhs,rhs] at s
  obtain ⟨_,h₁,h₂⟩ := ind _ _ _ _ _ _ s
  have hj : j= -u^2 := by linear_combination u*h₁-j*uv
  have poly : (u^2-1)*(u^2-u+1)=0 := by linear_combination u^2*hj-u*h₂+uv
  have root := (mul_eq_zero.mp poly).resolve_left (sub_ne_zero.mpr ell)
  have eq : u^2=u-1 := by linear_combination root
  have hu : u ≠ 0 := left_ne_zero_of_mul_eq_one uv
  refine ⟨t,eq,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hu)
  dsimp [v] at uv
  change u^2 * _ = u^2 * (1-u)
  linear_combination uv+(u+1)*eq
end Character
