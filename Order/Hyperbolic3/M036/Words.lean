module
public import Order.Hyperbolic3.M036.Character

/-! Relation of the Eisenstein coefficient recurrence to the actual
two-by-two matrices of the holonomy lift. -/
@[expose] public section
noncomputable section
namespace Character
open Proof Proof.L Witness.M44 Boundary

def idM : Mat := diag 1 1
def combine (i j k l : ℂ) (p q r s : Mat) : Mat :=
  ⟨i*p.a+j*q.a+k*r.a+l*s.a, i*p.b+j*q.b+k*r.b+l*s.b,
   i*p.c+j*q.c+k*r.c+l*s.c, i*p.d+j*q.d+k*r.d+l*s.d⟩
def eval (t : ℂ) (x y : Mat) (p : Five.Four ℤ) :=
  combine (Five.eval t p.1) (Five.eval t p.2.1) (Five.eval t p.2.2.1)
    (Five.eval t p.2.2.2) idM x y (mul x y)
lemma dist (i j k l : ℂ) (x y z w v : Mat) :
    mul (combine i j k l x y z w) v =
    combine i j k l (mul x v) (mul y v) (mul z v) (mul w v) := by
  apply same <;> dsimp [combine,mul] <;> ring
lemma id_left (x : Mat) : mul idM x = x := by
  apply same <;> simp [idM,diag,mul]
lemma assoc (x y z : Mat) : mul (mul x y) z=mul x (mul y z) := by
  apply same <;> dsimp [mul] <;> ring
lemma adjFormula (x y : Mat) : mul x (adj y)=sub (tr y) x (mul x y) := by
  apply same <;> dsimp [adj,mul,tr,sub] <;> ring
lemma shift (x y : Mat) {t : ℂ} (ht : t^2=t-1)
    (a : tr x=t) (b : tr y=t) (c : tr (mul x y)=1-t) :
    mul y x = sub (-1) (mul x y) (lin x y (-(2*(1-t))) (-t) (-t)) := by
  have eq : mul y x = sub (-1) (mul x y)
      (lin x y (tr x*tr y-tr (mul x y)) (-tr y) (-tr x)) := by
    apply same <;> dsimp [mul,lin,sub,tr] <;> ring
  rw [eq,a,b,c,show t*t-(1-t)= -(2*(1-t)) by linear_combination ht]

variable {t : ℂ}
lemma add (u v : Five.E ℤ) : Five.eval t (u+v)=Five.eval t u+Five.eval t v := by
  simp [Five.eval]; ring
lemma minus (u v : Five.E ℤ) : Five.eval t (u-v)=Five.eval t u-Five.eval t v := by
  simp [Five.eval]; ring
lemma neg (u : Five.E ℤ) : Five.eval t (-u)= -Five.eval t u := by
  simp [Five.eval]; ring
lemma times (u : Five.E ℤ) (h : t^2=t-1) : Five.eval t (Five.T u)=t*Five.eval t u := by
  simp [Five.eval,Five.T]
  linear_combination -(u.2:ℂ)*h
lemma other (u : Five.E ℤ) (h : t^2=t-1) :
    Five.eval t (Five.Z u)=(1-t)*Five.eval t u := by
  simp [Five.eval,Five.Z]
  linear_combination (u.2:ℂ)*h

variable (x y : Mat)
structure Basis (t : ℂ) (x y : Mat) : Prop where
  root : t^2=t-1
  dx : det x=1
  dy : det y=1
  tx : tr x=t
  ty : tr y=t
  xy : tr (mul x y)=1-t

def matLetter : L → Mat
| a => x
| b => y
| A => adj x
| B => adj y

private lemma next_a (h : Basis t x y) (p : Five.Four ℤ) :
    eval t x y (Five.step p a) = mul (eval t x y p) x := by
  have xa : mul x x = lin x x (-1) t 0 := (square x h.dx).trans (by rw [h.tx])
  have ab : mul (mul x y) x = sub (1 - t) x (adj y) :=
    (sandwich x y h.dx).trans (by rw [h.xy])
  have ba := shift x y h.root h.tx h.ty h.xy
  have hty : y.a + y.d = t := h.ty
  rcases p with ⟨i, j, k, l⟩
  simp only [Five.step, eval, add, minus, neg, times _ h.root, other _ h.root,
    dist, id_left, xa, ab, ba]
  apply same <;> dsimp [combine, lin, sub, adj, mul, idM, diag]
  · linear_combination Five.eval t l * hty
  · ring
  · ring
  · linear_combination Five.eval t l * hty

private lemma next_b (h : Basis t x y) (p : Five.Four ℤ) :
    eval t x y (Five.step p b) = mul (eval t x y p) y := by
  have yb : mul y y = lin y y (-1) t 0 := (square y h.dy).trans (by rw [h.ty])
  rcases p with ⟨i, j, k, l⟩
  simp only [Five.step, eval, add, neg, times _ h.root, dist, id_left, yb]
  rw [assoc x y y, yb]
  apply same <;> dsimp [combine, lin, sub, adj, mul, idM, diag] <;> ring

private lemma next_A (h : Basis t x y) (p : Five.Four ℤ) :
    eval t x y (Five.step p A) = mul (eval t x y p) (adj x) := by
  have xa : mul x x = lin x x (-1) t 0 := (square x h.dx).trans (by rw [h.tx])
  have ab : mul (mul x y) x = sub (1 - t) x (adj y) :=
    (sandwich x y h.dx).trans (by rw [h.xy])
  have ba := shift x y h.root h.tx h.ty h.xy
  have hty : y.a + y.d = t := h.ty
  rcases p with ⟨i, j, k, l⟩
  simp only [Five.step, eval, add, minus, neg, times _ h.root, other _ h.root,
    adjFormula, h.tx, dist, id_left, xa, ab, ba]
  apply same <;> dsimp [combine, lin, sub, adj, mul, idM, diag]
  · linear_combination -Five.eval t l * hty
  · ring
  · ring
  · linear_combination -Five.eval t l * hty

private lemma next_B (h : Basis t x y) (p : Five.Four ℤ) :
    eval t x y (Five.step p B) = mul (eval t x y p) (adj y) := by
  have yb : mul y y = lin y y (-1) t 0 := (square y h.dy).trans (by rw [h.ty])
  rcases p with ⟨i, j, k, l⟩
  simp only [Five.step, eval, add, neg, times _ h.root, adjFormula, h.ty, dist, id_left, yb]
  rw [assoc x y y, yb]
  apply same <;> dsimp [combine, lin, sub, adj, mul, idM, diag] <;> ring

lemma next (h : Basis t x y) (p : Five.Four ℤ) (z : L) :
    eval t x y (Five.step p z) = mul (eval t x y p) (matLetter x y z) := by
  cases z
  · exact next_a x y h p
  · exact next_b x y h p
  · exact next_A x y h p
  · exact next_B x y h p

lemma trace_eval (h : Basis t x y) (p : Five.Four ℤ) :
    tr (eval t x y p) = Five.eval t (Five.tr p) := by
  rcases p with ⟨i,j,k,l⟩
  simp only [Five.tr,add,times _ h.root,other _ h.root]
  have a := h.tx
  have b := h.ty
  have c := h.xy
  dsimp [tr,eval,combine,idM,diag] at a b c ⊢
  linear_combination Five.eval t j*a + Five.eval t k*b + Five.eval t l*c

theorem traceLaw (h : Basis t x y) (ρ : Γ → Mat)
    (e : ρ 1 = idM) (m : ∀ u v, ρ (u*v) = mul (ρ u) (ρ v))
    (g : ∀ z, ρ (val r s [z]) = matLetter x y z) (w : Word) :
    tr (ρ (val r s w)) = Five.eval t (Five.tr (Five.coeff w)) := by
  have eq : ρ (val r s w)=eval t x y (Five.coeff w) := by
    induction w using List.reverseRecOn with
    | nil =>
      rw [show val r s []=1 from rfl,e]
      apply same <;> simp [eval,combine,Five.coeff,Five.eval,idM,diag]
    | append_singleton v z ih =>
      rw [show val r s (v++[z])=val r s v*val r s [z] from ev_cat _ _ _,m,ih,g,
        show Five.coeff (v++[z])=Five.step (Five.coeff v) z by simp [Five.coeff],next x y h]
  rw [eq,trace_eval x y h]

end Character
