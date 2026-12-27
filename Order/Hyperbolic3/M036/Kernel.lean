module
public import Order.Hyperbolic3.M036.Five
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The hypotheses are the SL₂ trace identity and separation up to sign.
The identification with the geometric representation is in RESULT.md. -/
@[expose] public section
namespace Five
open Proof Extreme Witness.M44 Complex
noncomputable section
abbrev V := Fin 4 → ℂ
def eval (t : ℂ) (p : E ℤ) : ℂ := (p.1:ℂ) + (p.2:ℂ)*t

structure Model where
  t : ℂ
  realPart : 2*t.re = 1
  imagPart : 4*(t.im*t.im) = 3
  row : G → V
  separates : ∀ g x : G, g ≠ 1 →
    row (g*x) ≠ row (g⁻¹*x) ∧ row (g*x) ≠ -row (g⁻¹*x)
  traceLaw : ∀ (w : Word) (x : G) (i : Fin 4),
    row (val r s w*x) i + row ((val r s w)⁻¹*x) i =
    eval t (tr (coeff w)) * row x i

def H (M : Model) (x : G) : ℝ := ∑ i, normSq (M.row x i)

theorem arithmetic (M : Model) (u v : ℤ) (ne : eval M.t (2*u,2*v) ≠ 0) :
    4 ≤ normSq (eval M.t (2*u,2*v)) := by
  have e : normSq (eval M.t (2*u,2*v)) = 4 * ((u:ℝ)*u + u*v + v*v) := by
    simp [eval,normSq_apply]
    have h : M.t.re = 1/2 := by linarith [M.realPart]
    rw [h]
    linear_combination (v:ℝ)^2 * M.imagPart
  have p : (1:ℤ) ≤ u*u + u*v + v*v := by
    have h : 0 < u*u + u*v + v*v := by
      by_contra! h
      have hv : v = 0 := by nlinarith [sq_nonneg (2*u+v),sq_nonneg v]
      have hu : u = 0 := by subst v; nlinarith [sq_nonneg u]
      apply ne
      simp [eval,hu,hv]
    omega
  have hr : (1:ℝ) ≤ (u:ℝ)*u + u*v + v*v := by exact_mod_cast p
  linarith

theorem traceBound (M : Model) (g x : G) (kg : g ∈ K) (ng : g ≠ 1) :
    ∃ t : ℂ, 4 ≤ normSq t ∧
    ∀ i, M.row (g*x) i + M.row (g⁻¹*x) i = t * M.row x i := by
  obtain ⟨w,rfl⟩ := represented g
  obtain ⟨u,v,h⟩ := even_trace w kg
  have eq := M.traceLaw w x
  rw [h] at eq
  refine ⟨_,arithmetic M u v ?_,eq⟩
  intro bad
  apply (M.separates _ x ng).2
  funext i
  have e := eq i
  rw [bad,zero_mul] at e
  exact eq_neg_of_add_eq_zero_left e

theorem escapeOf (M : Model) (g x : G) (ng : g ≠ 1)
    (t : ℂ) (ht : 4 ≤ normSq t)
    (e : ∀ i, M.row (g*x) i + M.row (g⁻¹*x) i = t * M.row x i) :
    H M x < H M (g*x) ∨ H M x < H M (g⁻¹*x) := by
  have step (i : Fin 4) :
      4 * normSq (M.row x i) + normSq (M.row (g*x) i - M.row (g⁻¹*x) i)
      ≤ 2 * normSq (M.row (g*x) i) + 2 * normSq (M.row (g⁻¹*x) i) := by
    have h := congrArg normSq (e i)
    rw [normSq_add,normSq_mul] at h
    rw [normSq_sub]
    linarith only [h,mul_le_mul_of_nonneg_right ht (normSq_nonneg (M.row x i))]
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ => step i
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at h
  have pos : 0 < ∑ i, normSq (M.row (g*x) i - M.row (g⁻¹*x) i) := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (M.separates _ x ng).1
    exact Finset.sum_pos' (fun j _ => normSq_nonneg _)
      ⟨i,Finset.mem_univ _,normSq_pos.mpr (sub_ne_zero.mpr hi)⟩
  unfold H
  by_contra! stop
  linarith only [h,pos,stop.1,stop.2]

theorem escape (M : Model) (g x : G) (kg : g ∈ K) (ng : g ≠ 1) :
    H M x < H M (g*x) ∨ H M x < H M (g⁻¹*x) := by
  obtain ⟨t,ht,e⟩ := traceBound M g x kg ng
  exact escapeOf M g x ng t ht e

theorem kernelDiffuse (M : Model) : Diffuse K := by
  rintro S ⟨ne,bad⟩
  obtain ⟨x,hx,top⟩ := Finset.exists_max_image S (fun x : K => H M x) ne
  obtain ⟨g,ng,hy,hz⟩ := bad x hx
  have n : (g:G) ≠ 1 := fun h => ng (Subtype.ext h)
  rcases escape M g x g.property n with c|c
  · exact c.not_ge (top _ hy)
  · exact c.not_ge (top _ hz)

theorem kernelUP (M : Model) : UniqueProds K := diffuse_up (kernelDiffuse M)

theorem liftUnique (M : Model) (A B : Finset G) (a b : G) (ha : a ∈ A) (hb : b ∈ B)
    (h : ∀ x ∈ A, ∀ y ∈ B, χ x * χ y = χ a * χ b → χ x = χ a) :
    ∃ x ∈ A, ∃ y ∈ B, UniqueMul A B x y := by
  classical
  let D := (A ×ˢ B).filter (fun p => χ p.1 = χ a ∧ χ p.2 = χ b)
  have ne : D.Nonempty := ⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩,rfl,rfl⟩⟩
  obtain ⟨⟨x,y⟩,p,top⟩ := Finset.exists_max_image D (fun q => H M (q.1*q.2)) ne
  obtain ⟨f,hx,hy⟩ := Finset.mem_filter.mp p
  obtain ⟨xa,yb⟩ := Finset.mem_product.mp f
  change χ x = χ a at hx
  change χ y = χ b at hy
  refine ⟨x,xa,y,yb,?_⟩
  intro u v hu hv eq
  have p : χ u * χ v = χ a * χ b := by rw [← map_mul,eq,map_mul,hx,hy]
  have iu := h u hu v hv p
  have iv : χ v = χ b := mul_left_cancel (iu ▸ p : χ a * χ v = χ a * χ b)
  by_cases e : u=x
  · subst u; exact ⟨rfl,mul_left_cancel eq⟩
  have k : u*x⁻¹ ∈ K := by
    change χ (u*x⁻¹) = 1
    rw [map_mul,map_inv,iu,hx,mul_inv_cancel]
  have up : H M (u*y) ≤ H M (x*y) :=
    top (u,y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu,yb⟩,iu,hy⟩)
  have vp : H M (x*v) ≤ H M (x*y) :=
    top (x,v) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨xa,hv⟩,hx,iv⟩)
  rcases escape M (u*x⁻¹) (x*y) k (mt mul_inv_eq_one.mp e) with c|c
  · rw [mul_assoc,inv_mul_cancel_left] at c
    exact False.elim (c.not_ge up)
  · have move : (u*x⁻¹)⁻¹*(x*y)=x*v := by
      rw [←eq,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left]
    rw [move] at c
    exact False.elim (c.not_ge vp)
end
end Five
