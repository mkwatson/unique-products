module

public import Order.Units.Twist
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Tactic.Group

/-! Factorization in the group ring in the presence of a fibre reversal. -/

@[expose] public section

namespace Geo
open MonoidAlgebra Inversion
noncomputable section

/-- Two factorizations inside the fibre-preserving subring. The scalar
products D and E are also fixed by the reversing element C. -/
structure Factors {A : Type*} [Ring A] (C U M L D E : A) : Prop where
  m1 : M * (1 - U) = D
  m2 : (1 - U) * M = D
  l1 : L * (1 - U * (C * C)) = E
  l2 : (1 - U * (C * C)) * L = E
  dc : Commute D C
  ec : Commute E C
  el : Commute E M
  dl : Commute D L
  de : Commute D E

namespace Factors
variable {A : Type*} [Ring A] {C U M L D E : A} (a : Factors C U M L D E)

def K (C U M D : A) := D + (1 - C) * (M * U) * (1 + C)
def J (C U L E : A) := E - (1 - C) * (L * U) * (1 + C)
def ev (C U M : A) := M - C * (M * U) * C
def od (C U M : A) := M * U * C - C * (M * U)

include a
lemma splitK : K C U M D = ev C U M + od C U M := by
  unfold K ev od
  rw [← a.m1]
  noncomm_ring

lemma stepK : K C U M D * (1 - C) = (1 - C) * (M * (1 - U * (C * C))) := by
  have eq : M * (1 - U * (C * C)) = D + M * U * (1 - C * C) := by rw [← a.m1]; noncomm_ring
  unfold K
  rw [add_mul, mul_assoc _ (1 + C), show (1 + C) * (1 - C) = 1 - C * C by noncomm_ring, eq,
    ((Commute.one_right D).sub_right a.dc).eq, mul_add (1 - C) D, mul_assoc]

lemma stepJ : J C U L E * (1 - C) = (1 - C) * (L * (1 - U)) := by
  have eq : L * (1 - U) = E - L * U * (1 - C * C) := by rw [← a.l1]; noncomm_ring
  unfold J
  rw [sub_mul, mul_assoc _ (1 + C), show (1 + C) * (1 - C) = 1 - C * C by noncomm_ring, eq,
    ((Commute.one_right E).sub_right a.ec).eq, mul_sub (1 - C) E, mul_assoc]

lemma prod (reg : IsRightRegular (1 - C)) :
    K C U M D * J C U L E = D * E := by
  apply reg
  change K C U M D * J C U L E * (1 - C) = D * E * (1 - C)
  have eq : M * (1 - U * (C * C)) * (L * (1 - U)) = D * E := by
    rw [← mul_assoc _ L, mul_assoc M, a.l2, ← a.el.eq, mul_assoc, a.m1, a.de.eq]
  rw [mul_assoc, a.stepJ, ← mul_assoc, a.stepK, mul_assoc, eq]
  exact ((Commute.one_right (D * E)).sub_right (a.dc.mul_left a.ec)).symm.eq

lemma back (reg : IsRightRegular (1 - C)) :
    J C U L E * K C U M D = D * E := by
  apply reg
  change J C U L E * K C U M D * (1 - C) = D * E * (1 - C)
  have eq : L * (1 - U) * (M * (1 - U * (C * C))) = D * E := by
    rw [← mul_assoc _ M, mul_assoc L, a.m2, ← a.dl.eq, mul_assoc, a.l1]
  rw [mul_assoc, a.stepK, ← mul_assoc, a.stepJ, mul_assoc, eq]
  exact ((Commute.one_right (D * E)).sub_right (a.dc.mul_left a.ec)).symm.eq

lemma oddNZ (reg : IsRightRegular M) (ne : ¬ Commute U C) : od C U M ≠ 0 := by
  intro e
  have k : Commute (M * U) C := sub_eq_zero.mp e
  have mc : Commute M C := by
    have q := a.dc.add_left k
    rwa [← a.m1, mul_sub, mul_one, sub_add_cancel] at q
  have q : Commute (1 - U) C :=
    commute_cancel reg mc (a.m2.symm ▸ a.dc : Commute ((1 - U) * M) C)
  exact ne (by simpa using (Commute.one_left C).sub_left q)

lemma evenNZ (reg : IsRightRegular M) (rc : IsRightRegular C)
    (ne : C * (1 - U) * C * U ≠ 1 - U) : ev C U M ≠ 0 := by
  intro e
  have q : M = C * (M * U) * C := sub_eq_zero.mp e
  have mu : U * M = M * U := by
    have t := a.m2.trans a.m1.symm
    rw [sub_mul, mul_sub, one_mul, mul_one] at t
    simpa using congrArg (fun v => M - v) t
  apply ne
  apply reg
  apply rc
  change C * (1 - U) * C * U * M * C = (1 - U) * M * C
  rw [mul_assoc _ U M, mu, mul_assoc _ C (M * U), mul_assoc _ (C * (M * U)), ← q,
    mul_assoc C, a.m2, a.dc.eq]

end Factors

open Factors
variable {R G : Type*} [Ring R] [Nontrivial R] [Group G]
local notation "ι" => of R G
local notation "A" => MonoidAlgebra R G

theorem crosscap {t c : G} {U M L D E H : A}
    (long : InfinitePowers t) (longC : InfinitePowers c) (flip : c * t = t⁻¹ * c)
    (fac : Factors (ι c) U M L D E)
    (um : Commute U (ι t)) (mm : Commute M (ι t))
    (oddTest : ¬ Commute U (ι c)) (evenTest : ι c * (1 - U) * ι c * U ≠ 1 - U)
    (gap : H * (D * E) = ι t - ι t⁻¹) (gap' : (D * E) * H = ι t - ι t⁻¹) :
    TraceUnit R t := by
  have reg : IsRightRegular M := by
    have r := (gapReg R long).right
    rw [← gap', ← fac.m1] at r
    exact r.of_mul.of_mul.of_mul
  have ic (a : A) (h : Commute a (ι t)) : Commute a (ι t⁻¹) := by
    apply (monoReg R t).right
    change a * ι t⁻¹ * ι t = ι t⁻¹ * a * ι t
    rw [mul_assoc, mul_assoc, h.eq, ← mul_assoc (ι t⁻¹), ← map_mul, inv_mul_cancel,
      map_one, one_mul, mul_one]
  have f := (show SemiconjBy c t t⁻¹ from flip)
  have i := f.inv_right
  rw [inv_inv] at i
  have ct := f.map (of R G)
  have ci := i.map (of R G)
  have h := mm.mul_left um
  have h' := ic _ h
  have e : Commute (ev (ι c) U M) (ι t) :=
    mm.sub_left ((ci.mul_left (show SemiconjBy _ _ _ from h')).mul_left ct)
  have o : SemiconjBy (od (ι c) U M) (ι t) (ι t⁻¹) :=
    ((show SemiconjBy _ _ _ from h').mul_left ct).sub_left (ct.mul_left h)
  have o' : SemiconjBy (od (ι c) U M) (ι t⁻¹) (ι t) :=
    ((show SemiconjBy _ _ _ from h).mul_left ci).sub_left (ci.mul_left h')
  have s : Split (ι t) (ι t⁻¹) (K (ι c) U M D) := ⟨_, _, fac.splitK, e, ic _ e, o, o'⟩
  exact conjugate long (fac.prod (diffReg R longC).right) (fac.back (diffReg R longC).right)
    gap gap' s (by
      intro k
      have r := k.sub_left e
      rw [fac.splitK, add_sub_cancel_left] at r
      exact fac.oddNZ reg oddTest (split_unique (gapReg R long) r o rfl)) (by
      intro k
      have r := k.sub_left o
      rw [fac.splitK, add_sub_cancel_right] at r
      exact fac.evenNZ reg (monoReg R c).right evenTest (split_unique (gapReg R long) e r rfl))
end

end Geo
