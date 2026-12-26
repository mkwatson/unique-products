module
public import Order.Polycyclic.Reduction.Walk

/-! The uniform tracking estimate for finitely generated nilpotent groups,
including with torsion. No completion or passage to a Lie group. -/
@[expose] public section
namespace Poly
open Set Real Words
open scoped Pointwise
variable {G P J : Type} [Group G] [Fintype P]

theorem walk_scale (B : ℕ) (C : ℝ) (pc : 0 ≤ C) :
    ∃ r : ℕ, 0 < r ∧
      exp (((B*r:ℕ):ℝ)*(r:ℝ)⁻¹) * (0 + ((B*r:ℕ):ℝ)*(C*((r:ℝ)⁻¹)^2)) + (r:ℝ)⁻¹ ≤ 1 := by
  obtain ⟨r,hr⟩ := exists_nat_gt (exp B * B * C + 1)
  have pos : (0:ℝ) < r := (show (0:ℝ) < exp B * B * C + 1 by positivity).trans hr
  refine ⟨r,by exact_mod_cast pos,?_⟩
  rw [Nat.cast_mul,mul_inv_cancel_right₀ pos.ne']
  calc
    _ = (exp B * B * C + 1) / r := by field_simp; ring
    _ ≤ 1 := (div_le_one pos).mpr hr.le

theorem nil_short [Group.FG G] [Group.IsNilpotent G] [Finite J]
    (D : Grid G P) (X : Group.Generators G J) : Short (words X) D.v := by
  intro A fa R hr b bp
  let K := {g | ‖D.v g‖ ≤ R}
  obtain ⟨r,one,tag,fr⟩ := D.section_bounded R
  obtain ⟨U,fu,sub,rep,C,pc,localCost⟩ := Walk.alphabet
    (K := K) (words X).fg (Walk.finite_steps A fa b) r tag fr
  obtain ⟨B,pB,short⟩ := compression fu X.groupNorm
  obtain ⟨l,pl,scale⟩ := walk_scale B C pc
  refine ⟨B*l,Nat.mul_pos pB pl,fun W hw letters y h => ?_⟩
  have zero : D.v 1 = 0 := by simpa using (D.plus 1 1).symm
  have walk := walk_of_follows D bp W letters 1 y (R := R) (by simpa [zero]) (A := A)
    (by rwa [zero])
  rw [mul_one,hw] at walk
  have start : Words.W U (l:ℝ)⁻¹ 1 (1 * (r 1)⁻¹) 0 := by
    rw [one,inv_one,mul_one]; exact .one
  have small := walk.costs (by positivity : (0:ℝ) ≤ (l:ℝ)⁻¹) pc sub rep
    (fun q hq x hx a ha h' => localCost q hq x hx a ha h' _) start
  have le := short l pl _ (small.inc scale)
  change (X.wordLength _ : ℝ) < _ at le
  change X.wordLength _ < _
  exact_mod_cast le

theorem nil_tracking : NilTracking := by
  intro T _ _ _ _
  have := nil_infinite_ab T
  obtain ⟨P,fp,np,⟨D⟩⟩ := grid_exists T
  let _ := Fintype.ofFinite P
  obtain ⟨n,⟨X⟩⟩ := Group.fg_iff_nonempty_finite_generators.mp (inferInstance : Group.FG T)
  exact ⟨P,inferInstance,np,D,words X,nil_short D X⟩

theorem nilpotent_reduction [IsMulTorsionFree G] (h : Group.IsVirtuallyNilpotent G) :
    Reduction G := virtually_nilpotent h nil_tracking

theorem up_local_virtually_nilpotent (h : Group.IsVirtuallyNilpotent G) (up : UniqueProds G) :
    Fibres.Local G := by
  have := up_tf up
  exact (equivalences (nilpotent_reduction h)).1.mp up

end Poly
