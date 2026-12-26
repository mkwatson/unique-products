module
public import Order.Polycyclic.Reduction.Metric
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Integral coordinates on the free part of an abelianization. -/
@[expose] public section
noncomputable section
namespace Poly
open Set Filter Topology
variable {L P : Type} [Group L]

structure Grid (L P : Type) [Group L] where
  z : L → P → ℤ
  add : ∀ x y, z (x*y) = z x + z y
  onto : Function.Surjective z
  ker : ∀ x, z x = 0 → ∃ n : ℕ, n ≠ 0 ∧ x^n ∈ commutator L

theorem grid_exists (L : Type) [Group L] [Group.FG L] [Infinite (Abelianization L)] :
    ∃ P : Type, Finite P ∧ Nonempty P ∧ Nonempty (Grid L P) := by
  let A := Additive (Abelianization L)
  let T := AddCommGroup.torsion A
  let Q := A ⧸ T
  let π := QuotientAddGroup.mk' T
  let _ : Group.FG (Abelianization L) := QuotientGroup.fg _
  let _ : AddGroup.FG A := inferInstanceAs (AddGroup.FG (Additive (Abelianization L)))
  have nz : Nontrivial Q := by
    by_contra! sub
    have tor : IsAddTorsion A := by
      apply AddCommGroup.torsion_eq_top_iff.mp
      exact top_unique fun x _ => (QuotientAddGroup.eq_zero_iff (N := T) x).mp
        (Subsingleton.elim (π x) 0)
    have fi := AddCommGroup.finite_of_fg_isAddTorsion A tor
    let _ : Finite (Abelianization L) := Finite.of_injective Additive.ofMul Additive.ofMul.injective
    exact (inferInstance : Infinite (Abelianization L)).false
  obtain ⟨P,fp,np,⟨e⟩⟩ := Odd.Affine.basis_exists Q
  refine ⟨P,fp,np,⟨fun x => e (π (Odd.Affine.tag x)), ?_, ?_, ?_⟩⟩
  · intro x y
    rw [Odd.Affine.tag_mul,map_add,map_add]
  · exact e.surjective.comp ((QuotientAddGroup.mk'_surjective T).comp Odd.Affine.onto)
  intro x hx
  have hx' : Odd.Affine.tag x ∈ T :=
    (QuotientAddGroup.eq_zero_iff (N := T) _).mp (e.injective (hx.trans (map_zero e).symm))
  obtain ⟨n,pn,hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (AddCommGroup.mem_torsion _ |>.mp hx')
  refine ⟨n,pn.ne',?_⟩
  rw [← Abelianization.ker_of,MonoidHom.mem_ker,map_pow]
  exact Additive.ofMul.injective hn

abbrev Euclid (P : Type) := EuclideanSpace ℝ P

namespace Grid
variable (D : Grid L P)

theorem zero : D.z 1 = 0 := by simpa using (D.add 1 1).symm
theorem inv (a : L) : D.z a⁻¹ = - D.z a :=
  eq_neg_of_add_eq_zero_left (by rw [← D.add, inv_mul_cancel,D.zero])

def v (x : L) : Euclid P := WithLp.toLp 2 (fun i => (D.z x i : ℝ))

theorem plus (x y : L) : D.v (x*y) = D.v x + D.v y := by
  ext i
  simp [v, D.add]

theorem neg (x : L) : D.v x⁻¹ = - D.v x := by
  ext i
  simp [v, D.inv]

theorem same {V : Type} [AddCommGroup V] [IsAddTorsionFree V] (f : L → V)
    (add : ∀ a b, f (a*b) = f a + f b) {x y : L} (h : D.z x = D.z y) : f x = f y := by
  let φ : L →* Multiplicative V := MonoidHom.mk' (fun a => Multiplicative.ofAdd (f a))
    (fun a b => congrArg Multiplicative.ofAdd (add a b))
  obtain ⟨n,pn,hn⟩ := D.ker (x * y⁻¹) (by rw [D.add,D.inv,h,add_neg_cancel])
  rw [← Abelianization.ker_of,MonoidHom.mem_ker] at hn
  have e : φ (x * y⁻¹) ^ n = 1 := by
    rw [← map_pow,← Abelianization.lift_apply_of φ,hn,map_one]
  rw [pow_eq_one_iff_left pn,map_mul,map_inv,mul_inv_eq_one] at e
  exact Multiplicative.ofAdd.injective e

variable [Fintype P]

/-- Any additive vector-valued function on L extends through the grid. -/
theorem extend {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : L → V) (add : ∀ a b, f (a*b) = f a + f b) :
    ∃ F : Euclid P →L[ℝ] V, ∀ a, F (D.v a) = f a := by
  classical
  have : HasUniqueDiv V := .of_isTorsionFree ℝ V
  choose s hs using D.onto
  let g : (P → ℤ) →+ V := AddMonoidHom.mk' (fun a => f (s a)) (by
    intro a b
    rw [← add]
    exact D.same f add (by rw [hs,D.add,hs,hs]))
  let e (i : P) := Pi.single (M := fun _ => ℤ) i 1
  let pr (i : P) : Euclid P →L[ℝ] ℝ := PiLp.proj 2 (fun _ : P => ℝ) i
  refine ⟨∑ i, (pr i).smulRight (g (e i)),fun a => ?_⟩
  have hit : g (D.z a) = f a := D.same f add (hs _)
  calc
    _ = ∑ i, D.z a i • g (e i) := by
      rw [sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [ContinuousLinearMap.smulRight_apply,← Int.cast_smul_eq_zsmul ℝ]
      rfl
    _ = g (D.z a) := by
      conv => rhs; rw [pi_eq_sum_univ' (D.z a), map_sum]
      simp only [map_zsmul,e]
    _ = _ := hit

/-- A unit covector must detect an actual group element. -/
theorem detects (u : Euclid P) (hu : u ∈ Metric.sphere (0 : Euclid P) 1) :
    ∃ a : L, inner ℝ u (D.v a) ≠ 0 := by
  classical
  by_contra! bad
  have uz : u = 0 := by
    ext i
    obtain ⟨a,ha⟩ := D.onto (Pi.single (M := fun _ => ℤ) i 1)
    have e : D.v a = EuclideanSpace.single i 1 := by
      ext j
      by_cases ji : j = i <;> simp [v,ha,Pi.single_apply,ji]
    simpa [e,EuclideanSpace.inner_single_right] using bad a
  simp [uz] at hu

theorem round (w : Euclid P) : ∃ (a : ℕ → L) (C : ℝ),
    ∀ n : ℕ, ‖D.v (a n) - (n:ℝ) • w‖ ≤ C := by
  choose s hs using D.onto
  let z (n : ℕ) (i : P) := ⌊(n:ℝ) * w i⌋
  refine ⟨fun n => s (z n), Real.sqrt (Fintype.card P), fun n => ?_⟩
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _i : P, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      simp only [v,hs,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,Real.norm_eq_abs,
        sq_abs,z]
      nlinarith [Int.floor_le ((n:ℝ) * w i),Int.lt_floor_add_one ((n:ℝ) * w i)]
    _ = _ := by simp

theorem bounded (R : ℝ) : (D.z '' {x | ‖D.v x‖ ≤ R}).Finite := by
  classical
  obtain ⟨m,hm⟩ := exists_int_gt R
  refine (Set.finite_Icc (fun _ : P => -m) (fun _ : P => m)).subset ?_
  rintro _ ⟨x,hx,rfl⟩
  have h (i : P) : |D.z x i| ≤ m := by
    have le := ((PiLp.norm_apply_le (D.v x) i).trans hx).trans hm.le
    change ‖(D.z x i : ℝ)‖ ≤ _ at le
    rw [Real.norm_eq_abs] at le
    exact_mod_cast le
  exact ⟨fun i => (abs_le.mp (h i)).1,fun i => (abs_le.mp (h i)).2⟩

theorem proper [IsMulCommutative L] [IsMulTorsionFree L] (R : ℝ) :
    {x | ‖D.v x‖ ≤ R}.Finite := by
  apply Set.Finite.of_finite_image (D.bounded R)
  intro x _ y _ h
  obtain ⟨n,pn,hn⟩ := D.ker (x * y⁻¹) (by rw [D.add,D.inv,h,add_neg_cancel])
  rwa [commutator_eq_bot, Subgroup.mem_bot,pow_eq_one_iff_left pn,mul_inv_eq_one] at hn

end Grid
end Poly
