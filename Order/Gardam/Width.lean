module

public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! Widths in the Laurent ring of the torus. A leading face need not be a
point. Unique sums on two leading faces give a coefficient that survives. -/

@[expose] public section

noncomputable section
namespace Cuts
open AddMonoidAlgebra Finset
open scoped Pointwise Classical
abbrev L := ℤ × ℤ
abbrev Line := L →+ ℤ
abbrev Poly (k : Type*) [Field k] := AddMonoidAlgebra k L
variable {k : Type*} [Field k] {f g : Poly k} (p : Line)

theorem supp (hf : f ≠ 0) : f.coeff.support.Nonempty :=
  Finsupp.support_nonempty_iff.mpr fun h => hf (coeff_injective (h.trans coeff_zero.symm))

def top (f : Poly k) : ℤ := if h : f = 0 then 0 else
  p (Classical.choose (Finset.exists_max_image _ p (supp h)))

theorem peak (hf : f ≠ 0) :
    (∃ v ∈ f.coeff.support, p v = top p f) ∧
    ∀ v ∈ f.coeff.support, p v ≤ top p f := by
  unfold top
  rw [dite_eq_right hf]
  have h := Classical.choose_spec (Finset.exists_max_image _ p (supp hf))
  exact ⟨⟨_,h.1,rfl⟩, h.2⟩

theorem top_mul (hf : f ≠ 0) (hg : g ≠ 0) :
    top p (f*g) = top p f + top p g := by
  obtain ⟨⟨x,hx,ex⟩,u⟩ := peak p hf
  obtain ⟨⟨y,hy,ey⟩,v⟩ := peak p hg
  obtain ⟨⟨z,hz,ez⟩,w⟩ := peak p (mul_ne_zero hf hg)
  apply le_antisymm
  · obtain ⟨a,ha,b,hb,e⟩ := Finset.mem_add.mp (support_coeff_mul_subset f g hz)
    rw [← ez,← e,map_add]
    exact add_le_add (u _ ha) (v _ hb)
  let A := f.coeff.support.filter fun a => p a = top p f
  let B := g.coeff.support.filter fun b => p b = top p g
  have am : A.Nonempty := ⟨x,mem_filter.mpr ⟨hx,ex⟩⟩
  have bm : B.Nonempty := ⟨y,mem_filter.mpr ⟨hy,ey⟩⟩
  obtain ⟨a,ha,b,hb,h⟩ := UniqueSums.uniqueAdd_of_nonempty am bm
  obtain ⟨a0,a1⟩ := mem_filter.mp ha
  obtain ⟨b0,b1⟩ := mem_filter.mp hb
  have hu : UniqueAdd f.coeff.support g.coeff.support a b := by
    intro i j hi hj e
    have lt := u i hi
    have rt := v j hj
    have eq := congrArg p e
    rw [map_add,map_add,a1,b1] at eq
    exact h (mem_filter.mpr ⟨hi,by omega⟩) (mem_filter.mpr ⟨hj,by omega⟩) e
  have mem : a+b ∈ (f*g).coeff.support := by
    rw [Finsupp.mem_support_iff, coeff_mul_add_of_uniqueAdd hu]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp a0) (Finsupp.mem_support_iff.mp b0)
  simpa only [map_add,a1,b1] using w _ mem

theorem top_sub (hf : f ≠ 0) (hg : g ≠ 0) (h : top p f ≠ top p g) :
    f-g ≠ 0 ∧ top p (f-g) = max (top p f) (top p g) := by
  have hn : f-g ≠ 0 := sub_ne_zero.mpr (fun e => h (congrArg (top p) e))
  obtain ⟨⟨x,hx,ex⟩,u⟩ := peak p hf
  obtain ⟨⟨y,hy,ey⟩,v⟩ := peak p hg
  obtain ⟨⟨z,hz,ez⟩,w⟩ := peak p hn
  refine ⟨hn,le_antisymm ?_ ?_⟩
  · rw [← ez]
    by_cases hz' : z ∈ f.coeff.support
    · exact le_max_of_le_left (u _ hz')
    have hzg : z ∈ g.coeff.support := by
      rw [Finsupp.mem_support_iff,coeff_sub,Finsupp.sub_apply,
        Finsupp.notMem_support_iff.mp hz',zero_sub,neg_ne_zero] at hz
      exact Finsupp.mem_support_iff.mpr hz
    exact le_max_of_le_right (v _ hzg)
  rcases h.lt_or_gt with hlt|hgt
  · have m : y ∉ f.coeff.support := fun h' => by have := u _ h'; omega
    rw [max_eq_right hlt.le,← ey]
    apply w
    rw [Finsupp.mem_support_iff,coeff_sub,Finsupp.sub_apply,
      Finsupp.notMem_support_iff.mp m,zero_sub,neg_ne_zero]
    exact Finsupp.mem_support_iff.mp hy
  · have m : x ∉ g.coeff.support := fun h' => by have := v _ h'; omega
    rw [max_eq_left hgt.le,← ex]
    apply w
    rw [Finsupp.mem_support_iff,coeff_sub,Finsupp.sub_apply,
      Finsupp.notMem_support_iff.mp m,sub_zero]
    exact Finsupp.mem_support_iff.mp hx

def width (f : Poly k) := top p f + top (-p) f

theorem extreme (hf : f ≠ 0) :
    ∃ x ∈ f.coeff.support, ∃ y ∈ f.coeff.support, p x - p y = width p f := by
  obtain ⟨x,hx,ex⟩ := (peak p hf).1
  obtain ⟨y,hy,ey⟩ := (peak (-p) hf).1
  exact ⟨x,hx,y,hy,by rw [width,← ex,← ey,AddMonoidHom.neg_apply,sub_eq_add_neg]⟩

theorem spread {x y : L} (hx : x ∈ f.coeff.support) (hy : y ∈ f.coeff.support) :
    p x - p y ≤ width p f := by
  have hf : f ≠ 0 := by intro e; simp [e] at hx
  rw [width,sub_eq_add_neg]
  exact add_le_add ((peak p hf).2 _ hx) ((peak (-p) hf).2 _ hy)

theorem width_nn (hf : f ≠ 0) : 0 ≤ width p f := by
  obtain ⟨x,hx⟩ := supp hf
  simpa only [sub_self] using spread p hx hx

theorem width_mul (hf : f ≠ 0) (hg : g ≠ 0) :
    width p (f*g) = width p f + width p g := by
  simp only [width,top_mul _ hf hg]
  omega

theorem width_dvd (h : f ∣ g) (hg : g ≠ 0) : width p f ≤ width p g := by
  obtain ⟨z,rfl⟩ := h
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp hg
  rw [width_mul p a b]
  exact le_add_of_nonneg_right (width_nn p b)

theorem width_assoc (h : Associated f g) (hg : g ≠ 0) : width p f = width p g :=
  le_antisymm (width_dvd p h.dvd hg) (width_dvd p h.symm.dvd (h.ne_zero_iff.mpr hg))

theorem top_single (x : L) : top p (single x (1:k)) = p x := by
  have h : (single x (1:k) : Poly k) ≠ 0 := by simp
  obtain ⟨v,hv,e⟩ := (peak p h).1
  simp only [coeff_single,Finsupp.support_single _ one_ne_zero,mem_singleton] at hv
  exact e.symm.trans (congrArg p hv)

theorem width_unit (h : IsUnit f) : width p f = 0 := by
  have ha : Associated f 1 := associated_one_iff_isUnit.mpr h
  rw [width_assoc p ha one_ne_zero,width,one_def,top_single,top_single,map_zero,map_zero,zero_add]

structure Axis where
  y : L
  φ : Line
  σ : L ≃+ L
  one : φ y = 1
  fixed : ∀ v, φ (σ v) = φ v
  refl : ∀ v, σ v + v = (2 * φ v) • y

namespace Axis
variable (a : Axis)
def flip (f : Poly k) : Poly k := domCongr k k a.σ f
def Y (k : Type*) [Field k] : Poly k := single a.y 1

theorem Y_ne : a.Y k ≠ 0 := by simp [Y]
theorem flip_ne (hf : f ≠ 0) : a.flip f ≠ 0 := by simpa [flip] using hf

theorem flip_mem {x : L} (hx : x ∈ f.coeff.support) :
    a.σ x ∈ (a.flip f).coeff.support := by
  rw [flip,domCongr_support]
  exact mem_map.mpr ⟨_,hx,rfl⟩

theorem top_flip (hp : ∀ v, p (a.σ v) = p v) (hf : f ≠ 0) :
    top p (a.flip f) = top p f := by
  obtain ⟨⟨x,hx,ex⟩,b⟩ := peak p hf
  obtain ⟨⟨y,hy,ey⟩,c⟩ := peak p (a.flip_ne hf)
  apply le_antisymm
  · rw [flip,domCongr_support] at hy
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
    exact ey.symm.le.trans ((hp z).le.trans (b _ hz))
  · exact ex.symm.le.trans ((hp x).symm.le.trans (c _ (a.flip_mem hx)))

theorem width_flip (hf : f ≠ 0) : width a.φ (a.flip f) = width a.φ f := by
  rw [width, width, a.top_flip _ a.fixed hf,
    a.top_flip _ (fun v => by simp [a.fixed]) hf]

theorem compare (hn : p a.y ≠ 0) (hf : f ≠ 0) (hs : Associated (a.flip f) f) :
    width a.φ f ≤ width p f := by
  obtain ⟨x,hx,y,hy,e⟩ := extreme a.φ hf
  have u := a.flip_mem hx
  have v := a.flip_mem hy
  have s := width_assoc p hs hf
  have b (z : L) : p (a.σ z) + p z = 2 * a.φ z * p a.y := by
    rw [← map_add,a.refl,map_zsmul,smul_eq_mul]
  have h := width_nn a.φ hf
  rcases lt_or_gt_of_ne hn with hn|hn
  · have l := spread p hy hx
    have r := spread p v u
    have t := mul_le_mul_of_nonneg_left (show p a.y ≤ -1 by omega) h
    nlinarith [b x,b y,congrArg (· * p a.y) e]
  · have l := spread p hx hy
    have r := spread p u v
    have t := mul_le_mul_of_nonneg_left (show 1 ≤ p a.y by omega) h
    nlinarith [b x,b y,congrArg (· * p a.y) e]
end Axis
end Cuts
