module

public import Order.Gardam.GroupRing
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

@[expose] public section

noncomputable section
namespace Cuts
/-- A gcd up to association, also testing arbitrary common multiples. -/
def Content {R I : Type*} [CommRing R] (z : I → R) (m : R) : Prop :=
  ∀ d t, d ∣ t * m ↔ ∀ i, d ∣ t * z i

namespace Index
open Associates
local notation "mk" => Associates.mk
variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]

omit [IsDomain R] in
private theorem laurent : UniqueFactorizationMonoid (LaurentPolynomial R) :=
  UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers (Polynomial.X : Polynomial R)) _

instance polyUF {k : Type*} [Field k] : UniqueFactorizationMonoid (Poly k) := by
  apply AddMonoidAlgebra.curryRingEquiv.toMulEquiv.symm.uniqueFactorizationMonoid
  have : UniqueFactorizationMonoid (LaurentPolynomial k) := laurent
  exact laurent (R := LaurentPolynomial k)

open scoped Classical
theorem finite_content {ι : Type*} (f : ι → R) : ∃ h, Content f h := by
  let : NormalizedGCDMonoid R := Classical.choice inferInstance
  let : WellFoundedLT (Associates R) := WfDvdMonoid.wellFoundedLT_associates
  let g (s : Finset ι) := mk (s.gcd f)
  obtain ⟨a,⟨s,rfl⟩,min⟩ := wellFounded_lt.has_min (Set.range g) ⟨_,∅,rfl⟩
  have div (i : ι) : s.gcd f ∣ f i := by
    have h : g (insert i s) ≤ g s := mk_le_mk_iff_dvd.mpr
      (Finset.gcd_mono (Finset.subset_insert _ _))
    have eq := h.eq_of_not_lt (min _ ⟨insert i s,rfl⟩)
    exact (mk_le_mk_iff_dvd.mp eq.ge).trans (Finset.gcd_dvd (Finset.mem_insert_self _ _))
  refine ⟨s.gcd f,fun d t => ⟨fun hd i => hd.trans (mul_dvd_mul_left _ (div i)),?_⟩⟩
  exact fun e => (Finset.dvd_gcd (s:=s) (f:=fun i => t * f i)
    (fun i _ => e i)).trans (Finset.gcd_mul_left' s f t).dvd

theorem stable {b : Associates R} (f : ℕ → Associates R) (h : Monotone f)
    (hb : b ≠ 0) (d : ∀ n, f n ∣ b) : ∃ n, ∀ i ≥ n, f i = f n := by
  choose p e using d
  let : WellFoundedLT (Associates R) := WfDvdMonoid.wellFoundedLT_associates
  obtain ⟨a,⟨n,rfl⟩,min⟩ := wellFounded_lt.has_min (Set.range p) ⟨_,0,rfl⟩
  refine ⟨n,fun i hi => ?_⟩
  have nn := mul_ne_zero_iff.mp ((e n) ▸ hb : f n * p n ≠ 0)
  obtain ⟨x,hx⟩ : f n ∣ f i := h hi
  have le : p i ≤ p n := by
    have hu := (e n).symm.trans (e i)
    rw [hx,mul_assoc] at hu
    exact show p i ∣ p n from (mul_left_cancel₀ nn.1 hu).symm ▸ dvd_mul_left _ _
  have eq := le.eq_of_not_lt (min _ ⟨i,rfl⟩)
  apply mul_right_cancel₀ nn.2
  rw [← e n,←eq,←e i]

def act (σ : R ≃+* R) : Associates R →* Associates R where
  toFun a := mk (σ (Quot.out a))
  map_one' := by
    apply mk_eq_one.mpr
    exact (mk_eq_one.mp (quot_out (1 : Associates R))).map σ
  map_mul' a b := by
    rw [mk_mul_mk,←map_mul]
    apply mk_eq_mk_iff_associated.mpr
    exact (mk_eq_mk_iff_associated.mp (by simp [←mk_mul_mk,quot_out])).map σ

omit [IsDomain R] [UniqueFactorizationMonoid R] in
@[simp] theorem act_mk (σ : R ≃+* R) (a : R) : act σ (mk a) = mk (σ a) := by
  exact mk_eq_mk_iff_associated.mpr
    ((mk_eq_mk_iff_associated.mp (quot_out (mk a))).map σ)
end Index
end Cuts
