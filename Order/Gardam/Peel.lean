module

public import Order.Gardam.Norm
public import Mathlib.Data.Int.Interval

/-! Peel the left end of an element with a left inverse up to a torus
coefficient. All operations use integral coefficients. The hypotheses
below are the coefficient rules in the reduced lift basis. -/

@[expose] public section

noncomputable section
namespace Cuts
open scoped Classical

def sign (r : Bool) : ℤ := if r then 1 else -1
def prod (i j : ℤ) : ℤ := if i%2 = 0 then i+j else i-j
def endpt (r : Bool) (m : ℕ) : ℤ := sign r * m

variable {k S : Type*} [Field k] [Ring S]

structure Table (k S : Type*) [Field k] [Ring S] where
  axis : Bool → Axis
  cf : S → ℤ → Poly k
  finite : ∀ u, ∃ n : ℕ, ∀ i, cf u i ≠ 0 → i.natAbs ≤ n
  nonempty : ∀ u, u ≠ 0 → ∃ i, cf u i ≠ 0
  block : Bool → Poly k → Poly k → S
  scalar : Poly k → S
  scalar_mul : ∀ f g, scalar (f*g) = scalar f * scalar g
  scalar_one : scalar 1 = 1
  scalar_ne : ∀ f, f ≠ 0 → scalar f ≠ 0
  scalar_cf : ∀ d u i, cf (scalar d * u) i = d * cf u i
  scalar_zero_outside : ∀ f i, i ≠ 0 → cf (scalar f) i = 0
  unique : ∀ u v i j, cf u i ≠ 0 → cf v j ≠ 0 →
    (∀ x y, cf u x ≠ 0 → cf v y ≠ 0 → prod x y = prod i j → x = i ∧ y = j) →
    cf (u*v) (prod i j) ≠ 0
  clear : ∀ u f, f ≠ 0 → ∃ v g, g ≠ 0 ∧ v * scalar f = scalar g * u
  adj : ∀ r f g, block r f g * block r ((axis r).flip f) (-g) =
    scalar ((axis r).delta f g)
  pair : ∀ r f g u i, sign r * i ≤ 0 →
    cf (block r f g * u) i =
      f * cf u i + (axis r).Y k * g * (axis r).flip (cf u (sign r - i)) ∧
    cf (block r f g * u) (sign r - i) =
      f * cf u (sign r - i) + g * (axis r).flip (cf u i)

namespace Table

variable (T : Table k S) {u v : S} {r : Bool} {m : ℕ}

def Good (u : S) := ∃ v d, d ≠ 0 ∧ v*u = T.scalar d
def At (u : S) (i : ℤ) := T.cf u i ≠ 0
def Peak (u : S) (r : Bool) (m : ℕ) :=
  T.At u (endpt r m) ∧ ∀ i, T.At u i → i.natAbs ≤ m
def Thin (u : S) := ∃ i, ∀ j, T.At u j → j = i

theorem Good.ne {T : Table k S} (h : T.Good u) : u ≠ 0 := by
  obtain ⟨v,d,n,e⟩ := h
  intro q
  rw [q,mul_zero] at e
  exact T.scalar_ne _ n e.symm

theorem peak (hu : u ≠ 0) : ∃ r m, T.Peak u r m := by
  obtain ⟨n,e⟩ := T.finite u
  obtain ⟨i,hi⟩ := T.nonempty u hu
  let s := (Finset.Icc (-(n:ℤ)) n).filter (fun j => T.At u j)
  have mem (x) (hx : T.At u x) : x ∈ s := by
    have := e x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega),hx⟩
  obtain ⟨x,hx,max⟩ := Finset.exists_max_image s Int.natAbs ⟨_,mem i hi⟩
  obtain ⟨_,z⟩ := Finset.mem_filter.mp hx
  have op : ∃ t, endpt t x.natAbs = x := by
    by_cases h : x < 0
    · exact ⟨false,by simp [endpt,sign,abs_of_neg h]⟩
    exact ⟨true,by simp [endpt,sign,abs_of_nonneg (le_of_not_gt h)]⟩
  obtain ⟨t,ht⟩ := op
  exact ⟨t,_,ht.symm ▸ z,fun j h => max j (mem j h)⟩

/-- Two opposite peaks of equal positive length would expose a unique
outer product against an extreme term of the left inverse. -/
theorem one_end (good : T.Good u) (h : T.Peak u r (m+1)) :
    ¬T.At u (endpt (!r) (m+1)) := by
  intro z
  obtain ⟨v,d,hd,e⟩ := good
  have vn : v ≠ 0 := fun q => T.scalar_ne d hd (by rw [←e,q,zero_mul])
  obtain ⟨t,n,hv,b⟩ := T.peak vn
  let i := endpt t n
  have opposite : ∃ j, T.At u j ∧ (prod i j = (n:ℤ)+m+1 ∨ prod i j = -((n:ℤ)+m+1)) := by
    have opt : ∀ j, j = (m:ℤ)+1 ∨ j = -((m:ℤ)+1) → T.At u j := by
      intro j hj
      have q : j = endpt r (m+1) ∨ j = endpt (!r) (m+1) := by
        cases r <;> simp [endpt,sign] <;> omega
      exact q.elim (fun l => l.symm ▸ h.1) (fun l => l.symm ▸ z)
    by_cases hi : i%2 = 0
    · refine ⟨(if 0 ≤ i then (m:ℤ)+1 else -((m:ℤ)+1)),opt _ (by split <;> omega),?_⟩
      rw [prod,ite_eq_left hi]
      have aux : i = n ∨ i = -(n:ℤ) := by cases t <;> simp [i,endpt,sign]
      split <;> omega
    refine ⟨if 0 ≤ i then -((m:ℤ)+1) else (m:ℤ)+1,opt _ (by split <;> omega),?_⟩
    rw [prod,ite_eq_right hi]
    have aux : i = n ∨ i = -(n:ℤ) := by cases t <;> simp [i,endpt,sign]
    split <;> omega
  obtain ⟨j,hj,q⟩ := opposite
  have emax := T.unique v u i j hv hj (by
    intro x y hx hy eq
    have bx := b x hx
    have by' := h.2 y hy
    have bi := b i hv
    have bj := h.2 j hj
    unfold prod at eq q
    split_ifs at eq q <;> omega)
  rw [e,T.scalar_zero_outside _ _ (by omega)] at emax
  exact emax rfl

def remove (r : Bool) (f g : Poly k) (u : S) :=
  T.block r ((T.axis r).flip f) (-g) * u

theorem preserve (h : T.Good u) (r : Bool) (f : Poly k) {g : Poly k} (hg : g ≠ 0) :
    T.Good (T.remove r f g u) := by
  obtain ⟨v,d,n,e⟩ := h
  obtain ⟨w,z,nz,p⟩ := T.clear v _ ((T.axis r).bound f hg).1
  refine ⟨w*T.block r f g,z*d,mul_ne_zero nz n,?_⟩
  rw [remove,←mul_assoc,mul_assoc w,T.adj,p,mul_assoc,e,T.scalar_mul]

theorem step (h : T.Good u) (e : T.Peak u r (m+1)) :
    ∃ f g, g ≠ 0 ∧ T.Good (T.remove r f g u) ∧
    T.Peak (T.remove r f g u) (!r) m := by
  let i := endpt (!r) m
  let j := endpt r (m+1)
  have ij : sign r - i = j := by cases r <;> simp [i,j,endpt,sign] <;> omega
  have le : sign r * i ≤ 0 := by cases r <;> simp [i,endpt,sign]
  let f := T.cf u i
  let g := T.cf u j
  have hg : g ≠ 0 := e.1
  refine ⟨f,g,hg,T.preserve h r f hg,?_,?_⟩
  · have a := (T.pair r ((T.axis r).flip f) (-g) u i le).1
    rw [ij] at a
    change T.cf (T.remove r f g u) i ≠ 0
    rw [remove,a,show T.cf u i = f from rfl,show T.cf u j = g from rfl]
    convert ((T.axis r).bound f hg).1 using 1
    unfold Axis.delta
    ring
  · intro x hx
    have no := T.one_end h e
    have miss (v : ℤ) (b : m+1 < v.natAbs ∨ v = endpt (!r) (m+1)) :
        T.cf u v = 0 := by
      by_contra hv
      rcases b with l|rfl
      · exact (not_lt.mpr (e.2 v hv)) l
      exact no hv
    by_contra! lt
    apply hx
    unfold remove
    by_cases sx : sign r * x ≤ 0
    · rw [(T.pair _ _ _ _ x sx).1,miss x (by cases r <;> simp [endpt,sign] at * <;> omega),
        miss (sign r - x) (by cases r <;> simp [sign] at * <;> omega)]
      simp [Axis.flip]
    have l : sign r * (sign r-x) ≤ 0 := by cases r <;> simp [sign] at * <;> omega
    have a := (T.pair r ((T.axis r).flip f) (-g) u (sign r-x) l).2
    rw [sub_sub_cancel] at a
    rw [a]
    by_cases xe : x = j
    · rw [xe, show sign r - j = i by omega,show T.cf u i = f from rfl,show T.cf u j = g from rfl]
      ring
    have o : m+1 < x.natAbs := by cases r <;> simp [j,sign,endpt] at xe sx <;> omega
    rw [miss x (.inl o),miss (sign r-x) (by cases r <;> simp [endpt,sign] at * <;> omega)]
    simp [Axis.flip]
end Table
end Cuts
