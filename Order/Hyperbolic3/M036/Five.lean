module
public import Order.Hyperbolic3.M036.M44
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-! Trace parity and the index-five obstruction for m036(-3,2).
The geometric input is specified by Model in Kernel.lean. -/
@[expose] public section
namespace Five
open Proof Proof.L Extreme Witness.M44
abbrev G := GroupOfFilling
abbrev F := ZMod 5
abbrev Q := Multiplicative F
local instance : Fintype Q := Fintype.ofEquiv F Multiplicative.ofAdd
def degree (_ : Bool) : Q := Multiplicative.ofAdd 1
theorem relations (w : FreeGroup Bool) (h : w ∈ rels r s) :
    FreeGroup.lift degree w = 1 := by
  have he : FreeGroup.lift degree ∘ FreeGroup.of = degree := by
    funext i
    exact FreeGroup.lift_apply_of
  rcases (show w = ev FreeGroup.of r ∨ w = ev FreeGroup.of s by simpa [rels] using h) with h|h
  all_goals rw [h,ev_map,he]; decide +kernel

def χ : G →* Q := PresentedGroup.toGroup relations
abbrev K : Subgroup G := χ.ker
theorem onto : Function.Surjective χ := by
  have all : ∀ j : Q, ∃ i : Fin 5, (degree false)^i.val = j := by decide +kernel
  intro j
  obtain ⟨i,hi⟩ := all j
  exact ⟨(gen r s false)^i.val, by rw [map_pow,show χ (gen r s false) = degree false from
      PresentedGroup.toGroup.of relations,hi]⟩

lemma project (w : Word) : χ (val r s w) = ev degree w := by
  have he : χ ∘ gen r s = degree := by
    funext i
    exact PresentedGroup.toGroup.of relations
  exact (ev_map (gen r s) χ w).trans (by rw [he])

def written : Subgroup G where
  carrier := {x | ∃ w, val r s w = x}
  one_mem' := ⟨[],rfl⟩
  mul_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨x++y,ev_cat _ x y⟩
  inv_mem' := by
    rintro _ ⟨x,rfl⟩
    exact ⟨back x,ev_back _ x⟩
theorem represented (g : G) : ∃ w, val r s w = g := by
  suffices g ∈ written from this
  apply PresentedGroup.generated_by
  intro i
  cases i
  · exact ⟨[a],by simp [val,ev,letter,gen]⟩
  · exact ⟨[b],by simp [val,ev,letter,gen]⟩

-- A pair is the coefficient vector of u + v T, where T² = T − 1.
abbrev E (R : Type) := R × R
abbrev Four (R : Type) := E R × E R × E R × E R
variable {R : Type} [CommRing R]
def T (v : E R) : E R := (-v.2,v.1+v.2)
def Z (v : E R) : E R := (v.1+v.2,-v.1)
def tr (q : Four R) : E R :=
  let (u,v,w,h) := q
  u+u+T v+T w+Z h
def step (q : Four R) (c : L) : Four R :=
  let (u,v,w,h) := q
  match c with
  | a => (-v+Z w+Z w-T h,u+T v+T w+Z h,T w+h,-w)
  | A => (T u+v-Z w-Z w+T h,-u-T w-Z h,-h,w+T h)
  | b => (-w,-h,u+T w,v+T h)
  | B => (T u+w,T v+h,-u,-v)

def coeff (w : Word) : Four ℤ := w.foldl step ((1,0),0,0,0)
abbrev Bit := ZMod 2
def bit (e : E ℤ) : E Bit := (e.1,e.2)
def bits (q : Four ℤ) : Four Bit := (bit q.1,bit q.2.1,bit q.2.2.1,bit q.2.2.2)
lemma tr_bit (q : Four ℤ) : bit (tr q) = tr (bits q) := by
  rcases q with ⟨⟨_,_⟩,⟨_,_⟩,⟨_,_⟩,⟨_,_⟩⟩
  simp [tr,T,Z,bits,bit]
lemma step_bit (q : Four ℤ) (c : L) : bits (step q c) = step (bits q) c := by
  rcases q with ⟨⟨_,_⟩,⟨_,_⟩,⟨_,_⟩,⟨_,_⟩⟩
  cases c <;> simp [step,T,Z,bits,bit,sub_eq_add_neg]

def expected (j : Q) : E Bit :=
  if j = 1 then (0,0) else if j = degree false ∨ j = (degree false)⁻¹ then (0,1) else (1,1)

def fits (q : Four Bit) (j : Q) : Prop :=
  tr q = expected j ∧ tr (step q a) = expected (j * degree false)
instance (q : Four Bit) (j : Q) : Decidable (fits q j) := by unfold fits; infer_instance

private lemma tr_step_aa (q : Four Bit) : tr (step (step q a) a) = tr q + T (tr (step q a)) := by
  rcases q with ⟨⟨u0, u1⟩, ⟨v0, v1⟩, ⟨w0, w1⟩, ⟨h0, h1⟩⟩
  have h2 : (2 : Bit) = 0 := by decide +kernel
  refine Prod.ext ?_ ?_ <;> simp only [tr, step, T, Z, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]
  · linear_combination (-2 * u0 + v1 + w1 - h0 - h1) * h2
  · linear_combination (-2 * u1 - v0 - v1 - w0 - w1 + h0) * h2

private lemma tr_step_A (q : Four Bit) : tr (step q A) = T (tr q) + tr (step q a) := by
  rcases q with ⟨⟨u0, u1⟩, ⟨v0, v1⟩, ⟨w0, w1⟩, ⟨h0, h1⟩⟩
  have h2 : (2 : Bit) = 0 := by decide +kernel
  refine Prod.ext ?_ ?_ <;> simp only [tr, step, T, Z, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]
  · linear_combination (u1 + 3 * v0 + v1 - w0 - w1 - h0 - h1) * h2
  · linear_combination (-u0 - u1 - v0 + 2 * v1 + w0 + h0) * h2

private lemma tr_step_Aa (q : Four Bit) : tr (step (step q A) a) = tr q := by
  rcases q with ⟨⟨u0, u1⟩, ⟨v0, v1⟩, ⟨w0, w1⟩, ⟨h0, h1⟩⟩
  refine Prod.ext ?_ ?_ <;> simp only [tr, step, T, Z, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg] <;> ring

private lemma tr_step_b (q : Four Bit) : tr (step q b) = tr (step q a) := by
  rcases q with ⟨⟨u0, u1⟩, ⟨v0, v1⟩, ⟨w0, w1⟩, ⟨h0, h1⟩⟩
  have h2 : (2 : Bit) = 0 := by decide +kernel
  refine Prod.ext ?_ ?_ <;> simp only [tr, step, T, Z, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]
  · linear_combination (2 * v0 + v1 - 2 * w0 - w1) * h2
  · linear_combination (-v0 + v1 + w0 - w1) * h2

private lemma tr_step_ba (q : Four Bit) : tr (step (step q b) a) = tr q + T (tr (step q a)) := by
  rcases q with ⟨⟨u0, u1⟩, ⟨v0, v1⟩, ⟨w0, w1⟩, ⟨h0, h1⟩⟩
  have h2 : (2 : Bit) = 0 := by decide +kernel
  refine Prod.ext ?_ ?_ <;> simp only [tr, step, T, Z, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]
  · linear_combination (u1 + v0 + w1 + h0) * h2
  · linear_combination (-u0 - u1 + v1 - w0 - w1 + h1) * h2

private lemma tr_step_B (q : Four Bit) : tr (step q B) = T (tr q) + tr (step q a) := by
  rcases q with ⟨⟨u0, u1⟩, ⟨v0, v1⟩, ⟨w0, w1⟩, ⟨h0, h1⟩⟩
  have h2 : (2 : Bit) = 0 := by decide +kernel
  refine Prod.ext ?_ ?_ <;> simp only [tr, step, T, Z, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]
  · linear_combination (u1 + v0 + w0 - h0 - h1) * h2
  · linear_combination (-u0 - u1 + v1 + w1 + h0) * h2

private lemma tr_step_Ba (q : Four Bit) : tr (step (step q B) a) = tr q := by
  rcases q with ⟨⟨u0, u1⟩, ⟨v0, v1⟩, ⟨w0, w1⟩, ⟨h0, h1⟩⟩
  have h2 : (2 : Bit) = 0 := by decide +kernel
  refine Prod.ext ?_ ?_ <;> simp only [tr, step, T, Z, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]
  · linear_combination (-2 * u0 - u1 - v0 + v1 - 2 * h0 - h1) * h2
  · linear_combination (u0 - u1 - v0 - 2 * v1 + h0 - h1) * h2

private lemma expected_step_fwd (j : Q) :
    expected j + T (expected (j * degree false)) =
      expected (j * degree false * degree false) := by
  revert j; decide +kernel

private lemma expected_step_bwd (j : Q) :
    T (expected j) + expected (j * degree false) =
      expected (j * (degree false)⁻¹) ∧
    expected j = expected (j * (degree false)⁻¹ * degree false) := by
  revert j; decide +kernel

theorem next (q : Four Bit) (j : Q) (c : L) (h : fits q j) :
    fits (step q c) (j * letter degree c) := by
  obtain ⟨h0, h1⟩ := h
  cases c
  · refine ⟨h1, ?_⟩
    rw [tr_step_aa, h0, h1]
    exact expected_step_fwd j
  · refine ⟨(tr_step_b q).trans h1, ?_⟩
    rw [tr_step_ba, h0, h1]
    exact expected_step_fwd j
  · refine ⟨?_, ?_⟩
    · rw [tr_step_A, h0, h1]
      exact (expected_step_bwd j).1
    · rw [tr_step_Aa, h0]
      exact (expected_step_bwd j).2
  · refine ⟨?_, ?_⟩
    · rw [tr_step_B, h0, h1]
      exact (expected_step_bwd j).1
    · rw [tr_step_Ba, h0]
      exact (expected_step_bwd j).2

theorem word_bit (w : Word) : fits (bits (coeff w)) (ev degree w) := by
  induction w using List.reverseRecOn with
  | nil => decide +kernel
  | append_singleton w c ih =>
    rw [ev_cat,show ev degree [c] = letter degree c by simp [ev]]
    rw [show coeff (w++[c]) = step (coeff w) c by simp [coeff],step_bit]
    exact next _ _ _ ih

theorem even_trace (w : Word) (h : val r s w ∈ K) :
    ∃ u v : ℤ, tr (coeff w) = (2*u,2*v) := by
  have e : ev degree w = 1 := (project w).symm.trans h
  have hm := word_bit w
  rw [e] at hm
  have ht : bit (tr (coeff w)) = (0,0) := (tr_bit _).trans hm.1
  have first := congrArg Prod.fst ht
  have second := congrArg Prod.snd ht
  change ((tr (coeff w)).1 : Bit) = 0 at first
  change ((tr (coeff w)).2 : Bit) = 0 at second
  obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp first
  obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp second
  exact ⟨u,v,Prod.ext (by simpa using hu) (by simpa using hv)⟩
end Five
