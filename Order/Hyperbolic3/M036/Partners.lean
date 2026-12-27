module
public import Order.Hyperbolic3.M036.Boundary

/-! The partner part of the axis reduction. Coverage of the short list
comes from the Dirichlet computation in moves.py and coverage.py. -/
@[expose] public section
namespace Partners
open Proof Proof.L
def pairs : List (Word × Word) := [
  ([a],[b]),
  ([A],[B]),
  ([b],[a]),
  ([B],[A]),
  ([a,b],[A,B,A]),
  ([b,a],[A,B,A]),
  ([A,B],[a,b,a]),
  ([B,A],[a,b,a]),
  ([a,b,a],[A,B]),
  ([b,a,b],[A,B]),
  ([A,B,A],[a,b]),
  ([B,A,B],[a,b]),
  ([a,a,b,a],[A]),
  ([a,b,a,a],[A]),
  ([A,A,B,A],[a]),
  ([A,B,A,A],[a]),
  ([b,a,b,b],[B]),
  ([b,b,a,b],[B]),
  ([B,A,B,B],[b]),
  ([B,B,A,B],[b]),
  ([a,a,b],[B,A]),
  ([a,B,A],[A]),
  ([a,A,B,A,A],[a,b]),
  ([A,b,a],[a]),
  ([A,A,B],[b,a]),
  ([A,a,b,a,a],[A,B]),
  ([b,b,a],[A,B]),
  ([b,A,B],[B]),
  ([b,B,A,B,B],[b,a]),
  ([B,a,b],[b]),
  ([B,B,A],[a,b]),
  ([B,b,a,b,b],[B,A]),
  ([a,b,A],[a]),
  ([a,b,a,a,b,a,a],[A,B,A]),
  ([b,a,B],[b]),
  ([b,a,a,a,b,a,a],[B,A,B]),
  ([A,B,a],[A]),
  ([A,B,A,A,B,A,A],[a,b,a]),
  ([B,A,b],[B]),
  ([B,A,A,A,B,A,A],[b,a,b]),
  ([a,b,a,a,a,b,a],[A,B,A]),
  ([b,a,b,b,b,a,b],[B,A,B]),
  ([A,B,A,A,A,B,A],[a,b,a]),
  ([B,A,B,B,B,A,B],[b,a,b]),
  ([a,a,b,a,a,b,a],[A,B,A]),
  ([a,b,a,a,b,a,b,b],[a,b,a]),
  ([b,a,b,b,a,b,a,a],[b,a,b]),
  ([b,b,a,b,b,a,b],[B,A,B])]

def τ (w : Word) := Five.tr (Five.coeff w)
def check (p : Word × Word) : Bool :=
  let t := τ p.1
  let z := τ (p.1 ++ p.2)
  decide (τ p.2 = t ∧ ((t = (0,1) ∧ z = (1,-1)) ∨ (t = (1,-1) ∧ z = (0,1))))

private lemma all_split {α : Type*} (p : α → Bool) (l : List α) (n : Nat)
    (h1 : (l.take n).all p = true) (h2 : (l.drop n).all p = true) :
    l.all p = true := by
  rw [← List.take_append_drop n l, List.all_append, h1, h2]
  rfl

private lemma checked_0 : (pairs.take 6).all check = true := by decide +kernel
private lemma checked_1 : ((pairs.drop 6).take 6).all check = true := by decide +kernel
private lemma checked_2 : ((pairs.drop 12).take 6).all check = true := by decide +kernel
private lemma checked_3 : ((pairs.drop 18).take 6).all check = true := by decide +kernel
private lemma checked_4 : ((pairs.drop 24).take 6).all check = true := by decide +kernel
private lemma checked_5 : ((pairs.drop 30).take 6).all check = true := by decide +kernel
private lemma checked_6 : ((pairs.drop 36).take 6).all check = true := by decide +kernel
private lemma checked_7 : (pairs.drop 42).all check = true := by decide +kernel

theorem checked : pairs.length = 48 ∧ pairs.all check = true := by
  refine ⟨by decide +kernel, ?_⟩
  refine all_split check pairs 6 checked_0 ?_
  refine all_split check (pairs.drop 6) 6 checked_1 ?_
  refine all_split check (pairs.drop 12) 6 checked_2 ?_
  refine all_split check (pairs.drop 18) 6 checked_3 ?_
  refine all_split check (pairs.drop 24) 6 checked_4 ?_
  refine all_split check (pairs.drop 30) 6 checked_5 ?_
  exact all_split check (pairs.drop 36) 6 checked_6 checked_7

theorem partner {w : Word} (hw : w ∈ pairs.map Prod.fst) :
    ∃ u, τ u = τ w ∧ ((τ w = (0,1) ∧ τ (w++u) = (1,-1)) ∨
       (τ w = (1,-1) ∧ τ (w++u) = (0,1))) := by
  obtain ⟨⟨a,b⟩,h,rfl⟩ := List.mem_map.mp hw
  exact ⟨b,of_decide_eq_true (List.all_eq_true.mp checked.2 (a,b) h)⟩

open Boundary
theorem character (M : Model) {w : Word} (hw : w ∈ pairs.map Prod.fst) :
    ∃ h : Γ, tr (M.ρ h) = tr (M.ρ (val Witness.M44.r Witness.M44.s w)) ∧
      tr (M.ρ (val Witness.M44.r Witness.M44.s w*h)) =
      1-tr (M.ρ (val Witness.M44.r Witness.M44.s w)) := by
  obtain ⟨u,h,k⟩ := partner hw
  refine ⟨val Witness.M44.r Witness.M44.s u,?_⟩
  rw [←show val Witness.M44.r Witness.M44.s (w++u) =
    val Witness.M44.r Witness.M44.s w * val Witness.M44.r Witness.M44.s u from ev_cat _ _ _,
    M.trace,M.trace,M.trace]
  unfold τ at h k
  rw [h]
  rcases k with ⟨i,j⟩|⟨i,j⟩ <;> rw [i,j] <;> simp [Five.eval]
  ring

end Partners
