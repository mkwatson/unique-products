module

public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Algebra.Group.UniqueProds.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Relators from SnapPy. The permutation action separates the two inputs.
The certificate inserts cyclic permutations of relators and their inverses. -/

@[expose] public section

namespace Weeks
inductive L where
  | a | b | A | B
  deriving DecidableEq, Repr, Inhabited

open L
abbrev Word := List L

def r : Word := [a, a, b, b, a, a, B, a, B]
def s : Word := [a, a, b, b, A, b, A, b, b]

def bar : L → L
  | a => A
  | A => a
  | b => B
  | B => b

section
variable {G : Type} [Group G] (f : Bool → G)

def letter : L → G
  | a => f false
  | b => f true
  | A => (f false)⁻¹
  | B => (f true)⁻¹

def ev : Word → G
  | [] => 1
  | l :: w => letter f l * ev w

lemma ev_cat (x y : Word) : ev f (x ++ y) = ev f x * ev f y := by
  induction x with
  | nil => simp [ev]
  | cons l x ih => simp [ev, ih, mul_assoc]

def back : Word → Word
  | [] => []
  | l :: w => back w ++ [bar l]

lemma ev_bar (l : L) : letter f (bar l) = (letter f l)⁻¹ := by
  cases l <;> simp [letter, bar]

lemma ev_back (w : Word) : ev f (back w) = (ev f w)⁻¹ := by
  induction w with
  | nil => simp [ev, back]
  | cons l w ih => rw [back, ev_cat, ih, ev, ev, ev, ev_bar, mul_one, mul_inv_rev]

def push (l : L) : Word → Word
  | [] => [l]
  | k :: w => if k = bar l then w else l :: k :: w

def red : Word → Word
  | [] => []
  | l :: w => push l (red w)

lemma ev_push (l : L) (w : Word) : ev f (push l w) = letter f l * ev f w := by
  cases w with
  | nil => rfl
  | cons k w =>
    by_cases h : k = bar l
    · subst k
      simp [push, ev, ev_bar]
    · simp [push, h, ev]

lemma ev_red (w : Word) : ev f (red w) = ev f w := by
  induction w with
  | nil => rfl
  | cons l w ih => rw [red, ev_push, ih, ev]

lemma ev_map {H : Type} [Group H] (φ : G →* H) (w : Word) :
    φ (ev f w) = ev (φ ∘ f) w := by
  induction w with
  | nil => exact map_one φ
  | cons l w ih => cases l <;> simp [ev, letter, ih]
end

def rels : Set (FreeGroup Bool) := {ev FreeGroup.of r, ev FreeGroup.of s}
abbrev W := PresentedGroup rels
def gen : Bool → W := PresentedGroup.of
def val : Word → W := ev gen

lemma val_as_mk (w : Word) : val w = PresentedGroup.mk rels (ev FreeGroup.of w) :=
  (ev_map _ (PresentedGroup.mk rels) w).symm

theorem rel₁ : val r = 1 := by
  rw [val_as_mk]
  exact PresentedGroup.one_of_mem (by simp [rels])

theorem rel₂ : val s = 1 := by
  rw [val_as_mk]
  exact PresentedGroup.one_of_mem (by simp [rels])

def base (k : ℕ) : Word := if k < 64 then r else s
def oriented (k : ℕ) : Word := if k / 32 % 2 = 0 then base k else back (base k)
def ringWord (k : ℕ) : Word := (oriented k).drop (k % 32) ++ (oriented k).take (k % 32)

lemma null_ring (k : ℕ) : ev gen (ringWord k) = 1 := by
  have h : ev gen (base k) = 1 := by unfold base; split <;> [exact rel₁; exact rel₂]
  have t : ev gen (oriented k) = 1 := by unfold oriented; split <;> simp [ev_back, h]
  have e := congrArg (ev gen) (List.take_append_drop (k % 32) (oriented k))
  rw [ev_cat, t] at e
  rw [ringWord, ev_cat, eq_inv_of_mul_eq_one_left e, mul_inv_cancel]

abbrev Script := List (ℕ × ℕ)

def run : Script → Word → Word
  | [], w => w
  | (i, k) :: t, w => run t (red (w.take i ++ ringWord k ++ w.drop i))

lemma run_spec (p : Script) (w : Word) : ev gen (run p w) = ev gen w := by
  induction p generalizing w with
  | nil => rfl
  | cons ik p ih =>
    obtain ⟨i, k⟩ := ik
    rw [run, ih, ev_red, ev_cat, ev_cat, null_ring, mul_one, ← ev_cat, List.take_append_drop]

def cert (x y z : Word) (p : Script) : Bool :=
  (run p (red (x ++ y ++ back z))).isEmpty

theorem cert_spec {x y z : Word} {p : Script} (h : cert x y z p = true) :
    val x * val y = val z := by
  have h0 : run p (red (x ++ y ++ back z)) = [] := List.isEmpty_iff.mp h
  have eq := congrArg (ev gen) h0
  rw [run_spec, ev_red, ev_cat, ev_cat, ev_back, ev] at eq
  exact eq_of_mul_inv_eq_one eq

/- The degree-20 action, with permutations composed as functions. -/
abbrev P := Fin 20
def fromList (l : List P) (i : P) : P := l[i.val]?.getD 0

def pa : Equiv.Perm P where
  toFun := fromList [19, 5, 15, 12, 1, 2, 9, 14, 13, 8, 4, 18, 17, 3, 10, 11, 0, 16, 7, 6]
  invFun := fromList [16, 4, 5, 13, 10, 1, 19, 18, 9, 6, 14, 15, 3, 8, 7, 2, 17, 12, 11, 0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def pb : Equiv.Perm P where
  toFun := fromList [13, 9, 19, 6, 2, 7, 0, 11, 12, 10, 18, 1, 14, 16, 5, 3, 4, 15, 8, 17]
  invFun := fromList [6, 11, 4, 15, 16, 14, 3, 5, 18, 1, 9, 7, 8, 0, 12, 17, 13, 19, 10, 2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def rep (x : Bool) : Equiv.Perm P := if x then pb else pa

theorem rep_rel (w : FreeGroup Bool) (h : w ∈ rels) : FreeGroup.lift rep w = 1 := by
  have he : FreeGroup.lift rep ∘ FreeGroup.of = rep := by
    funext x
    exact FreeGroup.lift_apply_of
  rcases (show w = ev FreeGroup.of r ∨ w = ev FreeGroup.of s by simpa [rels] using h) with h | h
  all_goals
    rw [h, ev_map, he]
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def ρ : W →* Equiv.Perm P := PresentedGroup.toGroup rep_rel

def triple (g : Equiv.Perm P) := (g 0, g 1, g 2)
def key (w : Word) := triple (ev rep w)

theorem key_spec (w : Word) : triple (ρ (val w)) = key w := by
  have eq : ρ ∘ gen = rep := by
    funext i
    exact PresentedGroup.toGroup.of rep_rel
  rw [val, ev_map, eq]
  rfl

end Weeks
