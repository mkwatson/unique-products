module
public import Order.Hyperbolic3.M036.Order
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Data.Fintype.Basic

/-! Parametric version of the census relator checker. Relators and
permutation tables are data. Only the kernel checks their equations. -/
@[expose] public section
namespace Proof
open Extreme
inductive L where
  | a | b | A | B
  deriving DecidableEq, Repr, Inhabited

open L
abbrev Word := List L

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
    · simp [push,h,ev]

lemma ev_red (w : Word) : ev f (red w) = ev f w := by
  induction w with
  | nil => rfl
  | cons l w ih => rw [red, ev_push, ih, ev]

lemma ev_map {H : Type} [Group H] (φ : G →* H) (w : Word) :
    φ (ev f w) = ev (φ ∘ f) w := by
  induction w with
  | nil => exact map_one φ
  | cons l w ih => cases l <;> simp [ev,letter,ih]
end


variable (r s : Word)
def rels : Set (FreeGroup Bool) := {ev FreeGroup.of r, ev FreeGroup.of s}
abbrev W := PresentedGroup (rels r s)
def gen : Bool → (W r s) := PresentedGroup.of
def val : Word → (W r s) := ev (gen r s)

lemma val_as_mk (w : Word) : (val r s) w = PresentedGroup.mk (rels r s) (ev FreeGroup.of w) :=
  (ev_map _ (PresentedGroup.mk (rels r s)) w).symm

theorem rel₁ : (val r s) r = 1 := by
  rw [val_as_mk]
  exact PresentedGroup.one_of_mem (by simp [rels])

theorem rel₂ : (val r s) s = 1 := by
  rw [val_as_mk]
  exact PresentedGroup.one_of_mem (by simp [rels])

def base (k : ℕ) : Word := if k < 128 then r else s
def oriented (k : ℕ) : Word := if k / 64 % 2 = 0 then (base r s) k else back ((base r s) k)
def ringWord (k : ℕ) : Word := ((oriented r s) k).drop (k%64) ++ ((oriented r s) k).take (k%64)

lemma null_ring (k : ℕ) : ev (gen r s) ((ringWord r s) k) = 1 := by
  have h : ev (gen r s) ((base r s) k) = 1 := by unfold base; split <;> [exact rel₁ r s; exact rel₂ r s]
  have t : ev (gen r s) ((oriented r s) k) = 1 := by unfold oriented; split <;> simp [ev_back,h]
  have e := congrArg (ev (gen r s)) (List.take_append_drop (k%64) ((oriented r s) k))
  rw [ev_cat,t] at e
  rw [ringWord, ev_cat, eq_inv_of_mul_eq_one_left e, mul_inv_cancel]

abbrev Script := List (ℕ × ℕ)

def run : Script → Word → Word
  | [], w => w
  | (i,k)::t, w => run t (red (w.take i ++ (ringWord r s) k ++ w.drop i))

lemma run_spec (p : Script) (w : Word) : ev (gen r s) ((run r s) p w) = ev (gen r s) w := by
  induction p generalizing w with
  | nil => rfl
  | cons ik p ih =>
    obtain ⟨i,k⟩ := ik
    rw [run, ih, ev_red, ev_cat, ev_cat, null_ring, mul_one, ← ev_cat, List.take_append_drop]

def cert (x y z : Word) (p : Script) : Bool :=
  ((run r s) p (red (x ++ y ++ back z))).isEmpty

theorem cert_spec {x y z : Word} {p : Script} (h : (cert r s) x y z p = true) :
    (val r s) x * (val r s) y = (val r s) z := by
  have h0 : (run r s) p (red (x ++ y ++ back z)) = [] := List.isEmpty_iff.mp h
  have eq := congrArg (ev (gen r s)) h0
  rw [run_spec, ev_red, ev_cat, ev_cat, ev_back, ev] at eq
  exact eq_of_mul_inv_eq_one eq

variable {n : ℕ}

def atPoint [NeZero n] (a : List (Fin n)) (i : Fin n) := a[i.val]?.getD 0

def perm [NeZero n] (p q : List (Fin n))
    (hp : ∀ i, atPoint q (atPoint p i) = i)
    (hq : ∀ i, atPoint p (atPoint q i) = i) : Equiv.Perm (Fin n) where
  toFun := atPoint p
  invFun := atPoint q
  left_inv := hp
  right_inv := hq

variable (f : Bool → Equiv.Perm (Fin n))

theorem action (hr : ∀ i, ev f r i = i) (hs : ∀ i, ev f s i = i) :
    ∃ ρ : W r s →* Equiv.Perm (Fin n), ∀ w, ρ (val r s w) = ev f w := by
  have sound (w : FreeGroup Bool) (hw : w ∈ rels r s) : FreeGroup.lift f w = 1 := by
    have he : FreeGroup.lift f ∘ FreeGroup.of = f := by
      funext i
      exact FreeGroup.lift_apply_of
    rcases (show w = ev FreeGroup.of r ∨ w = ev FreeGroup.of s by simpa [rels] using hw) with h|h
    · rw [h, ev_map, he]; exact Equiv.ext hr
    · rw [h, ev_map, he]; exact Equiv.ext hs
  refine ⟨PresentedGroup.toGroup sound, ?_⟩
  have eq : PresentedGroup.toGroup sound ∘ gen r s = f := by
    funext i
    exact PresentedGroup.toGroup.of sound
  intro w
  rw [val, ev_map, eq]

structure Item where
  x : Word
  y : Word
  z : Word
  proof : Script

def words (L : List Item) := L.map Item.x
def key {k : ℕ} (f : Bool → Equiv.Perm (Fin (k+3))) (w : Word) :=
  (ev f w 0, ev f w 1, ev f w 2)

open Classical in
noncomputable def support (L : List Item) : Finset (W r s) :=
  ((words L).map (val r s)).toFinset

variable {k : ℕ} (u : Bool → Equiv.Perm (Fin (k+3))) (D : List Item)
def ok (t : Item) : Bool :=
  (words D).contains t.y && (words D).contains t.z && decide (t.x ≠ t.y) &&
    cert r s (back t.x) t.y (back t.z ++ t.x) t.proof

theorem verified (hr : ∀ i, ev u r i = i) (hs : ∀ i, ev u s i = i)
    (hn : ((words D).map (key u)).Nodup) (ne : D ≠ [])
    (hc : D.all (ok r s D) = true) :
    Ravel (support r s D) ∧ (support r s D).card = D.length := by
  classical
  obtain ⟨ρ, eq⟩ := action r s u hr hs
  have nd : ((words D).map (val r s)).Nodup := by
    apply List.Nodup.of_map (fun x => (ρ x 0, ρ x 1, ρ x 2))
    rw [List.map_map]
    simp only [Function.comp_def, eq]
    exact hn
  have size : (support r s D).card = D.length := by
    rw [support, List.toFinset_card_of_nodup nd, List.length_map, words, List.length_map]
  refine ⟨⟨Finset.card_pos.mp (by rw [size]; exact List.length_pos_iff.mpr ne), ?_⟩, size⟩
  intro x hx
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hw
  have h := List.all_eq_true.mp hc t ht
  simp only [ok, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hy,hz⟩,hxy⟩,hc'⟩ := h
  have hne : val r s t.y ≠ val r s t.x := fun e =>
    hxy (List.inj_on_of_nodup_map nd (List.mem_map_of_mem ht) hy e.symm)
  have h' := cert_spec r s hc'
  simp only [val, ev_back, ev_cat] at h'
  have mem (l : Word) (hl : l ∈ words D) : val r s l ∈ support r s D :=
    List.mem_toFinset.mpr (List.mem_map_of_mem hl)
  change (val r s t.x)⁻¹ * val r s t.y = (val r s t.z)⁻¹ * val r s t.x at h'
  refine ⟨val r s t.y * (val r s t.x)⁻¹, fun e => hne (mul_inv_eq_one.mp e), ?_, ?_⟩
  · rw [inv_mul_cancel_right]; exact mem _ hy
  · have inv := congrArg Inv.inv h'
    rw [mul_inv_rev,inv_inv,mul_inv_rev,inv_inv] at inv
    rw [mul_inv_rev, inv_inv, mul_assoc, inv, mul_inv_cancel_left]
    exact mem _ hz

theorem conclusions (hr : ∀ i, ev u r i = i) (hs : ∀ i, ev u s i = i)
    (hn : ((words D).map (key u)).Nodup) (ne : D ≠ [])
    (hc : D.all (ok r s D) = true) :
    ¬ Diffuse (W r s) ∧ ¬ LO (W r s) := by
  have e : ¬ Diffuse (W r s) := fun h => h _ (verified r s u D hr hs hn ne hc).1
  exact ⟨e,noOrder e⟩
end Proof
