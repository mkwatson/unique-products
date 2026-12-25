module

public import Mathlib.Algebra.Group.UniqueProds.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section
/- A certificate uses two comparisons per pair of columns, independently of
   the central thickness. All indices are untrusted hints. -/
namespace Nil
open Finset
abbrev Plane := ℤ × ℤ
def det (x y : Plane) := x.1 * y.2 - x.2 * y.1
def rot (m r : ℤ) (p : Plane) : Plane :=
  if r % m = 0 then p
  else if m = 2 then (-p.1, -p.2)
  else if r % m = 1 then (-p.2, p.1 - p.2) else (p.2 - p.1, -p.1)

structure Chart (m d : ℤ) (G : Type*) [Mul G] where
  f : Plane → ℤ → G
  inj : ∀ {x h y k}, f x h = f y k → x = y ∧ h = k
  law : ∀ x r i y h, f x (r + m * i) * f y h =
    f (x + rot m r y) (r + h + m * (i + d * det x (rot m r y)))

abbrev Lin := ℤ × ℤ
def val (a : Lin) (n : ℕ) := a.1 + (n : ℤ) * a.2
def le (a b : Lin) : Bool := decide (a.1 ≤ b.1 ∧ a.2 ≤ b.2)
theorem le_ok {a b : Lin} (e : le a b) (n : ℕ) : val a n ≤ val b n := by
  have q := of_decide_eq_true e
  exact add_le_add q.1 (mul_le_mul_of_nonneg_left q.2 (Int.natCast_nonneg n))

structure Col where
  x : Plane
  r : ℤ
  lo : Lin
  hi : Lin
abbrev Point := Plane × ℤ
def shift (m : ℤ) (a : Col) (b : Point) : Lin :=
  let t := det a.x (rot m a.r b.1)
  ((a.r + b.2) / m + 2 * t, t)
def pos (m : ℤ) (a : Col) (b : Point) : Point :=
  (a.x + rot m a.r b.1, (a.r + b.2) % m)
def lower (m : ℤ) (a : Col) (b : Point) := a.lo + shift m a b
def upper (m : ℤ) (a : Col) (b : Point) := a.hi + shift m a b

variable {m : ℤ} {n : ℕ} {G : Type*} [Mul G] (C : Chart m (2 + (n : ℤ)) G)
def band (a : Col) : Finset ℤ := Icc (val a.lo n) (val a.hi n)
def left (a : Col) (i : ℤ) := C.f a.x (a.r + m * i)
def right (b : Point) := C.f b.1 b.2

theorem product (a : Col) (b : Point) (i : ℤ) :
    left C a i * right C b =
    C.f (pos m a b).1 ((pos m a b).2 + m * (i + val (shift m a b) n)) := by
  rw [left, right, C.law]
  apply congrArg (C.f _)
  dsimp only [pos, shift, val]
  rw [Int.emod_def]
  ring

def better (m : ℤ) (up : Bool) (a : Col) (b : Point) (c : Col) (e : Point) : Bool :=
  decide (b ≠ e) && decide (pos m a b = pos m c e) &&
  (if up then le (0, 0) (upper m a b) && le (lower m c e) (0, 0) &&
                le (upper m a b) (upper m c e)
   else le (lower m a b) (0, 0) && le (0, 0) (upper m c e) &&
                le (lower m c e) (lower m a b))

theorem val_add (a b : Lin) : val (a + b) n = val a n + val b n := by
  simp only [val, Prod.fst_add, Prod.snd_add]; ring

theorem move {a c : Col} {b e : Point} {i : ℤ} (hi : i ∈ band (n := n) a)
    {up : Bool} (side : if up then 0 ≤ i + val (shift m a b) n else i + val (shift m a b) n ≤ 0)
    (good : better m up a b c e) :
    ∃ j ∈ band (n := n) c, left C c j * right C e = left C a i * right C b ∧
      right C e ≠ right C b := by
  simp only [better, Bool.and_eq_true, decide_eq_true_eq] at good
  obtain ⟨⟨ne, same⟩, cmp⟩ := good
  refine ⟨i + val (shift m a b) n - val (shift m c e) n, ?_, ?_, ?_⟩
  · simp only [band, mem_Icc] at hi ⊢
    cases up <;> simp only [Bool.false_eq_true, ite_false, ite_true, Bool.and_eq_true] at side cmp
    all_goals
      obtain ⟨⟨_, p⟩, q⟩ := cmp
      have u := le_ok p n
      have v := le_ok q n
      simp only [upper, lower, val_add, show val (0, 0) n = 0 by simp [val]] at u v
      omega
  · rw [product, product, sub_add_cancel, same]
  · intro eq
    exact ne (Prod.ext (C.inj eq.symm).1 (C.inj eq.symm).2)

def paired {α β : Type} (p : α → β → Bool) : List α → List β → Bool
  | [], _ => true
  | _::_, [] => false
  | a::l, b::k => p a b && paired p l k

theorem paired_ok {α β : Type} {p : α → β → Bool} {l : List α} {k : List β}
    (h : paired p l k) {a : α} (ha : a ∈ l) : ∃ b, p a b = true := by
  induction l generalizing k with
  | nil => simp at ha
  | cons x xs ih =>
    cases k with
    | nil => simp [paired] at h
    | cons y ys =>
      simp only [paired, Bool.and_eq_true] at h
      rcases List.mem_cons.mp ha with rfl|hh
      · exact ⟨y, h.1⟩
      · exact ih h.2 hh

abbrev Hint := ℕ × ℕ
abbrev Hints := List (List (Hint × Hint))
def check (m : ℤ) (A : List Col) (B : List Point) (tips : Hints) :=
  paired (fun a l => paired (fun b (t : Hint × Hint) =>
    better m false a b (A.getD t.1.1 a) (B.getD t.1.2 b) &&
    better m true a b (A.getD t.2.1 a) (B.getD t.2.2 b)) B l) A tips

theorem back {α : Type} {x : α} {l : List α} (hx : x ∈ l) (i : ℕ) : l.getD i x ∈ l := by
  simp only [List.getD_eq_getElem?_getD]
  cases e : l[i]? with
  | none => exact hx
  | some v => exact List.mem_of_getElem? e

theorem collision {A : List Col} {B : List Point} {tips : Hints} (ok : check m A B tips)
    {a : Col} (ha : a ∈ A) {b : Point} (hb : b ∈ B) {i : ℤ} (hi : i ∈ band (n := n) a) :
    ∃ c ∈ A, ∃ e ∈ B, ∃ j ∈ band (n := n) c,
       left C c j * right C e = left C a i * right C b ∧ right C e ≠ right C b := by
  obtain ⟨l, h⟩ := paired_ok ok ha
  obtain ⟨t, r⟩ := paired_ok h hb
  obtain ⟨u, v⟩ := Bool.and_eq_true _ _ |>.mp r
  rcases le_total (i + val (shift m a b) n) 0 with h0|h0
  · exact ⟨_, back ha t.1.1, _, back hb t.1.2, move C hi (up := false) h0 u⟩
  · exact ⟨_, back ha t.2.1, _, back hb t.2.2, move C hi (up := true) h0 v⟩

include C in
theorem failure (A : List Col) (B : List Point) (tips : Hints) (ok : check m A B tips)
    (a : Col) (ha : a ∈ A) (h : le a.lo a.hi) (b : Point) (hb : b ∈ B) : ¬UniqueProds G := by
  classical
  let X := A.toFinset.biUnion (fun x => (band (n := n) x).image (left C x))
  let Y := B.toFinset.image (right C)
  have xm (u) (hu : u ∈ A) (k) (hk : k ∈ band (n := n) u) : left C u k ∈ X :=
    mem_biUnion.mpr ⟨u, List.mem_toFinset.mpr hu, mem_image_of_mem _ hk⟩
  have ym (v) (hv : v ∈ B) : right C v ∈ Y :=
    mem_image_of_mem _ (List.mem_toFinset.mpr hv)
  intro bad
  obtain ⟨x, hx, y, hy, un⟩ := bad.uniqueMul_of_nonempty
    (show X.Nonempty from ⟨_, xm a ha _ (mem_Icc.mpr ⟨le_rfl, le_ok h n⟩)⟩)
    (show Y.Nonempty from ⟨_, ym b hb⟩)
  obtain ⟨u, hu, huI⟩ := mem_biUnion.mp hx
  obtain ⟨i, hi, rfl⟩ := mem_image.mp huI
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
  obtain ⟨c, hc, e, he, j, hj, eq, ne⟩ := collision C ok (List.mem_toFinset.mp hu)
    (List.mem_toFinset.mp hv) hi
  exact ne (un (xm c hc j hj) (ym e he) eq).2
end Nil
