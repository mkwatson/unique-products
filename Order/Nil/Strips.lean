module

public import Order.Nil.Columns

@[expose] public section

namespace Nil.Engel
open Finset

abbrev Line := Lin × ℤ
def bound (p : Line) (n : ℕ) (i : ℤ) := val p.1 n + p.2 * i
def atEnd (p : Line) (l : Lin) : Lin :=
  (p.1.1 + p.2 * l.1, p.1.2 + p.2 * l.2)
def below (l h : Lin) (p q : Line) : Bool :=
  le (atEnd p l) (atEnd q l) && le (atEnd p h) (atEnd q h)

variable {n : ℕ} {i j : ℤ} {l h : Lin} {p q : Line}
theorem at_ok (q : Line) (l : Lin) : val (atEnd q l) n = bound q n (val l n) := by
  unfold atEnd bound val; dsimp; ring

theorem below_ok (e : below l h p q) (left : val l n ≤ i) (right : i ≤ val h n) :
    bound p n i ≤ bound q n i := by
  obtain ⟨u, v⟩ := Bool.and_eq_true _ _ |>.mp e
  have a := le_ok u n
  have b := le_ok v n
  rw [at_ok, at_ok] at a b
  unfold bound at *
  rcases le_total p.2 q.2 with w|w
  · linarith only [a, mul_nonneg (sub_nonneg.mpr w) (sub_nonneg.mpr left)]
  · linarith only [b, mul_nonneg (sub_nonneg.mpr w) (sub_nonneg.mpr right)]

structure Strip where
  a : Col
  lo : Line
  hi : Line

def inside (n : ℕ) (a : Strip) (i w : ℤ) :=
  i ∈ band (n := n) a.a ∧ bound a.lo n i ≤ w ∧ w ≤ bound a.hi n i

def dz (a : Col) (b : Point) : Lin :=
  let t := det a.x (rot 2 a.r b.1)
  ((a.r + b.2) / 2 + 4 * t, t)
def dw (a : Col) (b : Point) : Lin :=
  let x := a.x.1
  let t := x * b.1.1 * b.1.2 + x * x * (rot 2 a.r b.1).2
  (x * b.2 + 8 * t, 2 * t)

def adjust (f : Line) (d w : Lin) : Line := (atEnd f d + w, f.2)
theorem adjust_eq (f : Line) (d w : Lin) :
    bound (adjust f d w) n i = bound f n (i + val d n) + val w n := by
  simp only [adjust, bound, val_add, at_ok]; ring

def good (up : Bool) (a : Strip) (b : Point) (c : Strip) (e : Point) (l h : Lin) :=
  let d := dz a.a b - dz c.a e
  let w := dw a.a b - dw c.a e
  let targetL := adjust c.lo d (0, 0)
  let targetH := adjust c.hi d (0, 0)
  decide (b ≠ e) && decide (pos 2 a.a b = pos 2 c.a e) &&
  le c.a.lo (l + d) && le (h + d) c.a.hi &&
  (if up then below l h (adjust a.hi (0, 0) w) targetH &&
              below l h targetL (adjust ((0, 0), 0) d (-(dw c.a e)))
   else below l h targetL (adjust a.lo (0, 0) w) &&
              below l h (adjust ((0, 0), 0) d (-(dw c.a e))) targetH)

theorem val_sub (a b : Lin) : val (a - b) n = val a n - val b n := by
  simp only [val, Prod.fst_sub, Prod.snd_sub]; ring
theorem val_neg (a : Lin) : val (-a) n = -val a n := by
  simp only [val, Prod.fst_neg, Prod.snd_neg]; ring

variable {G : Type*} [Mul G]
/-- Only multiplication by a right letter is needed. The third coordinate
    on the left is in symmetric coordinates. The last is a normal coordinate. -/
structure Model (n : ℕ) (G : Type*) [Mul G] where
  f : Plane → ℤ → ℤ → G
  distinct : ∀ {x h y k}, f x h 0 = f y k 0 → x = y ∧ h = k
  law : ∀ (a : Col) (b : Point) (i w : ℤ),
    f a.x (a.r + 2 * i) w * f b.1 b.2 0 =
      f (pos 2 a b).1 ((pos 2 a b).2 + 2 * (i + val (dz a b) n)) (w + val (dw a b) n)

variable (M : Model n G)
def alpha (a : Strip) (i w : ℤ) := M.f a.a.x (a.a.r + 2 * i) w
def beta (b : Point) := M.f b.1 b.2 0

theorem move {a c : Strip} {b e : Point} {up : Bool}
    (check : good up a b c e l h)
    (lo : val l n ≤ i) (hi : i ≤ val h n) (here : inside n a i j)
    (sign : if up then 0 ≤ j + val (dw a.a b) n else j + val (dw a.a b) n ≤ 0) :
    ∃ i' w', inside n c i' w' ∧
      alpha M c i' w' * beta M e = alpha M a i j * beta M b ∧ beta M e ≠ beta M b := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at check
  obtain ⟨⟨⟨⟨ne, eq⟩, p⟩, q⟩, r⟩ := check
  refine ⟨i + val (dz a.a b - dz c.a e) n, j + val (dw a.a b - dw c.a e) n, ?_, ?_, ?_⟩
  · have P := le_ok p n
    have Q := le_ok q n
    rw [val_add] at P Q
    refine ⟨mem_Icc.mpr (by constructor <;> omega), ?_⟩
    obtain ⟨_, l0, h0⟩ := here
    cases up <;> simp only [Bool.false_eq_true, ite_false, ite_true, Bool.and_eq_true] at sign r
    all_goals
      have L := below_ok r.1 lo hi
      have H := below_ok r.2 lo hi
      simp only [adjust_eq, show val (0, 0) n = 0 by simp [val], add_zero, val_neg,
          show ∀ x, bound ((0, 0), 0) n x = 0 by simp [bound, val], zero_add] at L H
      rw [val_sub (dw a.a b) (dw c.a e)] at *
      omega
  · unfold alpha beta
    rw [M.law, M.law, eq, val_sub, val_sub]
    congr 1 <;> ring
  · intro H
    have e' := M.distinct H.symm
    exact ne (Prod.ext e'.1 e'.2)

abbrev Path := List (Lin × Hint)
def chain (A : List Strip) (B : List Point) (up : Bool) (a : Strip) (b : Point) :
    Lin → Path → Bool
  | l, [] => le (a.a.hi + (1, 0)) l
  | l, (h, k)::rest =>
    good up a b (A.getD k.1 a) (B.getD k.2 b) l h &&
    chain A B up a b (h + (1, 0)) rest

def checkAll (A : List Strip) (B : List Point) (tips : List (List (Path × Path))) :=
  paired (fun a row => paired (fun b (t : Path × Path) =>
    chain A B false a b a.a.lo t.1 && chain A B true a b a.a.lo t.2) B row) A tips

variable {A : List Strip} {B : List Point} {a : Strip} {b : Point} {up : Bool}
theorem walk (ha : a ∈ A) (hb : b ∈ B) (here : inside n a i j)
    (sign : if up then 0 ≤ j + val (dw a.a b) n else j + val (dw a.a b) n ≤ 0)
    {path : Path} (step : chain A B up a b l path) (start : val l n ≤ i) :
    ∃ c ∈ A, ∃ e ∈ B, ∃ i' w', inside n c i' w' ∧
      alpha M c i' w' * beta M e = alpha M a i j * beta M b ∧ beta M e ≠ beta M b := by
  have one : val (1, 0) n = 1 := by simp [val]
  induction path generalizing l with
  | nil =>
    have q := le_ok step n
    rw [val_add, one] at q
    have h := (mem_Icc.mp here.1).2
    omega
  | cons t rest ih =>
    rcases t with ⟨h, k⟩
    obtain ⟨yes, next⟩ := Bool.and_eq_true _ _ |>.mp step
    by_cases ok : i ≤ val h n
    · exact ⟨_, back ha k.1, _, back hb k.2, move M yes start ok here sign⟩
    · exact ih next (by rw [val_add, one]; omega)

def stripSet [DecidableEq G] (a : Strip) :=
  (band (n := n) a.a).biUnion fun i =>
    (Icc (bound a.lo n i) (bound a.hi n i)).image (alpha M a i)

theorem in_strip [DecidableEq G] {x : G} :
    x ∈ stripSet M a ↔ ∃ i w, inside n a i w ∧ alpha M a i w = x := by
  simp only [stripSet, mem_biUnion, mem_image, mem_Icc, inside]
  grind

include M in
theorem fail {tips : List (List (Path × Path))} (check : checkAll A B tips)
    (a : Strip) (ha : a ∈ A) (u v : ℤ) (inA : inside n a u v)
    (b : Point) (hb : b ∈ B) : ¬UniqueProds G := by
  classical
  let X := A.toFinset.biUnion (stripSet M)
  let Y := B.toFinset.image (beta M)
  have xm (s) (hs : s ∈ A) (i w) (h : inside n s i w) : alpha M s i w ∈ X :=
    mem_biUnion.mpr ⟨s, List.mem_toFinset.mpr hs, (in_strip M).mpr ⟨i, w, h, rfl⟩⟩
  have ym (t) (ht : t ∈ B) : beta M t ∈ Y :=
    mem_image_of_mem _ (List.mem_toFinset.mpr ht)
  intro bad
  obtain ⟨x, hx, y, hy, un⟩ := bad.uniqueMul_of_nonempty
    (show X.Nonempty from ⟨_, xm a ha u v inA⟩)
    (show Y.Nonempty from ⟨_, ym b hb⟩)
  obtain ⟨c, hc, hx'⟩ := mem_biUnion.mp hx
  obtain ⟨i, w, here, rfl⟩ := (in_strip M).mp hx'
  obtain ⟨e, he, rfl⟩ := mem_image.mp hy
  have mc := List.mem_toFinset.mp hc
  have me := List.mem_toFinset.mp he
  obtain ⟨row, q⟩ := paired_ok check mc
  obtain ⟨t, p⟩ := paired_ok q me
  have start := (mem_Icc.mp here.1).1
  have r := Bool.and_eq_true _ _ |>.mp p
  rcases le_total (w + val (dw c.a e) n) 0 with neg|pos
  · obtain ⟨s, hs, d, hd, k, z, ok, eq, ne⟩ := walk M mc me (up := false) here neg r.1 start
    exact ne (un (xm s hs k z ok) (ym d hd) eq).2
  · obtain ⟨s, hs, d, hd, k, z, ok, eq, ne⟩ := walk M mc me (up := true) here pos r.2 start
    exact ne (un (xm s hs k z ok) (ym d hd) eq).2
end Nil.Engel
