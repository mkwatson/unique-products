module

public import Order.Nil.Columns

@[expose] public section

/- A six-coordinate model for a lift of pgg with two independent central
   coordinates. Every word uses just b, c and their inverses. -/
namespace Nil.Extension
structure Code where
  x : ℤ
  y : ℤ
  h : ℤ
  t : ℤ
  i : ℤ
  j : ℤ
  deriving DecidableEq

def prod (a b : Code) : Code :=
  ⟨a.x + a.i * b.x, a.y + a.j * b.y, a.h + a.i * a.j * b.h + a.x * a.j * b.y - a.y * a.i * b.x,
   a.t + a.i * a.j * b.t, a.i * b.i, a.j * b.j⟩

inductive Letter where
  | b | c | B | C
open Letter

def letter : Letter → Code
  | b => ⟨0, 0, 0, 1, -1, -1⟩
  | B => ⟨0, 0, 0, -1, -1, -1⟩
  | c => ⟨1, 1, 0, 0, 1, -1⟩
  | C => ⟨-1, 1, 0, 0, 1, -1⟩
abbrev Word := List Letter
def code : Word → Code
  | [] => ⟨0, 0, 0, 0, 1, 1⟩
  | s::w => prod (letter s) (code w)

structure Model (G : Type*) [Mul G] where
  f : Word → G
  distinguish : ∀ {a b}, f a = f b → code a = code b
  coincide : ∀ {a b c d}, prod (code a) (code b) = prod (code c) (code d) →
    f a * f b = f c * f d

def test (A B : List Code) (h : List (List Hint)) :=
  paired (fun a l => paired (fun b (k : Hint) =>
    decide (b ≠ B.getD k.2 b) &&
    decide (prod (A.getD k.1 a) (B.getD k.2 b) = prod a b)) B l) A h

theorem fail {G : Type*} [Mul G] (M : Model G) {A B : List Word}
    (ha : A ≠ []) (hb : B ≠ []) {h : List (List Hint)}
    (t : test (A.map code) (B.map code) h) : ¬UniqueProds G := by
  classical
  intro u
  obtain ⟨a, ma⟩ := List.exists_mem_of_ne_nil A ha
  obtain ⟨b, mb⟩ := List.exists_mem_of_ne_nil B hb
  have x : A.toFinset.Nonempty := ⟨a, List.mem_toFinset.mpr ma⟩
  have y : B.toFinset.Nonempty := ⟨b, List.mem_toFinset.mpr mb⟩
  obtain ⟨_, pa, _, pb, un⟩ := u.uniqueMul_of_nonempty (x.image M.f) (y.image M.f)
  obtain ⟨i, mi, rfl⟩ := Finset.mem_image.mp pa
  obtain ⟨j, mj, rfl⟩ := Finset.mem_image.mp pb
  have ci := List.mem_map_of_mem (f := code) (List.mem_toFinset.mp mi)
  have cj := List.mem_map_of_mem (f := code) (List.mem_toFinset.mp mj)
  obtain ⟨l, hl⟩ := paired_ok t ci
  obtain ⟨k, hk⟩ := paired_ok hl cj
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨i', mi', ei⟩ := List.mem_map.mp (back ci k.1)
  obtain ⟨j', mj', ej⟩ := List.mem_map.mp (back cj k.2)
  have eq : M.f i' * M.f j' = M.f i * M.f j := M.coincide (by rw [ei, ej]; exact hk.2)
  have ne := (un (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr mi'))
    (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr mj')) eq).2
  exact hk.1 ((M.distinguish ne).symm.trans ej)
end Nil.Extension
