module

public import Order.Weeks.Basic

/-! Detection of all coordinates by one integral cycle of the tagged rectangle.
Sort the cells by target and sum the weights of each successive block. -/

@[expose] public section

namespace Weeks

structure Entry where
  idx : ℕ
  target : Word
  wt : ℤ
  script : Script
  deriving Inhabited
abbrev Row := Word × List Entry
abbrev Col := Word × ℕ
abbrev Cell := Row × Col
def entry (p : Cell) : Entry := p.1.2[p.2.2]?.getD default
def weight (p : Cell) := (entry p).wt
def target (p : Cell) := ((entry p).idx, (entry p).target)
def verified (p : Cell) := cert p.1.1 p.2.1 (entry p).target (entry p).script
def index (k : ℕ × Word) : ℤ := k.1
def decode (k : ℕ × Word) := val k.2
def left (r : Row) := val r.1
def right (c : Col) := val c.1
open Classical in
noncomputable def support {I : Type} (T : List I) (u : I → W) : Finset W :=
  (T.map u).toFinset

section
variable {I J K X : Type}
def scan [DecidableEq K] (k : K) (n : ℤ) : List (K × ℤ) → Bool
  | [] => n == 0
  | (a, b) :: L => if k = a then scan k (n + b) L else (n == 0 && scan a b L)

/-- Structural recursion keeps the reordering reducible by the kernel. -/
def radix (rank : I → ℤ) : ℕ → List I → List I
  | 0, L => L
  | n + 1, L =>
    if L.isEmpty then L else
    let bit := fun i => (rank i / (2 : ℤ) ^ n) % 2 == 0
    radix rank n (L.filter bit) ++ radix rank n (L.filter (fun a => !bit a))

theorem radix_perm (rank : I → ℤ) (n : ℕ) (L : List I) : (radix rank n L).Perm L := by
  induction n generalizing L with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    rw [radix]
    split
    · exact List.Perm.refl _
    · exact ((ih _).append (ih _)).trans (List.filter_append_perm _ _)

def check [DecidableEq K] [Inhabited K] (bits : ℕ) (order : K → ℤ)
    (L : List I) (key : I → K) (w : I → ℤ) : Bool :=
  scan default 0 (radix (fun a => order a.1) bits (L.map fun i => (key i, w i)))

theorem scan_spec [DecidableEq K] (f : K → ℤ) (L : List (K × ℤ)) (k : K) (n : ℤ)
    (h : scan k n L = true) :
    n * f k + (L.map fun i => i.2 * f i.1).sum = 0 := by
  induction L generalizing k n with
  | nil => simp [scan] at h; simp [h]
  | cons ab L ih =>
    obtain ⟨a, b⟩ := ab
    simp only [scan] at h
    simp only [List.map_cons, List.sum_cons]
    split at h
    · subst a
      rw [← add_assoc, ← add_mul]
      exact ih _ _ h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, zero_mul, zero_add]
      exact ih _ _ h.2

theorem annihilates [DecidableEq K] [Inhabited K] {bits : ℕ} {order : K → ℤ}
    {L : List I} {key : I → K} {w : I → ℤ}
    (h : check bits order L key w = true) (f : K → ℤ) :
    (L.map fun i => w i * f (key i)).sum = 0 := by
  unfold check at h
  have hs := scan_spec f _ _ _ h
  rw [zero_mul, zero_add, ((radix_perm _ _ _).map _).sum_eq] at hs
  simpa only [List.map_map, Function.comp_def] using hs

theorem diagonal [DecidableEq X] (L : List I) (u : I → X) (w : I → ℤ)
    (nd : (L.map u).Nodup) (p : I) (hp : p ∈ L) :
    (L.map fun i => w i * (if u i = u p then 1 else 0)).sum = w p := by
  induction L with
  | nil => simp at hp
  | cons a L ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hp with he | ht
    · subst a
      have hz : ∀ i ∈ L, w i * (if u i = u p then 1 else 0) = 0 := by
        intro i hi
        rw [ite_eq_right (show u i ≠ u p from fun h => nd.1 (List.mem_map.mpr ⟨i, hi,
          h⟩)), mul_zero]
      rw [List.sum_eq_zero]
      · simp
      · intro x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        exact hz i hi
    · have hne : u a ≠ u p := fun h => nd.1 (h.symm ▸ List.mem_map_of_mem ht)
      rw [ite_eq_right hne, mul_zero, zero_add, ih nd.2 ht]

theorem product_map (L : List I) (R : List J) (u : I → X) (v : J → X) :
    (L.product R).map (fun p => (u p.1, v p.2)) = (L.map u).product (R.map v) := by
  induction L with
  | nil => simp [List.product]
  | cons i L ih =>
    simp only [List.product, List.flatMap_cons, List.map_cons, List.map_append,
      List.map_map, Function.comp_def] at ih ⊢
    rw [ih]

theorem swap_sum (L : List I) (R : List J) (f : I × J → ℤ) :
    ((L.product R).map f).sum = ((R.product L).map fun p => f (p.2, p.1)).sum := by
  induction L with
  | nil => induction R <;> simp_all [List.product]
  | cons a L ih =>
    have splitR (U : List J) :
        ((U.product (a :: L)).map fun p => f (p.2, p.1)).sum =
        (U.map fun j => f (a, j)).sum + ((U.product L).map fun p => f (p.2, p.1)).sum := by
      induction U with
      | nil => simp [List.product]
      | cons b U hh =>
        simp only [List.product, List.flatMap_cons, List.map_cons, List.map_append, List.sum_append,
          List.sum_cons, List.map_map, Function.comp_def] at hh ⊢
        rw [hh]
        ring
    rw [splitR, ← ih]
    simp only [List.product, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_map, Function.comp_def]

theorem linear (L : List I) (w a b c : I → ℤ) :
    (L.map fun i => w i * (a i + b i - c i)).sum =
      (L.map fun i => w i * a i).sum + (L.map fun i => w i * b i).sum -
      (L.map fun i => w i * c i).sum := by
  induction L with
  | nil => simp
  | cons i L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

end

end Weeks
