module

public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Reduced-word normal form for free products

This file constructs the reduced alternating word normal form for `Monoid.Coprod G H` via the
van der Waerden left-multiplication permutation action, and proves the structural boundary-merge
decomposition of products of reduced words.
-/

@[expose] public section

namespace Kappa

namespace CoprodWord

/-- Which free factor a letter `G ⊕ H` belongs to (`false` for `G`, `true` for `H`). -/
def side {G H : Type*} : G ⊕ H → Bool
  | .inl _ => false
  | .inr _ => true

/-- A letter is nontrivial if it is not `1` in its factor. -/
def isNonTriv {G H : Type*} [One G] [One H] : G ⊕ H → Prop
  | .inl g => g ≠ 1
  | .inr h => h ≠ 1

/-- Predicate asserting that the last letter of `l` (if any) has side `c`. -/
def endsWithSide {G H : Type*} (c : Bool) (l : List (G ⊕ H)) : Prop :=
  match l.getLast? with
  | none => False
  | some a => side a = c

/-- Predicate asserting that the first letter of `l` (if any) has side `c`. -/
def startsWithSide {G H : Type*} (c : Bool) (l : List (G ⊕ H)) : Prop :=
  match l.head? with
  | none => False
  | some a => side a = c

/-- The tail of a chain is a chain. -/
lemma isChain_tail {α : Type*} {R : α → α → Prop} {a : α} {l : List α}
    (h : (a :: l).IsChain R) : l.IsChain R := by
  cases l with
  | nil => exact List.IsChain.nil
  | cons b t => exact (List.isChain_cons_cons.mp h).2

/-- A prefix of a chain is a chain. -/
lemma isChain_left_of_append {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (h : (l₁ ++ l₂).IsChain R) : l₁.IsChain R := by
  induction l₁ with
  | nil => exact List.IsChain.nil
  | cons a t ih =>
    cases t with
    | nil => exact List.IsChain.singleton a
    | cons b t' =>
      have ⟨hab, hrest⟩ := List.isChain_cons_cons.mp h
      exact List.isChain_cons_cons.mpr ⟨hab, ih hrest⟩

/-- Joining two chains across a compatible boundary yields a chain on their concatenation. -/
lemma isChain_append_of_boundary {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (h₁ : l₁.IsChain R) (h₂ : l₂.IsChain R)
    (hjoin : ∀ a b, l₁.getLast? = some a → l₂.head? = some b → R a b) :
    (l₁ ++ l₂).IsChain R := by
  induction l₁ with
  | nil => simpa using h₂
  | cons x t ih =>
    cases t with
    | nil =>
      cases l₂ with
      | nil => exact List.IsChain.singleton x
      | cons y u =>
        exact List.isChain_cons_cons.mpr ⟨hjoin x y rfl rfl, h₂⟩
    | cons y t' =>
      have ⟨hxy, ht⟩ := List.isChain_cons_cons.mp h₁
      refine List.isChain_cons_cons.mpr ⟨hxy, ih ht ?_⟩
      intro a b ha hb
      exact hjoin a b (by simpa using ha) hb

/-- Extracting the boundary relation from a chain on a concatenation `l₁ ++ l₂`. -/
lemma isChain_rel_append {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (h : (l₁ ++ l₂).IsChain R) {a b : α}
    (ha : l₁.getLast? = some a) (hb : l₂.head? = some b) : R a b := by
  induction l₁ with
  | nil => simp at ha
  | cons x t ih =>
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at ha
      subst ha
      cases l₂ with
      | nil => simp at hb
      | cons y u =>
        simp only [List.head?_cons, Option.some.injEq] at hb
        subst hb
        exact (List.isChain_cons_cons.mp h).1
    | cons y t' =>
      exact ih (isChain_tail h) (by simpa using ha)

variable {G H : Type*} [Group G] [Group H]

/-- A reduced alternating word over `G` and `H`: every letter is nontrivial and consecutive
letters come from opposite factors. -/
structure ReducedWord (G H : Type*) [Group G] [Group H] where
  /-- The underlying list of letters. -/
  toList : List (G ⊕ H)
  /-- Every letter in the word is nontrivial. -/
  nontriv : ∀ a ∈ toList, isNonTriv a
  /-- Consecutive letters alternate between `G` and `H`. -/
  alt : toList.IsChain (fun a b ↦ side a ≠ side b)

@[ext]
lemma ReducedWord.ext {w₁ w₂ : ReducedWord G H} (h : w₁.toList = w₂.toList) : w₁ = w₂ := by
  cases w₁; cases w₂; simp only [ReducedWord.mk.injEq]; exact h

/-- The empty reduced word. -/
def emptyWord : ReducedWord G H where
  toList := []
  nontriv := by simp
  alt := List.IsChain.nil

/-- Length of a reduced word. -/
def ReducedWord.length (w : ReducedWord G H) : ℕ := w.toList.length

/-- Evaluate a letter into `Monoid.Coprod G H`. -/
def evalLetter : G ⊕ H → Monoid.Coprod G H
  | .inl g => Monoid.Coprod.inl g
  | .inr h => Monoid.Coprod.inr h

/-- Evaluate a reduced word into `Monoid.Coprod G H`. -/
def ofWord (w : ReducedWord G H) : Monoid.Coprod G H :=
  (w.toList.map evalLetter).prod

open scoped Classical in
/-- Raw list action of `g : G` on the left of a reduced list. -/
noncomputable def consLeftList (g : G) : List (G ⊕ H) → List (G ⊕ H)
  | [] => if g = 1 then [] else [.inl g]
  | .inl g' :: rest =>
    if g = 1 then .inl g' :: rest
    else if g * g' = 1 then rest
    else .inl (g * g') :: rest
  | .inr h :: rest => if g = 1 then .inr h :: rest else .inl g :: .inr h :: rest

open scoped Classical in
/-- Raw list action of `h : H` on the left of a reduced list. -/
noncomputable def consRightList (h : H) : List (G ⊕ H) → List (G ⊕ H)
  | [] => if h = 1 then [] else [.inr h]
  | .inr h' :: rest =>
    if h = 1 then .inr h' :: rest
    else if h * h' = 1 then rest
    else .inr (h * h') :: rest
  | .inl g :: rest => if h = 1 then .inl g :: rest else .inr h :: .inl g :: rest

omit [Group H] in
lemma consLeftList_one (l : List (G ⊕ H)) : consLeftList (1 : G) l = l := by
  cases l with
  | nil => simp [consLeftList]
  | cons a rest => cases a <;> simp [consLeftList]

omit [Group G] in
lemma consRightList_one (l : List (G ⊕ H)) : consRightList (1 : H) l = l := by
  cases l with
  | nil => simp [consRightList]
  | cons a rest => cases a <;> simp [consRightList]

/-- Left multiplication of a reduced word by `g : G` (van der Waerden action). -/
noncomputable def consLeft (g : G) (w : ReducedWord G H) : ReducedWord G H where
  toList := consLeftList g w.toList
  nontriv := by
    rcases w with ⟨l, hn, ha⟩
    cases l with
    | nil =>
      intro a ha'
      by_cases hg : g = 1
      · simp [consLeftList, hg] at ha'
      · simp only [consLeftList, hg, ↓reduceIte, List.mem_singleton] at ha'
        subst ha'
        exact hg
    | cons b rest =>
      cases b with
      | inr h =>
        intro a ha'
        by_cases hg : g = 1
        · simp only [consLeftList, hg, ↓reduceIte] at ha'
          exact hn a ha'
        · simp only [consLeftList, hg, ↓reduceIte, List.mem_cons] at ha'
          rcases ha' with rfl | hmem
          · exact hg
          · exact hn a (List.mem_cons.mpr hmem)
      | inl g' =>
        intro a ha'
        by_cases hg : g = 1
        · simp only [consLeftList, hg, ↓reduceIte] at ha'
          exact hn a ha'
        · by_cases hgg' : g * g' = 1
          · simp only [consLeftList, hg, hgg', ↓reduceIte] at ha'
            exact hn a (List.mem_cons_of_mem _ ha')
          · simp only [consLeftList, hg, hgg', ↓reduceIte, List.mem_cons] at ha'
            rcases ha' with rfl | hmem
            · exact hgg'
            · exact hn a (List.mem_cons_of_mem _ hmem)
  alt := by
    rcases w with ⟨l, hn, ha⟩
    cases l with
    | nil =>
      by_cases hg : g = 1
      · simp [consLeftList, hg]
      · simp [consLeftList, hg]
    | cons b rest =>
      cases b with
      | inr h =>
        by_cases hg : g = 1
        · simpa [consLeftList, hg] using ha
        · simp only [consLeftList, hg, ↓reduceIte]
          exact List.isChain_cons_cons.mpr ⟨by simp [side], ha⟩
      | inl g' =>
        by_cases hg : g = 1
        · simpa [consLeftList, hg] using ha
        · by_cases hgg' : g * g' = 1
          · simp only [consLeftList, hg, hgg', ↓reduceIte]
            exact isChain_tail ha
          · simp only [consLeftList, hg, hgg', ↓reduceIte]
            cases rest with
            | nil => exact List.IsChain.singleton _
            | cons c t =>
              have ⟨h1, h2⟩ := List.isChain_cons_cons.mp ha
              exact List.isChain_cons_cons.mpr ⟨by simpa [side] using h1, h2⟩

/-- Left multiplication of a reduced word by `h : H`. -/
noncomputable def consRight (h : H) (w : ReducedWord G H) : ReducedWord G H where
  toList := consRightList h w.toList
  nontriv := by
    rcases w with ⟨l, hn, ha⟩
    cases l with
    | nil =>
      intro a ha'
      by_cases hh : h = 1
      · simp [consRightList, hh] at ha'
      · simp only [consRightList, hh, ↓reduceIte, List.mem_singleton] at ha'
        subst ha'
        exact hh
    | cons b rest =>
      cases b with
      | inl g =>
        intro a ha'
        by_cases hh : h = 1
        · simp only [consRightList, hh, ↓reduceIte] at ha'
          exact hn a ha'
        · simp only [consRightList, hh, ↓reduceIte, List.mem_cons] at ha'
          rcases ha' with rfl | hmem
          · exact hh
          · exact hn a (List.mem_cons.mpr hmem)
      | inr h' =>
        intro a ha'
        by_cases hh : h = 1
        · simp only [consRightList, hh, ↓reduceIte] at ha'
          exact hn a ha'
        · by_cases hhh' : h * h' = 1
          · simp only [consRightList, hh, hhh', ↓reduceIte] at ha'
            exact hn a (List.mem_cons_of_mem _ ha')
          · simp only [consRightList, hh, hhh', ↓reduceIte, List.mem_cons] at ha'
            rcases ha' with rfl | hmem
            · exact hhh'
            · exact hn a (List.mem_cons_of_mem _ hmem)
  alt := by
    rcases w with ⟨l, hn, ha⟩
    cases l with
    | nil =>
      by_cases hh : h = 1
      · simp [consRightList, hh]
      · simp [consRightList, hh]
    | cons b rest =>
      cases b with
      | inl g =>
        by_cases hh : h = 1
        · simpa [consRightList, hh] using ha
        · simp only [consRightList, hh, ↓reduceIte]
          exact List.isChain_cons_cons.mpr ⟨by simp [side], ha⟩
      | inr h' =>
        by_cases hh : h = 1
        · simpa [consRightList, hh] using ha
        · by_cases hhh' : h * h' = 1
          · simp only [consRightList, hh, hhh', ↓reduceIte]
            exact isChain_tail ha
          · simp only [consRightList, hh, hhh', ↓reduceIte]
            cases rest with
            | nil => exact List.IsChain.singleton _
            | cons c t =>
              have ⟨h1, h2⟩ := List.isChain_cons_cons.mp ha
              exact List.isChain_cons_cons.mpr ⟨by simpa [side] using h1, h2⟩

lemma consLeft_one (w : ReducedWord G H) : consLeft (1 : G) w = w :=
  ReducedWord.ext (consLeftList_one w.toList)

lemma consRight_one (w : ReducedWord G H) : consRight (1 : H) w = w :=
  ReducedWord.ext (consRightList_one w.toList)

lemma consLeft_mul (g₁ g₂ : G) (w : ReducedWord G H) :
    consLeft g₁ (consLeft g₂ w) = consLeft (g₁ * g₂) w := by
  apply ReducedWord.ext
  change consLeftList g₁ (consLeftList g₂ w.toList) = consLeftList (g₁ * g₂) w.toList
  by_cases hg₂ : g₂ = 1
  · subst hg₂; rw [consLeftList_one, mul_one]
  by_cases hg₁ : g₁ = 1
  · subst hg₁; rw [consLeftList_one, one_mul]
  rcases w with ⟨l, hn, ha⟩
  cases l with
  | nil =>
    by_cases h12 : g₁ * g₂ = 1 <;> simp [consLeftList, hg₁, hg₂, h12]
  | cons a rest =>
    cases a with
    | inr h =>
      by_cases h12 : g₁ * g₂ = 1 <;> simp [consLeftList, hg₁, hg₂, h12]
    | inl g' =>
      have hg'ne : g' ≠ 1 := hn (.inl g') (List.mem_cons_self ..)
      by_cases h2' : g₂ * g' = 1
      · have hg2_eq : g' = g₂⁻¹ := eq_inv_of_mul_eq_one_right h2'
        have hlhs : consLeftList g₁ (consLeftList g₂ (.inl g' :: rest)) = .inl g₁ :: rest := by
          simp only [consLeftList, hg₂, h2', ↓reduceIte]
          cases rest with
          | nil => simp [hg₁]
          | cons b t =>
            cases b with
            | inl x =>
              have h1 := (List.isChain_cons_cons.mp ha).1
              simp [side] at h1
            | inr h => simp [hg₁]
        rw [hlhs]
        by_cases h12 : g₁ * g₂ = 1
        · have hg1_eq : g₁ = g' := by
            rw [hg2_eq, eq_inv_of_mul_eq_one_left h12]
          rw [consLeftList, ite_eq_left h12, hg1_eq]
        · have h12' : g₁ * g₂ * g' = g₁ := by rw [mul_assoc, h2', mul_one]
          simp [consLeftList, h12, h12', hg₁]
      · by_cases h12 : g₁ * g₂ = 1
        · have h12' : g₁ * (g₂ * g') = g' := by rw [← mul_assoc, h12, one_mul]
          simp [consLeftList, hg₁, hg₂, h2', h12, h12', hg'ne]
        · by_cases h12' : g₁ * (g₂ * g') = 1
          · have h12'' : g₁ * g₂ * g' = 1 := by rwa [mul_assoc]
            simp [consLeftList, hg₁, hg₂, h2', h12, h12', h12'']
          · simp [consLeftList, hg₁, hg₂, h2', h12, h12', mul_assoc]

lemma consRight_mul (h₁ h₂ : H) (w : ReducedWord G H) :
    consRight h₁ (consRight h₂ w) = consRight (h₁ * h₂) w := by
  apply ReducedWord.ext
  change consRightList h₁ (consRightList h₂ w.toList) = consRightList (h₁ * h₂) w.toList
  by_cases hh₂ : h₂ = 1
  · subst hh₂; rw [consRightList_one, mul_one]
  by_cases hh₁ : h₁ = 1
  · subst hh₁; rw [consRightList_one, one_mul]
  rcases w with ⟨l, hn, ha⟩
  cases l with
  | nil =>
    by_cases h12 : h₁ * h₂ = 1 <;> simp [consRightList, hh₁, hh₂, h12]
  | cons a rest =>
    cases a with
    | inl g =>
      by_cases h12 : h₁ * h₂ = 1 <;> simp [consRightList, hh₁, hh₂, h12]
    | inr h' =>
      have hh'ne : h' ≠ 1 := hn (.inr h') (List.mem_cons_self ..)
      by_cases h2' : h₂ * h' = 1
      · have hh2_eq : h' = h₂⁻¹ := eq_inv_of_mul_eq_one_right h2'
        have hlhs : consRightList h₁ (consRightList h₂ (.inr h' :: rest)) = .inr h₁ :: rest := by
          simp only [consRightList, hh₂, h2', ↓reduceIte]
          cases rest with
          | nil => simp [hh₁]
          | cons b t =>
            cases b with
            | inr x =>
              have h1 := (List.isChain_cons_cons.mp ha).1
              simp [side] at h1
            | inl g => simp [hh₁]
        rw [hlhs]
        by_cases h12 : h₁ * h₂ = 1
        · have hh1_eq : h₁ = h' := by
            rw [hh2_eq, eq_inv_of_mul_eq_one_left h12]
          rw [consRightList, ite_eq_left h12, hh1_eq]
        · have h12' : h₁ * h₂ * h' = h₁ := by rw [mul_assoc, h2', mul_one]
          simp [consRightList, h12, h12', hh₁]
      · by_cases h12 : h₁ * h₂ = 1
        · have h12' : h₁ * (h₂ * h') = h' := by rw [← mul_assoc, h12, one_mul]
          simp [consRightList, hh₁, hh₂, h2', h12, h12', hh'ne]
        · by_cases h12' : h₁ * (h₂ * h') = 1
          · have h12'' : h₁ * h₂ * h' = 1 := by rwa [mul_assoc]
            simp [consRightList, hh₁, hh₂, h2', h12, h12', h12'']
          · simp [consRightList, hh₁, hh₂, h2', h12, h12', mul_assoc]

/-- Action of `G` on `ReducedWord G H` by left multiplication. -/
noncomputable def actLeft : G →* Equiv.Perm (ReducedWord G H) where
  toFun g :=
    { toFun := consLeft g
      invFun := consLeft g⁻¹
      left_inv := fun w ↦ by rw [consLeft_mul, inv_mul_cancel, consLeft_one]
      right_inv := fun w ↦ by rw [consLeft_mul, mul_inv_cancel, consLeft_one] }
  map_one' := Equiv.ext fun w ↦ consLeft_one w
  map_mul' g₁ g₂ := Equiv.ext fun w ↦ (consLeft_mul g₁ g₂ w).symm

/-- Action of `H` on `ReducedWord G H` by left multiplication. -/
noncomputable def actRight : H →* Equiv.Perm (ReducedWord G H) where
  toFun h :=
    { toFun := consRight h
      invFun := consRight h⁻¹
      left_inv := fun w ↦ by rw [consRight_mul, inv_mul_cancel, consRight_one]
      right_inv := fun w ↦ by rw [consRight_mul, mul_inv_cancel, consRight_one] }
  map_one' := Equiv.ext fun w ↦ consRight_one w
  map_mul' h₁ h₂ := Equiv.ext fun w ↦ (consRight_mul h₁ h₂ w).symm

/-- The van der Waerden action of `Monoid.Coprod G H` on `ReducedWord G H`. -/
noncomputable def act : Monoid.Coprod G H →* Equiv.Perm (ReducedWord G H) :=
  Monoid.Coprod.lift actLeft actRight

/-- Reduced normal form of an element of `Monoid.Coprod G H`. -/
noncomputable def toWord (x : Monoid.Coprod G H) : ReducedWord G H :=
  act x emptyWord

lemma ofWord_consLeft (g : G) (w : ReducedWord G H) :
    ofWord (consLeft g w) = Monoid.Coprod.inl g * ofWord w := by
  by_cases hg : g = 1
  · subst hg; simp [consLeft_one]
  rcases w with ⟨l, hn, ha⟩
  cases l with
  | nil => simp [ofWord, consLeft, consLeftList, evalLetter, hg]
  | cons a rest =>
    cases a with
    | inr h => simp [ofWord, consLeft, consLeftList, evalLetter, hg]
    | inl g' =>
      by_cases hgg' : g * g' = 1
      · simp only [ofWord, consLeft, consLeftList, hg, hgg', ↓reduceIte, List.map_cons,
          List.prod_cons, evalLetter]
        rw [← mul_assoc, ← map_mul, hgg', map_one, one_mul]
      · simp only [ofWord, consLeft, consLeftList, hg, hgg', ↓reduceIte, List.map_cons,
          List.prod_cons, evalLetter]
        rw [← mul_assoc, ← map_mul]

lemma ofWord_consRight (h : H) (w : ReducedWord G H) :
    ofWord (consRight h w) = Monoid.Coprod.inr h * ofWord w := by
  by_cases hh : h = 1
  · subst hh; simp [consRight_one]
  rcases w with ⟨l, hn, ha⟩
  cases l with
  | nil => simp [ofWord, consRight, consRightList, evalLetter, hh]
  | cons a rest =>
    cases a with
    | inl g => simp [ofWord, consRight, consRightList, evalLetter, hh]
    | inr h' =>
      by_cases hhh' : h * h' = 1
      · simp only [ofWord, consRight, consRightList, hh, hhh', ↓reduceIte, List.map_cons,
          List.prod_cons, evalLetter]
        rw [← mul_assoc, ← map_mul, hhh', map_one, one_mul]
      · simp only [ofWord, consRight, consRightList, hh, hhh', ↓reduceIte, List.map_cons,
          List.prod_cons, evalLetter]
        rw [← mul_assoc, ← map_mul]

lemma ofWord_act (x : Monoid.Coprod G H) (w : ReducedWord G H) :
    ofWord (act x w) = x * ofWord w := by
  induction x using Monoid.Coprod.induction_on generalizing w with
  | inl g =>
    change ofWord (consLeft g w) = Monoid.Coprod.inl g * ofWord w
    exact ofWord_consLeft g w
  | inr h =>
    change ofWord (consRight h w) = Monoid.Coprod.inr h * ofWord w
    exact ofWord_consRight h w
  | mul x y ihx ihy =>
    rw [map_mul, Equiv.Perm.mul_apply, ihx, ihy, mul_assoc]

lemma ofWord_toWord (x : Monoid.Coprod G H) : ofWord (toWord x) = x := by
  simpa [toWord, ofWord, emptyWord] using ofWord_act x emptyWord

lemma toWord_ofWord (w : ReducedWord G H) : toWord (ofWord w) = w := by
  rcases w with ⟨l, hn, ha⟩
  induction l with
  | nil =>
    change act (1 : Monoid.Coprod G H) emptyWord = emptyWord
    simp
  | cons a rest ih =>
    have hrest_nt : ∀ b ∈ rest, isNonTriv b := fun b hb ↦ hn b (List.mem_cons_of_mem _ hb)
    have hrest_alt : rest.IsChain (fun x y ↦ side x ≠ side y) := isChain_tail ha
    have ih' := ih hrest_nt hrest_alt
    have ha_nt : isNonTriv a := hn a (List.mem_cons_self ..)
    have hof : ofWord ⟨a :: rest, hn, ha⟩ =
        evalLetter a * ofWord ⟨rest, hrest_nt, hrest_alt⟩ := rfl
    rw [toWord, hof, map_mul, Equiv.Perm.mul_apply]
    change act (evalLetter a) (toWord (ofWord ⟨rest, hrest_nt, hrest_alt⟩)) = _
    rw [ih']
    apply ReducedWord.ext
    cases a with
    | inl g =>
      change consLeftList g rest = .inl g :: rest
      have hg : g ≠ 1 := ha_nt
      cases rest with
      | nil => simp [consLeftList, hg]
      | cons b t =>
        cases b with
        | inl g' =>
          have h1 := (List.isChain_cons_cons.mp ha).1
          simp [side] at h1
        | inr h => simp [consLeftList, hg]
    | inr h =>
      change consRightList h rest = .inr h :: rest
      have hh : h ≠ 1 := ha_nt
      cases rest with
      | nil => simp [consRightList, hh]
      | cons b t =>
        cases b with
        | inr h' =>
          have h1 := (List.isChain_cons_cons.mp ha).1
          simp [side] at h1
        | inl g => simp [consRightList, hh]

lemma toWord_injective : Function.Injective (@toWord G H _ _) :=
  Function.LeftInverse.injective ofWord_toWord

lemma toWord_mul (x y : Monoid.Coprod G H) : toWord (x * y) = act x (toWord y) := by
  simp [toWord, map_mul]

/-- The reduced-word length of an element of `Monoid.Coprod G H`. -/
noncomputable def wordLen (x : Monoid.Coprod G H) : ℕ := (toWord x).length

lemma wordLen_eq_zero_iff (x : Monoid.Coprod G H) : wordLen x = 0 ↔ x = 1 := by
  constructor
  · intro h
    have hnil : (toWord x).toList = [] := List.eq_nil_of_length_eq_zero h
    have h1 : toWord x = emptyWord := ReducedWord.ext hnil
    rw [← ofWord_toWord x, h1]
    rfl
  · rintro rfl
    change (act (1 : Monoid.Coprod G H) emptyWord).toList.length = 0
    simp [emptyWord]

lemma consLeft_length_le (g : G) (w : ReducedWord G H) :
    (consLeft g w).length ≤ w.length + 1 := by
  change (consLeftList g w.toList).length ≤ w.toList.length + 1
  by_cases hg : g = 1
  · rw [hg, consLeftList_one]; omega
  cases w.toList with
  | nil => simp [consLeftList, hg]
  | cons a rest =>
    cases a with
    | inr h => simp [consLeftList, hg]
    | inl g' =>
      by_cases hgg' : g * g' = 1
      · simp [consLeftList, hg, hgg']; omega
      · simp [consLeftList, hg, hgg']

lemma consRight_length_le (h : H) (w : ReducedWord G H) :
    (consRight h w).length ≤ w.length + 1 := by
  change (consRightList h w.toList).length ≤ w.toList.length + 1
  by_cases hh : h = 1
  · rw [hh, consRightList_one]; omega
  cases w.toList with
  | nil => simp [consRightList, hh]
  | cons a rest =>
    cases a with
    | inl g => simp [consRightList, hh]
    | inr h' =>
      by_cases hhh' : h * h' = 1
      · simp [consRightList, hh, hhh']; omega
      · simp [consRightList, hh, hhh']

/-- Every reduced word `w` satisfies `(act (ofWord w) v).length ≤ w.length + v.length`. -/
lemma act_length_le (w v : ReducedWord G H) :
    (act (ofWord w) v).length ≤ w.length + v.length := by
  rcases w with ⟨l, hn, ha⟩
  induction l generalizing v with
  | nil =>
    change (act (1 : Monoid.Coprod G H) v).length ≤ 0 + v.length
    simp
  | cons a rest ih =>
    have hrest_nt : ∀ b ∈ rest, isNonTriv b := fun b hb ↦ hn b (List.mem_cons_of_mem _ hb)
    have hrest_alt : rest.IsChain (fun x y ↦ side x ≠ side y) := isChain_tail ha
    have hof : ofWord ⟨a :: rest, hn, ha⟩ =
        evalLetter a * ofWord ⟨rest, hrest_nt, hrest_alt⟩ := rfl
    rw [hof, map_mul, Equiv.Perm.mul_apply]
    have hstep : (act (evalLetter a) (act (ofWord ⟨rest, hrest_nt, hrest_alt⟩) v)).length ≤
        (act (ofWord ⟨rest, hrest_nt, hrest_alt⟩) v).length + 1 := by
      cases a with
      | inl g => exact consLeft_length_le g _
      | inr h => exact consRight_length_le h _
    have hih := ih v hrest_nt hrest_alt
    change (act (evalLetter a) (act (ofWord ⟨rest, hrest_nt, hrest_alt⟩) v)).length ≤
      (rest.length + 1) + v.length
    change (act (ofWord ⟨rest, hrest_nt, hrest_alt⟩) v).length ≤ rest.length + v.length at hih
    omega

lemma wordLen_mul_le (x y : Monoid.Coprod G H) : wordLen (x * y) ≤ wordLen x + wordLen y := by
  have hx := ofWord_toWord x
  conv_lhs => rw [← hx, wordLen, toWord_mul]
  exact act_length_le (toWord x) (toWord y)

/-- Concatenating two reduced words whose boundary letters have different sides gives the reduced
word of their product. -/
lemma toWord_mul_of_boundary_ne (x y : Monoid.Coprod G H)
    (hjoin : ∀ a b, (toWord x).toList.getLast? = some a →
      (toWord y).toList.head? = some b → side a ≠ side b) :
    (toWord (x * y)).toList = (toWord x).toList ++ (toWord y).toList := by
  let w : ReducedWord G H :=
    { toList := (toWord x).toList ++ (toWord y).toList
      nontriv := fun a ha ↦ by
        rcases List.mem_append.mp ha with h | h
        · exact (toWord x).nontriv a h
        · exact (toWord y).nontriv a h
      alt := isChain_append_of_boundary (toWord x).alt (toWord y).alt hjoin }
  have hof : ofWord w = x * y := by
    unfold ofWord
    dsimp only [w]
    rw [List.map_append, List.prod_append]
    exact congrArg₂ (· * ·) (ofWord_toWord x) (ofWord_toWord y)
  have hto := congrArg ReducedWord.toList (toWord_ofWord w)
  rw [hof] at hto
  exact hto

/-- Structural decomposition of the reduced product of two reduced words `w₁` and `w₂`:
either `w₁ * w₂` has length `≤ w₁.length + w₂.length - 2`, or there is no full cancellation at the
boundary (either pure concatenation of length `w₁.length + w₂.length`, or a single boundary merge
of length `w₁.length + w₂.length - 1`). -/
lemma prod_toList_cases (w₁ w₂ : ReducedWord G H) :
    (toWord (ofWord w₁ * ofWord w₂)).length + 2 ≤ w₁.length + w₂.length ∨
    (toWord (ofWord w₁ * ofWord w₂)).toList = w₁.toList ++ w₂.toList ∨
    (∃ p q : List (G ⊕ H), ∃ u₁ u₂ : G, u₁ ≠ 1 ∧ u₂ ≠ 1 ∧ u₁ * u₂ ≠ 1 ∧
      w₁.toList = p ++ [.inl u₁] ∧ w₂.toList = .inl u₂ :: q ∧
      (toWord (ofWord w₁ * ofWord w₂)).toList = p ++ .inl (u₁ * u₂) :: q) ∨
    (∃ p q : List (G ⊕ H), ∃ v₁ v₂ : H, v₁ ≠ 1 ∧ v₂ ≠ 1 ∧ v₁ * v₂ ≠ 1 ∧
      w₁.toList = p ++ [.inr v₁] ∧ w₂.toList = .inr v₂ :: q ∧
      (toWord (ofWord w₁ * ofWord w₂)).toList = p ++ .inr (v₁ * v₂) :: q) := by
  cases h₁ : w₁.toList.reverse with
  | nil =>
    have hnil : w₁.toList = [] := List.reverse_eq_nil_iff.mp h₁
    right; left
    have hof1 : ofWord w₁ = 1 := by simp [ofWord, hnil]
    rw [hof1, one_mul, toWord_ofWord, hnil, List.nil_append]
  | cons a pRev =>
    have hw₁ : w₁.toList = pRev.reverse ++ [a] := by
      have := congrArg List.reverse h₁
      simpa using this
    cases h₂ : w₂.toList with
    | nil =>
      right; left
      have hof2 : ofWord w₂ = 1 := by simp [ofWord, h₂]
      rw [hof2, mul_one, toWord_ofWord, List.append_nil]
    | cons b q =>
      have ha_nt : isNonTriv a := w₁.nontriv a (by rw [hw₁]; simp)
      have hb_nt : isNonTriv b := w₂.nontriv b (by rw [h₂]; simp)
      have hp_nt : ∀ c ∈ pRev.reverse, isNonTriv c := fun c hc ↦
        w₁.nontriv c (by rw [hw₁]; exact List.mem_append_left _ hc)
      have hq_nt : ∀ c ∈ q, isNonTriv c := fun c hc ↦
        w₂.nontriv c (by rw [h₂]; exact List.mem_cons_of_mem _ hc)
      have hp_alt : pRev.reverse.IsChain (fun x y ↦ side x ≠ side y) :=
        isChain_left_of_append (hw₁ ▸ w₁.alt)
      have hq_alt : q.IsChain (fun x y ↦ side x ≠ side y) :=
        isChain_tail (h₂ ▸ w₂.alt)
      let wp : ReducedWord G H := ⟨pRev.reverse, hp_nt, hp_alt⟩
      let wq : ReducedWord G H := ⟨q, hq_nt, hq_alt⟩
      have hof1 : ofWord w₁ = ofWord wp * evalLetter a := by simp [ofWord, wp, hw₁]
      have hof2 : ofWord w₂ = evalLetter b * ofWord wq := by simp [ofWord, wq, h₂]
      by_cases hside : side a = side b
      · cases a with
        | inl u₁ =>
          cases b with
          | inr _ => simp [side] at hside
          | inl u₂ =>
            by_cases hu : u₁ * u₂ = 1
            · left
              have hprod : ofWord w₁ * ofWord w₂ = ofWord wp * ofWord wq := by
                rw [hof1, hof2, mul_assoc, ← mul_assoc (evalLetter (.inl u₁))]
                change ofWord wp * ((Monoid.Coprod.inl u₁ * Monoid.Coprod.inl u₂) * ofWord wq) = _
                rw [← map_mul, hu, map_one, one_mul]
              have hlen : wordLen (ofWord wp * ofWord wq) ≤ wp.length + wq.length := by
                have := wordLen_mul_le (ofWord wp) (ofWord wq)
                simpa [wordLen, toWord_ofWord] using this
              have hw1len : w₁.length = wp.length + 1 := by
                simp [ReducedWord.length, wp, hw₁]
              have hw2len : w₂.length = wq.length + 1 := by
                simp [ReducedWord.length, wq, h₂]
              rw [hprod]
              change wordLen (ofWord wp * ofWord wq) + 2 ≤ w₁.length + w₂.length
              omega
            · right; right; left
              refine ⟨pRev.reverse, q, u₁, u₂, ha_nt, hb_nt, hu, hw₁, rfl, ?_⟩
              have hjoin1 : ∀ x y, pRev.reverse.getLast? = some x →
                  ([Sum.inl (u₁ * u₂)] : List (G ⊕ H)).head? = some y → side x ≠ side y := by
                intro x y hx hy
                have hy' : y = Sum.inl (u₁ * u₂) := Option.some.inj hy.symm
                subst hy'
                have hchain := hw₁ ▸ w₁.alt
                have hlast : side x ≠ side (Sum.inl u₁ : G ⊕ H) :=
                  isChain_rel_append hchain hx rfl
                simpa [side] using hlast
              have hjoin2 : ∀ x y, (pRev.reverse ++ [Sum.inl (u₁ * u₂)]).getLast? = some x →
                  q.head? = some y → side x ≠ side y := by
                intro x y hx hy
                have hx' : x = Sum.inl (u₁ * u₂) := by simpa using hx.symm
                subst hx'
                have hchain := h₂ ▸ w₂.alt
                cases q with
                | nil => simp at hy
                | cons z t =>
                  have hy' : y = z := Option.some.inj hy.symm
                  subst hy'
                  have h1 := (List.isChain_cons_cons.mp hchain).1
                  simpa [side] using h1
              let wm : ReducedWord G H :=
                { toList := pRev.reverse ++ Sum.inl (u₁ * u₂) :: q
                  nontriv := fun c hc ↦ by
                    rcases List.mem_append.mp hc with h | h
                    · exact hp_nt c h
                    · rcases List.mem_cons.mp h with rfl | h'
                      · exact hu
                      · exact hq_nt c h'
                  alt := by
                    have h1 : (pRev.reverse ++ [Sum.inl (u₁ * u₂)]).IsChain
                        (fun x y ↦ side x ≠ side y) :=
                      isChain_append_of_boundary hp_alt (List.IsChain.singleton _) hjoin1
                    have h2 := isChain_append_of_boundary h1 hq_alt hjoin2
                    simpa [List.append_assoc] using h2 }
              have hofm : ofWord wm = ofWord w₁ * ofWord w₂ := by
                rw [hof1, hof2]
                simp only [ofWord, wm, wp, wq, List.map_append, List.map_cons,
                  List.prod_append, List.prod_cons, evalLetter, map_mul, mul_assoc]
              have := congrArg ReducedWord.toList (toWord_ofWord wm)
              rw [hofm] at this
              exact this
        | inr v₁ =>
          cases b with
          | inl _ => simp [side] at hside
          | inr v₂ =>
            by_cases hv : v₁ * v₂ = 1
            · left
              have hprod : ofWord w₁ * ofWord w₂ = ofWord wp * ofWord wq := by
                rw [hof1, hof2, mul_assoc, ← mul_assoc (evalLetter (.inr v₁))]
                change ofWord wp * ((Monoid.Coprod.inr v₁ * Monoid.Coprod.inr v₂) * ofWord wq) = _
                rw [← map_mul, hv, map_one, one_mul]
              have hlen : wordLen (ofWord wp * ofWord wq) ≤ wp.length + wq.length := by
                have := wordLen_mul_le (ofWord wp) (ofWord wq)
                simpa [wordLen, toWord_ofWord] using this
              have hw1len : w₁.length = wp.length + 1 := by
                simp [ReducedWord.length, wp, hw₁]
              have hw2len : w₂.length = wq.length + 1 := by
                simp [ReducedWord.length, wq, h₂]
              rw [hprod]
              change wordLen (ofWord wp * ofWord wq) + 2 ≤ w₁.length + w₂.length
              omega
            · right; right; right
              refine ⟨pRev.reverse, q, v₁, v₂, ha_nt, hb_nt, hv, hw₁, rfl, ?_⟩
              have hjoin1 : ∀ x y, pRev.reverse.getLast? = some x →
                  ([Sum.inr (v₁ * v₂)] : List (G ⊕ H)).head? = some y → side x ≠ side y := by
                intro x y hx hy
                have hy' : y = Sum.inr (v₁ * v₂) := Option.some.inj hy.symm
                subst hy'
                have hchain := hw₁ ▸ w₁.alt
                have hlast : side x ≠ side (Sum.inr v₁ : G ⊕ H) :=
                  isChain_rel_append hchain hx rfl
                simpa [side] using hlast
              have hjoin2 : ∀ x y, (pRev.reverse ++ [Sum.inr (v₁ * v₂)]).getLast? = some x →
                  q.head? = some y → side x ≠ side y := by
                intro x y hx hy
                have hx' : x = Sum.inr (v₁ * v₂) := by simpa using hx.symm
                subst hx'
                have hchain := h₂ ▸ w₂.alt
                cases q with
                | nil => simp at hy
                | cons z t =>
                  have hy' : y = z := Option.some.inj hy.symm
                  subst hy'
                  have h1 := (List.isChain_cons_cons.mp hchain).1
                  simpa [side] using h1
              let wm : ReducedWord G H :=
                { toList := pRev.reverse ++ Sum.inr (v₁ * v₂) :: q
                  nontriv := fun c hc ↦ by
                    rcases List.mem_append.mp hc with h | h
                    · exact hp_nt c h
                    · rcases List.mem_cons.mp h with rfl | h'
                      · exact hv
                      · exact hq_nt c h'
                  alt := by
                    have h1 : (pRev.reverse ++ [Sum.inr (v₁ * v₂)]).IsChain
                        (fun x y ↦ side x ≠ side y) :=
                      isChain_append_of_boundary hp_alt (List.IsChain.singleton _) hjoin1
                    have h2 := isChain_append_of_boundary h1 hq_alt hjoin2
                    simpa [List.append_assoc] using h2 }
              have hofm : ofWord wm = ofWord w₁ * ofWord w₂ := by
                rw [hof1, hof2]
                simp only [ofWord, wm, wp, wq, List.map_append, List.map_cons,
                  List.prod_append, List.prod_cons, evalLetter, map_mul, mul_assoc]
              have := congrArg ReducedWord.toList (toWord_ofWord wm)
              rw [hofm] at this
              exact this
      · right; left
        have h := toWord_mul_of_boundary_ne (ofWord w₁) (ofWord w₂) (by
          rw [toWord_ofWord, toWord_ofWord, hw₁, h₂]
          intro x y hx hy
          have hx' : x = a := by simpa using hx.symm
          have hy' : y = b := Option.some.inj hy.symm
          rw [hx', hy']
          exact hside)
        rw [toWord_ofWord, toWord_ofWord, h₂] at h
        exact h

end CoprodWord

end Kappa
