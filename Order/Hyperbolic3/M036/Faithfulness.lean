module
public import Order.Hyperbolic3.M036.FaithfulnessData
public import Order.Hyperbolic3.M036.Automorphisms
public import Order.Hyperbolic3.M036.NotDiffuse

/-!
# Faithfulness (`M036.Faithful.ρ_inj`) via 2D Lebesgue-grid Voronoi homotopy over `B₁₀`

We certify the complete `67 × 67` multiplication table of `B₁₀ = {g ∈ Γ | F_sym(g) ≤ 10}`
with explicit `Proof.Script` certificates (`checkB10Mult_ok : decide +kernel`), yielding
the `B₁₀` Triangle Relation Law (`stepM_mul`).

Then, for any generator step `g₁ = g₀ * val r s [c]`, we interpolate linearly in Minkowski
coordinates `ℝ⁴` over `(s, t) ∈ [0, 1]²` between `Φ idM` and the segment `[Φ(g₀), Φ(g₁)]`.
An elementary nested-dyadic-square compactness lemma (`dyadic_lebesgue_2d`, zero topology
imports) yields `N = 2 ^ k` so every unit grid square lies in a single active minimizer
clique `Act(s₀, t₀)` (whose elements are pairwise in `B₁₀` by `dirichlet_radius` and
`F_le_of_bisector`). Telescoping the `N × N` grid gives

`radialProd (2 ^ k) (ρSym g₀) * val r s [c] = radialProd (2 ^ k) (ρSym (g₀ * val r s [c]))`

for all sufficiently large `k`. Applying this along any word `w` with `ρSym (val r s w) = idM`
at a single common resolution `K = max_r k_r` yields `val r s w = 1`, hence `ρSym` and
`Rep.ρ` are injective.

We then assemble the unconditional `Boundary.Model` (`M036.Faithful.model`), the
unconditional `Boundary.Frame` (`M036.Faithful.frame`), and the bridge to `UniqueProds M036.G`.
-/

@[expose] public section
noncomputable section

namespace M036.Faithful

open Proof Proof.L Witness.M44 Boundary Complex Character
open M036.Rep M036.Sym M036.DirichletData M036.Dirichlet M036.FaithfulData

/-! ## Part 1: Certified `B₁₀` multiplication table and Triangle Relation Law -/

def ball10Arr : Array Word := ball10Words.toArray
def ball10CoeffArr : Array (Five.Four ℤ) := ball10Coeffs.toArray

def b10Word (i : Fin 67) : Word := ball10Arr.getD i.1 []
def b10Coeff (i : Fin 67) : Five.Four ℤ :=
  ball10CoeffArr.getD i.1 ((0, 0), (0, 0), (0, 0), (0, 0))
def b10Entry (i j : Fin 67) : Option (Nat × Script) :=
  (ball10Mult.getD i.1 #[]).getD j.1 none

def checkB10Mult : Bool :=
  -- 1) b10Coeff matches Five.coeff (b10Word i)
  (List.finRange 67).all (fun i => decide (b10Coeff i = Five.coeff (b10Word i))) &&
  -- 2) every word in ball10Words appears as b10Word i
  ball10Words.all (fun w => (List.finRange 67).any (fun i => decide (b10Word i = w))) &&
  -- 3) first 5 entries are [], [a], [A], [b], [B]
  (decide (b10Word ⟨0, by decide⟩ = []) &&
   decide (b10Word ⟨1, by decide⟩ = [a]) &&
   decide (b10Word ⟨2, by decide⟩ = [A]) &&
   decide (b10Word ⟨3, by decide⟩ = [b]) &&
   decide (b10Word ⟨4, by decide⟩ = [B])) &&
  -- 4) b10Coeff is injective on Fin 67
  (List.finRange 67).all (fun i =>
    (List.finRange 67).all (fun j =>
      decide (i = j) || decide (b10Coeff i ≠ b10Coeff j))) &&
  -- 5) complete 67 x 67 multiplication table and Proof.cert scripts
  (List.finRange 67).all (fun i =>
    (List.finRange 67).all (fun j =>
      let v := stepWord (b10Coeff i) (b10Word j)
      match b10Entry i j with
      | none => !insideScore 20 v
      | some (k, sc) =>
        if hk : k < 67 then
          decide (v = b10Coeff ⟨k, hk⟩) &&
          Proof.cert r s (b10Word i) (b10Word j) (b10Word ⟨k, hk⟩) sc
        else false))

private lemma all_split_f {α : Type*} (p : α → Bool) (l : List α) (n : Nat)
    (h1 : (l.take n).all p = true) (h2 : (l.drop n).all p = true) :
    l.all p = true := by
  rw [← List.take_append_drop n l, List.all_append, h1, h2]
  rfl

private def b10InjRow (i : Fin 67) : Bool :=
  (List.finRange 67).all (fun j => decide (i = j) || decide (b10Coeff i ≠ b10Coeff j))

private def b10MultRow (i : Fin 67) : Bool :=
  (List.finRange 67).all (fun j =>
    let v := stepWord (b10Coeff i) (b10Word j)
    match b10Entry i j with
    | none => !insideScore 20 v
    | some (k, sc) =>
      if hk : k < 67 then
        decide (v = b10Coeff ⟨k, hk⟩) &&
        Proof.cert r s (b10Word i) (b10Word j) (b10Word ⟨k, hk⟩) sc
      else false)

private lemma b10_c1 :
    (List.finRange 67).all (fun i => decide (b10Coeff i = Five.coeff (b10Word i))) = true := by
  decide +kernel

private lemma b10_c2 :
    ball10Words.all (fun w => (List.finRange 67).any (fun i => decide (b10Word i = w))) = true := by
  decide +kernel

private lemma b10_c3 :
    (decide (b10Word ⟨0, by decide⟩ = []) &&
     decide (b10Word ⟨1, by decide⟩ = [a]) &&
     decide (b10Word ⟨2, by decide⟩ = [A]) &&
     decide (b10Word ⟨3, by decide⟩ = [b]) &&
     decide (b10Word ⟨4, by decide⟩ = [B])) = true := by
  decide +kernel

private lemma b10_c4_0 : ((List.finRange 67).take 20).all b10InjRow = true := by decide +kernel
private lemma b10_c4_1 : (((List.finRange 67).drop 20).take 20).all b10InjRow = true := by decide +kernel
private lemma b10_c4_2 : ((List.finRange 67).drop 40).all b10InjRow = true := by decide +kernel

private lemma b10_c4 : (List.finRange 67).all b10InjRow = true := by
  refine all_split_f b10InjRow (List.finRange 67) 20 b10_c4_0 ?_
  exact all_split_f b10InjRow ((List.finRange 67).drop 20) 20 b10_c4_1 b10_c4_2

private lemma b10_c5_0 : ((List.finRange 67).take 3).all b10MultRow = true := by decide +kernel
private lemma b10_c5_1 : (((List.finRange 67).drop 3).take 3).all b10MultRow = true := by decide +kernel
private lemma b10_c5_2 : (((List.finRange 67).drop 6).take 3).all b10MultRow = true := by decide +kernel
private lemma b10_c5_3 : (((List.finRange 67).drop 9).take 3).all b10MultRow = true := by decide +kernel
private lemma b10_c5_4 : (((List.finRange 67).drop 12).take 3).all b10MultRow = true := by decide +kernel
private lemma b10_c5_5 : (((List.finRange 67).drop 15).take 3).all b10MultRow = true := by decide +kernel
private lemma b10_c5_6 : (((List.finRange 67).drop 18).take 3).all b10MultRow = true := by decide +kernel
private lemma b10_c5_7 : (((List.finRange 67).drop 21).take 3).all b10MultRow = true := by decide +kernel
private lemma b10_c5_8 : (((List.finRange 67).drop 24).take 3).all b10MultRow = true := by decide +kernel
private lemma b10_c5_9 : (((List.finRange 67).drop 27).take 3).all b10MultRow = true := by decide +kernel
private lemma b10_c5_10 : (((List.finRange 67).drop 30).take 3).all b10MultRow = true := by decide +kernel
private lemma b10_c5_11 : (((List.finRange 67).drop 33).take 3).all b10MultRow = true := by decide +kernel
private lemma b10_c5_12 : (((List.finRange 67).drop 36).take 3).all b10MultRow = true := by decide +kernel
private lemma b10_c5_13 : (((List.finRange 67).drop 39).take 3).all b10MultRow = true := by decide +kernel
private lemma b10_c5_14 : (((List.finRange 67).drop 42).take 3).all b10MultRow = true := by decide +kernel
private lemma b10_c5_15 : (((List.finRange 67).drop 45).take 3).all b10MultRow = true := by decide +kernel
private lemma b10_c5_16 : (((List.finRange 67).drop 48).take 3).all b10MultRow = true := by decide +kernel
private lemma b10_c5_17 : (((List.finRange 67).drop 51).take 3).all b10MultRow = true := by decide +kernel
private lemma b10_c5_18 : (((List.finRange 67).drop 54).take 3).all b10MultRow = true := by decide +kernel
private lemma b10_c5_19 : (((List.finRange 67).drop 57).take 3).all b10MultRow = true := by decide +kernel
private lemma b10_c5_20 : (((List.finRange 67).drop 60).take 3).all b10MultRow = true := by decide +kernel
private lemma b10_c5_21 : (((List.finRange 67).drop 63).take 2).all b10MultRow = true := by decide +kernel
private lemma b10_c5_22 : ((List.finRange 67).drop 65).all b10MultRow = true := by decide +kernel

private lemma b10_c5 : (List.finRange 67).all b10MultRow = true := by
  refine all_split_f b10MultRow (List.finRange 67) 3 b10_c5_0 ?_
  refine all_split_f b10MultRow ((List.finRange 67).drop 3) 3 b10_c5_1 ?_
  refine all_split_f b10MultRow ((List.finRange 67).drop 6) 3 b10_c5_2 ?_
  refine all_split_f b10MultRow ((List.finRange 67).drop 9) 3 b10_c5_3 ?_
  refine all_split_f b10MultRow ((List.finRange 67).drop 12) 3 b10_c5_4 ?_
  refine all_split_f b10MultRow ((List.finRange 67).drop 15) 3 b10_c5_5 ?_
  refine all_split_f b10MultRow ((List.finRange 67).drop 18) 3 b10_c5_6 ?_
  refine all_split_f b10MultRow ((List.finRange 67).drop 21) 3 b10_c5_7 ?_
  refine all_split_f b10MultRow ((List.finRange 67).drop 24) 3 b10_c5_8 ?_
  refine all_split_f b10MultRow ((List.finRange 67).drop 27) 3 b10_c5_9 ?_
  refine all_split_f b10MultRow ((List.finRange 67).drop 30) 3 b10_c5_10 ?_
  refine all_split_f b10MultRow ((List.finRange 67).drop 33) 3 b10_c5_11 ?_
  refine all_split_f b10MultRow ((List.finRange 67).drop 36) 3 b10_c5_12 ?_
  refine all_split_f b10MultRow ((List.finRange 67).drop 39) 3 b10_c5_13 ?_
  refine all_split_f b10MultRow ((List.finRange 67).drop 42) 3 b10_c5_14 ?_
  refine all_split_f b10MultRow ((List.finRange 67).drop 45) 3 b10_c5_15 ?_
  refine all_split_f b10MultRow ((List.finRange 67).drop 48) 3 b10_c5_16 ?_
  refine all_split_f b10MultRow ((List.finRange 67).drop 51) 3 b10_c5_17 ?_
  refine all_split_f b10MultRow ((List.finRange 67).drop 54) 3 b10_c5_18 ?_
  refine all_split_f b10MultRow ((List.finRange 67).drop 57) 3 b10_c5_19 ?_
  refine all_split_f b10MultRow ((List.finRange 67).drop 60) 3 b10_c5_20 ?_
  exact all_split_f b10MultRow ((List.finRange 67).drop 63) 2 b10_c5_21 b10_c5_22

lemma checkB10Mult_ok : checkB10Mult = true := by
  unfold checkB10Mult
  have hinj : (fun i : Fin 67 => (List.finRange 67).all (fun j =>
      decide (i = j) || decide (b10Coeff i ≠ b10Coeff j))) = b10InjRow := rfl
  have hmult : (fun i : Fin 67 => (List.finRange 67).all (fun j =>
      let v := stepWord (b10Coeff i) (b10Word j)
      match b10Entry i j with
      | none => !insideScore 20 v
      | some (k, sc) =>
        if hk : k < 67 then
          decide (v = b10Coeff ⟨k, hk⟩) &&
          Proof.cert r s (b10Word i) (b10Word j) (b10Word ⟨k, hk⟩) sc
        else false)) = b10MultRow := rfl
  rw [hinj, hmult, b10_c1, b10_c2, b10_c3, b10_c4, b10_c5]
  rfl

section Proofs
open Classical

lemma b10Coeff_eq (i : Fin 67) : b10Coeff i = Five.coeff (b10Word i) := by
  have h := checkB10Mult_ok; unfold checkB10Mult at h; simp only [Bool.and_eq_true] at h
  exact of_decide_eq_true (List.all_eq_true.mp h.1.1.1.1 i (List.mem_finRange i))

lemma exists_fin_of_mem_ball10 {w : Word} (hw : w ∈ ball10Words) :
    ∃ i : Fin 67, b10Word i = w := by
  have h := checkB10Mult_ok; unfold checkB10Mult at h; simp only [Bool.and_eq_true] at h
  obtain ⟨i, _, hi⟩ := List.any_eq_true.mp (List.all_eq_true.mp h.1.1.1.2 w hw)
  exact ⟨i, of_decide_eq_true hi⟩

lemma b10Word_0 : b10Word ⟨0, by decide⟩ = [] := by
  have h := checkB10Mult_ok; unfold checkB10Mult at h; simp only [Bool.and_eq_true] at h
  exact of_decide_eq_true h.1.1.2.1.1.1.1

lemma b10Word_1 : b10Word ⟨1, by decide⟩ = [a] := by
  have h := checkB10Mult_ok; unfold checkB10Mult at h; simp only [Bool.and_eq_true] at h
  exact of_decide_eq_true h.1.1.2.1.1.1.2

lemma b10Word_2 : b10Word ⟨2, by decide⟩ = [A] := by
  have h := checkB10Mult_ok; unfold checkB10Mult at h; simp only [Bool.and_eq_true] at h
  exact of_decide_eq_true h.1.1.2.1.1.2

lemma b10Word_3 : b10Word ⟨3, by decide⟩ = [b] := by
  have h := checkB10Mult_ok; unfold checkB10Mult at h; simp only [Bool.and_eq_true] at h
  exact of_decide_eq_true h.1.1.2.1.2

lemma b10Word_4 : b10Word ⟨4, by decide⟩ = [B] := by
  have h := checkB10Mult_ok; unfold checkB10Mult at h; simp only [Bool.and_eq_true] at h
  exact of_decide_eq_true h.1.1.2.2

lemma b10Coeff_inj : Function.Injective b10Coeff := by
  intro i j hij
  have h := checkB10Mult_ok; unfold checkB10Mult at h; simp only [Bool.and_eq_true] at h
  have hc := List.all_eq_true.mp (List.all_eq_true.mp h.1.2 i (List.mem_finRange i)) j (List.mem_finRange j)
  rcases Bool.or_eq_true_iff.mp hc with h1 | h2
  · exact of_decide_eq_true h1
  · exact absurd hij (of_decide_eq_true h2)

lemma b10_eval_eq (i : Fin 67) : evalSym (b10Coeff i) = ρSym (val r s (b10Word i)) := by
  rw [b10Coeff_eq, ← ρSym_val_eq_eval]

lemma exists_b10_idx {g : Γ} (hF : F (ρSym g) ≤ 10) :
    ∃ i : Fin 67, evalSym (b10Coeff i) = ρSym g := by
  obtain ⟨w, hw, heq⟩ := ball10_complete g hF
  obtain ⟨i, rfl⟩ := exists_fin_of_mem_ball10 hw
  exact ⟨i, (b10_eval_eq i).trans heq.symm⟩

/-- Canonical lift of any matrix in `ρSym(B₁₀)` to `Γ`. -/
def liftB10 (m : Mat) : Γ :=
  if h : ∃ i : Fin 67, evalSym (b10Coeff i) = m then
    val r s (b10Word (Classical.choose h))
  else 1

lemma liftB10_idx (i : Fin 67) : liftB10 (evalSym (b10Coeff i)) = val r s (b10Word i) := by
  have hex : ∃ j : Fin 67, evalSym (b10Coeff j) = evalSym (b10Coeff i) := ⟨i, rfl⟩
  dsimp only [liftB10]
  rw [dif_pos hex]
  have hspec := Classical.choose_spec hex
  have hji : Classical.choose hex = i := b10Coeff_inj (evalSym_inj hspec)
  rw [hji]

lemma liftB10_idM : liftB10 idM = 1 := by
  have h0 : evalSym (b10Coeff ⟨0, by decide⟩) = idM := by
    rw [b10_eval_eq, b10Word_0]; exact ρSym_one
  rw [← h0, liftB10_idx, b10Word_0]; rfl

lemma liftB10_gen (c : L) : liftB10 (ρSym (val r s [c])) = val r s [c] := by
  cases c
  · have h := liftB10_idx ⟨1, by decide⟩
    rw [b10_eval_eq, b10Word_1] at h; exact h
  · have h := liftB10_idx ⟨3, by decide⟩
    rw [b10_eval_eq, b10Word_3] at h; exact h
  · have h := liftB10_idx ⟨2, by decide⟩
    rw [b10_eval_eq, b10Word_2] at h; exact h
  · have h := liftB10_idx ⟨4, by decide⟩
    rw [b10_eval_eq, b10Word_4] at h; exact h

/-- `B₁₀` Triangle Relation Law: `liftB10` is multiplicative on every triple in `B₁₀`. -/
lemma liftB10_mul {g₁ g₂ : Γ}
    (h1 : F (ρSym g₁) ≤ 10) (h2 : F (ρSym g₂) ≤ 10) (h12 : F (ρSym (g₁ * g₂)) ≤ 10) :
    liftB10 (ρSym g₁) * liftB10 (ρSym g₂) = liftB10 (ρSym (g₁ * g₂)) := by
  obtain ⟨i, hi⟩ := exists_b10_idx h1
  obtain ⟨j, hj⟩ := exists_b10_idx h2
  have hsw : evalSym (stepWord (b10Coeff i) (b10Word j)) = ρSym (g₁ * g₂) := by
    rw [stepWord_evalSym, hi, ← b10_eval_eq j, hj, ρSym_mul]
  have hins : insideScore 20 (stepWord (b10Coeff i) (b10Word j)) = true := by
    rw [insideScore_iff, hsw]; push_cast; linarith
  have htable := checkB10Mult_ok
  unfold checkB10Mult at htable
  simp only [Bool.and_eq_true] at htable
  have hc := List.all_eq_true.mp (List.all_eq_true.mp htable.2 i (List.mem_finRange i)) j (List.mem_finRange j)
  cases hent : b10Entry i j with
  | none =>
    simp only [hent, hins, Bool.not_true] at hc
    exact absurd hc (by decide)
  | some ksc =>
    rcases ksc with ⟨k, sc⟩
    simp only [hent] at hc
    split_ifs at hc with hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨hv_eq, hcert⟩
    have hprod := Proof.cert_spec r s hcert
    rw [← hi, ← hj, liftB10_idx, liftB10_idx, hprod, ← hsw, hv_eq, liftB10_idx]

/-- Step from matrix `m₁` to `m₂` lifted via `B₁₀`. -/
def stepM (m₁ m₂ : Mat) : Γ := liftB10 (Character.mul (adj m₁) m₂)

lemma stepM_ρSym (u v : Γ) : stepM (ρSym u) (ρSym v) = liftB10 (ρSym (u⁻¹ * v)) := by
  unfold stepM; rw [ρSym_mul, ρSym_inv]

lemma stepM_self {m : Mat} (hdet : Character.det m = 1) : stepM m m = 1 := by
  have heq : Character.mul (adj m) m = idM := by
    simp only [Character.det] at hdet
    apply same <;> simp only [Character.mul, adj, idM, diag]
    · linear_combination hdet
    · ring
    · ring
    · linear_combination hdet
  unfold stepM; rw [heq]; exact liftB10_idM

lemma stepM_mul {u v w : Γ}
    (h1 : F (ρSym (u⁻¹ * v)) ≤ 10)
    (h2 : F (ρSym (v⁻¹ * w)) ≤ 10)
    (h3 : F (ρSym (u⁻¹ * w)) ≤ 10) :
    stepM (ρSym u) (ρSym v) * stepM (ρSym v) (ρSym w) = stepM (ρSym u) (ρSym w) := by
  rw [stepM_ρSym, stepM_ρSym, stepM_ρSym]
  have hmul : (u⁻¹ * v) * (v⁻¹ * w) = u⁻¹ * w := by group
  have h3' : F (ρSym ((u⁻¹ * v) * (v⁻¹ * w))) ≤ 10 := by rwa [hmul]
  rw [liftB10_mul h1 h2 h3', hmul]

lemma stepM_square {u₁ u₂ u₃ u₄ : Γ}
    (h12 : F (ρSym (u₁⁻¹ * u₂)) ≤ 10)
    (h23 : F (ρSym (u₂⁻¹ * u₃)) ≤ 10)
    (h13 : F (ρSym (u₁⁻¹ * u₃)) ≤ 10)
    (h14 : F (ρSym (u₁⁻¹ * u₄)) ≤ 10)
    (h43 : F (ρSym (u₄⁻¹ * u₃)) ≤ 10) :
    stepM (ρSym u₁) (ρSym u₂) * stepM (ρSym u₂) (ρSym u₃) =
      stepM (ρSym u₁) (ρSym u₄) * stepM (ρSym u₄) (ρSym u₃) := by
  rw [stepM_mul h12 h23 h13, stepM_mul h14 h43 h13]

/-! ## Part 2: 2D Dyadic Lebesgue Grid Lemma on `[0, 1]²` (zero topology imports) -/

/-- Any positive radius function `δ` on `[0, 1]²` admits a dyadic grid `N = 2 ^ k` such that
every grid square `[i/N, (i+1)/N] × [j/N, (j+1)/N]` lies inside the `L∞` ball of radius
`δ(s₀, t₀)` around some `(s₀, t₀) ∈ [0, 1]²`. -/
lemma dyadic_lebesgue_2d (δ : ℝ → ℝ → ℝ)
    (hδ : ∀ s t, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 → 0 < δ s t) :
    ∃ k : ℕ, ∀ i j : ℕ, i < 2 ^ k → j < 2 ^ k →
      ∃ s₀ t₀ : ℝ, 0 ≤ s₀ ∧ s₀ ≤ 1 ∧ 0 ≤ t₀ ∧ t₀ ≤ 1 ∧
        ∀ s t : ℝ,
          (i : ℝ) / (2 ^ k : ℝ) ≤ s → s ≤ ((i + 1 : ℕ) : ℝ) / (2 ^ k : ℝ) →
          (j : ℝ) / (2 ^ k : ℝ) ≤ t → t ≤ ((j + 1 : ℕ) : ℝ) / (2 ^ k : ℝ) →
          |s - s₀| < δ s₀ t₀ ∧ |t - t₀| < δ s₀ t₀ := by
  let Good (k i j : ℕ) : Prop :=
    ∃ s₀ t₀ : ℝ, 0 ≤ s₀ ∧ s₀ ≤ 1 ∧ 0 ≤ t₀ ∧ t₀ ≤ 1 ∧
      ∀ s t : ℝ,
        (i : ℝ) / (2 ^ k : ℝ) ≤ s → s ≤ ((i + 1 : ℕ) : ℝ) / (2 ^ k : ℝ) →
        (j : ℝ) / (2 ^ k : ℝ) ≤ t → t ≤ ((j + 1 : ℕ) : ℝ) / (2 ^ k : ℝ) →
        |s - s₀| < δ s₀ t₀ ∧ |t - t₀| < δ s₀ t₀
  have hGood_sub : ∀ k i j m i' j',
      i * 2 ^ m ≤ i' → i' < (i + 1) * 2 ^ m →
      j * 2 ^ m ≤ j' → j' < (j + 1) * 2 ^ m →
      Good k i j → Good (k + m) i' j' := by
    intro k i j m i' j' hi1 hi2 hj1 hj2 ⟨s₀, t₀, hs0, hs1, ht0, ht1, hcov⟩
    refine ⟨s₀, t₀, hs0, hs1, ht0, ht1, fun s t hsL hsR htL htR => hcov s t ?_ ?_ ?_ ?_⟩
    · have h2m : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
      have h2k : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
      have hi1' : (i : ℝ) * (2 ^ m : ℝ) ≤ (i' : ℝ) := by exact_mod_cast hi1
      have hdiv : (i : ℝ) / (2 ^ k : ℝ) ≤ (i' : ℝ) / (2 ^ (k + m) : ℝ) := by
        rw [pow_add, div_le_div_iff₀ h2k (mul_pos h2k h2m)]
        nlinarith
      linarith
    · have h2m : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
      have h2k : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
      have hi2' : ((i' + 1 : ℕ) : ℝ) ≤ ((i + 1 : ℕ) : ℝ) * (2 ^ m : ℝ) := by
        exact_mod_cast (show i' + 1 ≤ (i + 1) * 2 ^ m by omega)
      have hdiv : ((i' + 1 : ℕ) : ℝ) / (2 ^ (k + m) : ℝ) ≤ ((i + 1 : ℕ) : ℝ) / (2 ^ k : ℝ) := by
        rw [pow_add, div_le_div_iff₀ (mul_pos h2k h2m) h2k]
        nlinarith
      linarith
    · have h2m : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
      have h2k : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
      have hj1' : (j : ℝ) * (2 ^ m : ℝ) ≤ (j' : ℝ) := by exact_mod_cast hj1
      have hdiv : (j : ℝ) / (2 ^ k : ℝ) ≤ (j' : ℝ) / (2 ^ (k + m) : ℝ) := by
        rw [pow_add, div_le_div_iff₀ h2k (mul_pos h2k h2m)]
        nlinarith
      linarith
    · have h2m : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
      have h2k : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
      have hj2' : ((j' + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * (2 ^ m : ℝ) := by
        exact_mod_cast (show j' + 1 ≤ (j + 1) * 2 ^ m by omega)
      have hdiv : ((j' + 1 : ℕ) : ℝ) / (2 ^ (k + m) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / (2 ^ k : ℝ) := by
        rw [pow_add, div_le_div_iff₀ (mul_pos h2k h2m) h2k]
        nlinarith
      linarith
  let Bad (k i j : ℕ) : Prop :=
    i < 2 ^ k ∧ j < 2 ^ k ∧
    ∀ m : ℕ, ∃ i' j' : ℕ,
      i * 2 ^ m ≤ i' ∧ i' < (i + 1) * 2 ^ m ∧
      j * 2 ^ m ≤ j' ∧ j' < (j + 1) * 2 ^ m ∧
      ¬ Good (k + m) i' j'
  by_contra hno
  have hno' : ∀ m : ℕ, ∃ i' j' : ℕ, i' < 2 ^ m ∧ j' < 2 ^ m ∧ ¬ Good m i' j' := by
    intro m
    by_contra hm
    apply hno
    refine ⟨m, fun i j hi hj => ?_⟩
    by_contra hng
    exact hm ⟨i, j, hi, hj, hng⟩
  have hbad0 : Bad 0 0 0 := by
    refine ⟨by norm_num, by norm_num, fun m => ?_⟩
    obtain ⟨i', j', hi', hj', hng⟩ := hno' m
    exact ⟨i', j', by simp, by simpa using hi', by simp, by simpa using hj', by simpa using hng⟩
  have hchild : ∀ k i j, Bad k i j →
      ∃ a b : ℕ, a ≤ 1 ∧ b ≤ 1 ∧ Bad (k + 1) (2 * i + a) (2 * j + b) := by
    intro k i j ⟨hi, hj, hbad⟩
    by_contra hnone
    push Not at hnone
    have hnot : ∀ a b : ℕ, a ≤ 1 → b ≤ 1 →
        ∃ m : ℕ, ∀ i' j' : ℕ,
          (2 * i + a) * 2 ^ m ≤ i' → i' < (2 * i + a + 1) * 2 ^ m →
          (2 * j + b) * 2 ^ m ≤ j' → j' < (2 * j + b + 1) * 2 ^ m →
          Good (k + 1 + m) i' j' := by
      intro a b ha hb
      have hnb := hnone a b ha hb
      have hia : 2 * i + a < 2 ^ (k + 1) := by rw [pow_succ]; omega
      have hjb : 2 * j + b < 2 ^ (k + 1) := by rw [pow_succ]; omega
      dsimp only [Bad] at hnb
      push Not at hnb
      exact hnb hia hjb
    obtain ⟨m00, hm00⟩ := hnot 0 0 (by omega) (by omega)
    obtain ⟨m01, hm01⟩ := hnot 0 1 (by omega) (by omega)
    obtain ⟨m10, hm10⟩ := hnot 1 0 (by omega) (by omega)
    obtain ⟨m11, hm11⟩ := hnot 1 1 (by omega) (by omega)
    let M := max (max m00 m01) (max m10 m11)
    obtain ⟨i', j', hi1, hi2, hj1, hj2, hng⟩ := hbad (M + 1)
    have hpow : 2 ^ (M + 1) = 2 * 2 ^ M := by rw [pow_succ]; ring
    have hcases_i : (2 * i + 0) * 2 ^ M ≤ i' ∧ i' < (2 * i + 0 + 1) * 2 ^ M ∨
                    (2 * i + 1) * 2 ^ M ≤ i' ∧ i' < (2 * i + 1 + 1) * 2 ^ M := by
      by_cases hmid : i' < (2 * i + 1) * 2 ^ M
      · left; exact ⟨by rw [hpow] at hi1; nlinarith, hmid⟩
      · right; exact ⟨by omega, by rw [hpow] at hi2; nlinarith⟩
    have hcases_j : (2 * j + 0) * 2 ^ M ≤ j' ∧ j' < (2 * j + 0 + 1) * 2 ^ M ∨
                    (2 * j + 1) * 2 ^ M ≤ j' ∧ j' < (2 * j + 1 + 1) * 2 ^ M := by
      by_cases hmid : j' < (2 * j + 1) * 2 ^ M
      · left; exact ⟨by rw [hpow] at hj1; nlinarith, hmid⟩
      · right; exact ⟨by omega, by rw [hpow] at hj2; nlinarith⟩
    have hstep (a b m : ℕ) (hm : m ≤ M)
        (hfun : ∀ i'' j'', (2 * i + a) * 2 ^ m ≤ i'' → i'' < (2 * i + a + 1) * 2 ^ m →
          (2 * j + b) * 2 ^ m ≤ j'' → j'' < (2 * j + b + 1) * 2 ^ m → Good (k + 1 + m) i'' j'')
        (hiL : (2 * i + a) * 2 ^ M ≤ i') (hiR : i' < (2 * i + a + 1) * 2 ^ M)
        (hjL : (2 * j + b) * 2 ^ M ≤ j') (hjR : j' < (2 * j + b + 1) * 2 ^ M) :
        Good (k + (M + 1)) i' j' := by
      let d := M - m
      have hMd : m + d = M := Nat.add_sub_cancel' hm
      have h2M : 2 ^ M = 2 ^ m * 2 ^ d := by rw [← pow_add, hMd]
      let i0 := i' / 2 ^ d
      let j0 := j' / 2 ^ d
      have hd_pos : 0 < 2 ^ d := by positivity
      have hi0L : (2 * i + a) * 2 ^ m ≤ i0 := by
        rw [Nat.le_div_iff_mul_le hd_pos, mul_assoc, ← h2M]; exact hiL
      have hi0R : i0 < (2 * i + a + 1) * 2 ^ m := by
        rw [Nat.div_lt_iff_lt_mul hd_pos, mul_assoc, ← h2M]; exact hiR
      have hj0L : (2 * j + b) * 2 ^ m ≤ j0 := by
        rw [Nat.le_div_iff_mul_le hd_pos, mul_assoc, ← h2M]; exact hjL
      have hj0R : j0 < (2 * j + b + 1) * 2 ^ m := by
        rw [Nat.div_lt_iff_lt_mul hd_pos, mul_assoc, ← h2M]; exact hjR
      have hg0 := hfun i0 j0 hi0L hi0R hj0L hj0R
      have hsub := hGood_sub (k + 1 + m) i0 j0 d i' j'
        (Nat.div_mul_le_self i' (2 ^ d))
        (by rw [add_mul, one_mul]; exact Nat.lt_div_mul_add (a := i') hd_pos)
        (Nat.div_mul_le_self j' (2 ^ d))
        (by rw [add_mul, one_mul]; exact Nat.lt_div_mul_add (a := j') hd_pos)
        hg0
      have hidx : k + 1 + m + d = k + (M + 1) := by omega
      rwa [hidx] at hsub
    rcases hcases_i with ⟨hiL, hiR⟩ | ⟨hiL, hiR⟩ <;> rcases hcases_j with ⟨hjL, hjR⟩ | ⟨hjL, hjR⟩
    · exact hng (hstep 0 0 m00 (by omega) hm00 hiL hiR hjL hjR)
    · exact hng (hstep 0 1 m01 (by omega) hm01 hiL hiR hjL hjR)
    · exact hng (hstep 1 0 m10 (by omega) hm10 hiL hiR hjL hjR)
    · exact hng (hstep 1 1 m11 (by omega) hm11 hiL hiR hjL hjR)
  -- Build nested sequence of bad dyadic cells
  let seq : (n : ℕ) → { p : ℕ × ℕ // Bad n p.1 p.2 } := fun n =>
    Nat.recOn (motive := fun n => { p : ℕ × ℕ // Bad n p.1 p.2 }) n ⟨(0, 0), hbad0⟩ fun k prev =>
      let ex := hchild k prev.1.1 prev.1.2 prev.2
      let a := Classical.choose ex
      let ex2 := Classical.choose_spec ex
      let b := Classical.choose ex2
      let hspec := Classical.choose_spec ex2
      ⟨(2 * prev.1.1 + a, 2 * prev.1.2 + b), hspec.2.2⟩
  let ik (k : ℕ) : ℕ := (seq k).1.1
  let jk (k : ℕ) : ℕ := (seq k).1.2
  have hbad_seq : ∀ k, Bad k (ik k) (jk k) := fun k => (seq k).2
  have hstep_seq : ∀ k,
      2 * ik k ≤ ik (k + 1) ∧ ik (k + 1) ≤ 2 * ik k + 1 ∧
      2 * jk k ≤ jk (k + 1) ∧ jk (k + 1) ≤ 2 * jk k + 1 := by
    intro k
    have ex := hchild k (ik k) (jk k) (hbad_seq k)
    let a := Classical.choose ex
    have ex2 := Classical.choose_spec ex
    let b := Classical.choose ex2
    have hspec := Classical.choose_spec ex2
    change 2 * ik k ≤ 2 * ik k + a ∧ 2 * ik k + a ≤ 2 * ik k + 1 ∧
      2 * jk k ≤ 2 * jk k + b ∧ 2 * jk k + b ≤ 2 * jk k + 1
    omega
  let sL (k : ℕ) : ℝ := (ik k : ℝ) / (2 ^ k : ℝ)
  let sR (k : ℕ) : ℝ := ((ik k + 1 : ℕ) : ℝ) / (2 ^ k : ℝ)
  let tL (k : ℕ) : ℝ := (jk k : ℝ) / (2 ^ k : ℝ)
  let tR (k : ℕ) : ℝ := ((jk k + 1 : ℕ) : ℝ) / (2 ^ k : ℝ)
  have hsL_mono : Monotone sL := monotone_nat_of_le_succ fun k => by
    have h1 := (hstep_seq k).1
    have h2k : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
    dsimp only [sL]
    rw [pow_succ, div_le_div_iff₀ h2k (by positivity)]
    have h1r : (2 : ℝ) * (ik k : ℝ) ≤ (ik (k + 1) : ℝ) := by exact_mod_cast h1
    push_cast; nlinarith
  have hsR_anti : Antitone sR := antitone_nat_of_succ_le fun k => by
    have h2 := (hstep_seq k).2.1
    have h2k : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
    dsimp only [sR]
    rw [pow_succ, div_le_div_iff₀ (by positivity) h2k]
    have h2r : ((ik (k + 1) + 1 : ℕ) : ℝ) ≤ 2 * ((ik k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show ik (k + 1) + 1 ≤ 2 * (ik k + 1) by omega)
    push_cast at h2r ⊢; nlinarith
  have htL_mono : Monotone tL := monotone_nat_of_le_succ fun k => by
    have h1 := (hstep_seq k).2.2.1
    have h2k : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
    dsimp only [tL]
    rw [pow_succ, div_le_div_iff₀ h2k (by positivity)]
    have h1r : (2 : ℝ) * (jk k : ℝ) ≤ (jk (k + 1) : ℝ) := by exact_mod_cast h1
    push_cast; nlinarith
  have htR_anti : Antitone tR := antitone_nat_of_succ_le fun k => by
    have h2 := (hstep_seq k).2.2.2
    have h2k : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
    dsimp only [tR]
    rw [pow_succ, div_le_div_iff₀ (by positivity) h2k]
    have h2r : ((jk (k + 1) + 1 : ℕ) : ℝ) ≤ 2 * ((jk k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show jk (k + 1) + 1 ≤ 2 * (jk k + 1) by omega)
    push_cast at h2r ⊢; nlinarith
  have hsLR : ∀ m n, sL m ≤ sR n := by
    intro m n
    let k := max m n
    have h1 : sL m ≤ sL k := hsL_mono (le_max_left m n)
    have h2 : sR k ≤ sR n := hsR_anti (le_max_right m n)
    have h3 : sL k ≤ sR k := by
      dsimp only [sL, sR]
      exact div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)
    linarith
  have htLR : ∀ m n, tL m ≤ tR n := by
    intro m n
    let k := max m n
    have h1 : tL m ≤ tL k := htL_mono (le_max_left m n)
    have h2 : tR k ≤ tR n := htR_anti (le_max_right m n)
    have h3 : tL k ≤ tR k := by
      dsimp only [tL, tR]
      exact div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)
    linarith
  let s₀ := ⨆ k, sL k
  let t₀ := ⨆ k, tL k
  have hs_bdd : BddAbove (Set.range sL) := ⟨sR 0, by rintro _ ⟨m, rfl⟩; exact hsLR m 0⟩
  have ht_bdd : BddAbove (Set.range tL) := ⟨tR 0, by rintro _ ⟨m, rfl⟩; exact htLR m 0⟩
  have hs_in : ∀ k, sL k ≤ s₀ ∧ s₀ ≤ sR k := fun k =>
    ⟨le_ciSup hs_bdd k, ciSup_le fun m => hsLR m k⟩
  have ht_in : ∀ k, tL k ≤ t₀ ∧ t₀ ≤ tR k := fun k =>
    ⟨le_ciSup ht_bdd k, ciSup_le fun m => htLR m k⟩
  have hs0_0 : 0 ≤ s₀ := le_trans (by dsimp [sL]; positivity) (hs_in 0).1
  have hs0_1 : s₀ ≤ 1 := le_trans (hs_in 0).2 (by
    dsimp [sR]; have h0 := (hbad_seq 0).1; simp at h0; simp [h0])
  have ht0_0 : 0 ≤ t₀ := le_trans (by dsimp [tL]; positivity) (ht_in 0).1
  have ht0_1 : t₀ ≤ 1 := le_trans (ht_in 0).2 (by
    dsimp [tR]; have h0 := (hbad_seq 0).2.1; simp at h0; simp [h0])
  have hpos := hδ s₀ t₀ hs0_0 hs0_1 ht0_0 ht0_1
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ s₀ t₀)
  have hpow_gt : (K : ℝ) < (2 ^ K : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
  have hstep_lt : 1 / (2 ^ K : ℝ) < δ s₀ t₀ := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 / δ s₀ t₀ < (2 ^ K : ℝ) := lt_trans hK hpow_gt
    rw [div_lt_iff₀ hpos] at h1
    linarith
  have hgoodK : Good K (ik K) (jk K) := by
    refine ⟨s₀, t₀, hs0_0, hs0_1, ht0_0, ht0_1, fun s t hs1 hs2 ht1 ht2 => ?_⟩
    have hsi := hs_in K
    have hti := ht_in K
    have hsd : sR K - sL K = 1 / (2 ^ K : ℝ) := by
      dsimp only [sR, sL]; push_cast; ring
    have htd : tR K - tL K = 1 / (2 ^ K : ℝ) := by
      dsimp only [tR, tL]; push_cast; ring
    constructor
    · rw [abs_lt]; constructor <;> linarith
    · rw [abs_lt]; constructor <;> linarith
  obtain ⟨i', j', hi1, hi2, hj1, hj2, hng⟩ := (hbad_seq K).2.2 0
  simp only [pow_zero, mul_one, add_zero] at hi1 hi2 hj1 hj2 hng
  have hi_eq : i' = ik K := by omega
  have hj_eq : j' = jk K := by omega
  rw [hi_eq, hj_eq] at hng
  exact hng hgoodK

/-! ## Part 3: Global minimizers in `ℍ³`, active cliques, and upper semicontinuity -/

/-- Bilinear interpolation in `ℝ⁴` from `Φ idM = (1, 0, 0, 0)` to the segment `[P, Q]`. -/
def interpH (P Q : HVec) (s t : ℝ) : HVec :=
  let U : HVec := ((1 - s) * P.1 + s * Q.1, (1 - s) * P.2.1 + s * Q.2.1,
                   (1 - s) * P.2.2.1 + s * Q.2.2.1, (1 - s) * P.2.2.2 + s * Q.2.2.2)
  ((1 - t) + t * U.1, t * U.2.1, t * U.2.2.1, t * U.2.2.2)

/-- Radial segment from `Φ idM` to `Φ m`. -/
def segH (m : Mat) (t : ℝ) : HVec :=
  let P := Φ m
  ((1 - t) + t * P.1, t * P.2.1, t * P.2.2.1, t * P.2.2.2)

lemma interpH_s0 (P Q : HVec) (t : ℝ) :
    interpH P Q 0 t = ((1 - t) + t * P.1, t * P.2.1, t * P.2.2.1, t * P.2.2.2) := by
  simp [interpH]

lemma interpH_s1 (P Q : HVec) (t : ℝ) :
    interpH P Q 1 t = ((1 - t) + t * Q.1, t * Q.2.1, t * Q.2.2.1, t * Q.2.2.2) := by
  simp [interpH]

lemma interpH_t0 (P Q : HVec) (s : ℝ) :
    interpH P Q s 0 = Φ idM := by
  rw [Φ_idM]; simp [interpH]

lemma interpH_t1 (P Q : HVec) (s : ℝ) :
    interpH P Q s 1 =
      ((1 - s) * P.1 + s * Q.1, (1 - s) * P.2.1 + s * Q.2.1,
       (1 - s) * P.2.2.1 + s * Q.2.2.1, (1 - s) * P.2.2.2 + s * Q.2.2.2) := by
  simp [interpH]

lemma interpH_lorentz_ge_one {P Q : HVec}
    (hp0 : 0 < P.1) (hp1 : lorentz P P = 1)
    (hq0 : 0 < Q.1) (hq1 : lorentz Q Q = 1)
    {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 ≤ lorentz (interpH P Q s t) (interpH P Q s t) ∧
    1 ≤ (interpH P Q s t).1 ∧
    (interpH P Q s t).1 ≤ max P.1 Q.1 := by
  have hp_ge : 1 ≤ P.1 := by
    rcases P with ⟨x0, x1, x2, x3⟩; simp only [lorentz] at hp1; nlinarith
  have hq_ge : 1 ≤ Q.1 := by
    rcases Q with ⟨x0, x1, x2, x3⟩; simp only [lorentz] at hq1; nlinarith
  have hpq : 1 ≤ lorentz P Q := by
    have := lorentz_ge_mul hp0.le hq0.le zero_le_one zero_le_one (by linarith) (by linarith)
    linarith
  let U : HVec := ((1 - s) * P.1 + s * Q.1, (1 - s) * P.2.1 + s * Q.2.1,
                   (1 - s) * P.2.2.1 + s * Q.2.2.1, (1 - s) * P.2.2.2 + s * Q.2.2.2)
  have hUU : 1 ≤ lorentz U U := by
    have hexp : lorentz U U =
        (1 - s) ^ 2 * lorentz P P + 2 * s * (1 - s) * lorentz P Q + s ^ 2 * lorentz Q Q := by
      dsimp only [U, lorentz]; ring
    rw [hexp, hp1, hq1]
    have hprod : 0 ≤ s * (1 - s) := mul_nonneg hs0 (by linarith)
    nlinarith
  have hU1_ge : 1 ≤ U.1 := by dsimp [U]; nlinarith
  have hU1_le : U.1 ≤ max P.1 Q.1 := by
    dsimp [U]
    have h1 := le_max_left P.1 Q.1
    have h2 := le_max_right P.1 Q.1
    nlinarith
  have hXX : 1 ≤ lorentz (interpH P Q s t) (interpH P Q s t) := by
    have hexp : lorentz (interpH P Q s t) (interpH P Q s t) =
        (1 - t) ^ 2 + 2 * t * (1 - t) * U.1 + t ^ 2 * lorentz U U := by
      dsimp only [interpH, U, lorentz]; ring
    rw [hexp]
    have hprod : 0 ≤ t * (1 - t) := mul_nonneg ht0 (by linarith)
    nlinarith [sq_nonneg t]
  have hX1_ge : 1 ≤ (interpH P Q s t).1 := by
    dsimp [interpH]; change 1 ≤ (1 - t) + t * U.1; nlinarith
  have hX1_le : (interpH P Q s t).1 ≤ max P.1 Q.1 := by
    dsimp [interpH]; change (1 - t) + t * U.1 ≤ max P.1 Q.1
    have hmax1 : 1 ≤ max P.1 Q.1 := le_trans hp_ge (le_max_left P.1 Q.1)
    nlinarith
  exact ⟨hXX, hX1_ge, hX1_le⟩

/-- Predicate: `m` is a global minimizer of `lorentz X (Φ ·)` over `Set.range ρSym`. -/
def IsMinMat (X : HVec) (m : Mat) : Prop :=
  (∃ g : Γ, ρSym g = m) ∧ ∀ g : Γ, lorentz X (Φ m) ≤ lorentz X (Φ (ρSym g))

/-- Every timelike future-pointing `X` (`0 < X.1`, `1 ≤ lorentz X X`) admits a global minimizer. -/
lemma exists_minMat {X : HVec} (hx0 : 0 < X.1) (hx1 : 1 ≤ lorentz X X) :
    ∃ m : Mat, IsMinMat X m := by
  let rX := Real.sqrt (lorentz X X)
  have hrX_pos : 0 < rX := Real.sqrt_pos.mpr (by linarith)
  have hrX_ge : 1 ≤ rX := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx1
  let Xn : HVec := (X.1 / rX, X.2.1 / rX, X.2.2.1 / rX, X.2.2.2 / rX)
  have hXn0 : 0 < Xn.1 := div_pos hx0 hrX_pos
  have hXn1 : lorentz Xn Xn = 1 := by
    have heq : lorentz Xn Xn = lorentz X X / rX ^ 2 := by simp only [Xn, lorentz]; ring
    rw [heq, Real.sq_sqrt (by linarith), div_self (by linarith)]
  have hlor_scale (V : HVec) : lorentz Xn V = lorentz X V / rX := by
    simp only [Xn, lorentz]; ring
  let M : ℝ := 4 * X.1 ^ 2 - 2
  have hfin := finite_sublevel M
  let S : Finset (Five.Four ℤ) :=
    hfin.toFinset.filter (fun v => ∃ g : Γ, ρSym g = evalSym v)
  have h1mem : Five.coeff [] ∈ S := by
    rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    refine ⟨?_, ⟨1, by rw [← ρSym_val_eq_eval []]; rfl⟩⟩
    change F (evalSym (Five.coeff [])) ≤ M
    rw [← ρSym_val_eq_eval []]; change F (ρSym 1) ≤ M
    rw [ρSym_one]
    have hF1 : F idM = 2 := by simp [F, Boundary.sq, idM, diag]; norm_num
    have hx_ge : 1 ≤ X.1 ^ 2 := by
      rcases X with ⟨x0, x1, x2, x3⟩; simp only [lorentz] at hx1; nlinarith
    dsimp [M]; linarith
  obtain ⟨v0, hv0, hmin⟩ := Finset.exists_min_image S (fun v => lorentz X (Φ (evalSym v))) ⟨_, h1mem⟩
  obtain ⟨g0, hg0⟩ := (Finset.mem_filter.mp hv0).2
  refine ⟨evalSym v0, ⟨g0, hg0⟩, fun g => ?_⟩
  by_cases hle : lorentz X (Φ (ρSym g)) ≤ X.1
  · have hle_n : lorentz Xn (Φ (ρSym g)) ≤ Xn.1 := by
      rw [hlor_scale]; exact div_le_div_of_nonneg_right hle hrX_pos.le
    have hFg : F (ρSym g) ≤ 4 * Xn.1 ^ 2 - 2 := F_le_of_bisector hXn0 hXn1 (ρSym_det g) hle_n
    have hXn_le : Xn.1 ≤ X.1 := div_le_self hx0.le hrX_ge
    have hFgM : F (ρSym g) ≤ M := by dsimp [M]; nlinarith
    obtain ⟨wg, hwg⟩ := Five.represented g
    have hmem : Five.coeff wg ∈ S := by
      rw [Finset.mem_filter, Set.Finite.mem_toFinset]
      refine ⟨?_, ⟨g, by rw [← hwg, ρSym_val_eq_eval]⟩⟩
      change F (evalSym (Five.coeff wg)) ≤ M
      rwa [← ρSym_val_eq_eval, hwg]
    have := hmin (Five.coeff wg) hmem
    rwa [← ρSym_val_eq_eval, hwg] at this
  · have hle0 : lorentz X (Φ (evalSym v0)) ≤ X.1 := by
      have := hmin (Five.coeff []) h1mem
      rw [← ρSym_val_eq_eval []] at this
      change lorentz X (Φ (evalSym v0)) ≤ lorentz X (Φ (ρSym 1)) at this
      rwa [ρSym_one, lorentz_Φ_idM] at this
    linarith

/-- Canonical choice of global minimizer matrix at `X`. -/
def minMat (X : HVec) : Mat :=
  if h : ∃ m : Mat, IsMinMat X m then Classical.choose h else idM

lemma minMat_spec {X : HVec} (hx0 : 0 < X.1) (hx1 : 1 ≤ lorentz X X) :
    IsMinMat X (minMat X) := by
  have hex := exists_minMat hx0 hx1
  dsimp only [minMat]
  rw [dif_pos hex]
  exact Classical.choose_spec hex

/-- At `X = Φ (ρSym g)`, the unique global minimizer is `ρSym g`. -/
lemma minMat_Φ (g : Γ) : minMat (Φ (ρSym g)) = ρSym g := by
  have hx0 : 0 < (Φ (ρSym g)).1 := by dsimp [Φ]; linarith [two_le_F_ρSym g]
  have hx1 : 1 ≤ lorentz (Φ (ρSym g)) (Φ (ρSym g)) := (lorentz_self_Φ _ (ρSym_det g)).ge
  obtain ⟨⟨u, hu⟩, hmin⟩ := minMat_spec hx0 hx1
  have hle := hmin g
  rw [← hu, lorentz_Φ, lorentz_self_Φ _ (ρSym_det g)] at hle
  have hF : F (ρSym (g⁻¹ * u)) ≤ 2 := by
    have hsym : F (ρSym (g⁻¹ * u)) = F (ρSym (u⁻¹ * g)) := by
      rw [show g⁻¹ * u = (u⁻¹ * g)⁻¹ by group, ρSym_inv, F_adj]
    rw [hsym, ρSym_mul, ρSym_inv]; linarith
  have hF2 : F (ρSym (g⁻¹ * u)) = 2 := le_antisymm hF (two_le_F_ρSym _)
  have hid : ρSym (g⁻¹ * u) = idM := (F_ρSym_eq_two_iff _).mp hF2
  rw [← hu]
  calc ρSym u = ρSym (g * (g⁻¹ * u)) := by rw [mul_inv_cancel_left]
    _ = Character.mul (ρSym g) (ρSym (g⁻¹ * u)) := ρSym_mul ..
    _ = Character.mul (ρSym g) idM := by rw [hid]
    _ = ρSym g := by apply same <;> simp [idM, diag, Character.mul]

lemma minMat_Φ_idM : minMat (Φ idM) = idM := by
  rw [← ρSym_one, minMat_Φ, ρSym_one]

/-- Clique property: any two global minimizers at the same `X` differ by an element of `B₁₀`. -/
lemma isMinMat_clique {X : HVec} (hx0 : 0 < X.1) (hx1 : 1 ≤ lorentz X X)
    {u v : Γ} (hu : IsMinMat X (ρSym u)) (hv : IsMinMat X (ρSym v)) :
    F (ρSym (u⁻¹ * v)) ≤ 10 := by
  let rX := Real.sqrt (lorentz X X)
  have hrX_pos : 0 < rX := Real.sqrt_pos.mpr (by linarith)
  let Xn : HVec := (X.1 / rX, X.2.1 / rX, X.2.2.1 / rX, X.2.2.2 / rX)
  have hXn0 : 0 < Xn.1 := div_pos hx0 hrX_pos
  have hXn1 : lorentz Xn Xn = 1 := by
    have heq : lorentz Xn Xn = lorentz X X / rX ^ 2 := by simp only [Xn, lorentz]; ring
    rw [heq, Real.sq_sqrt (by linarith), div_self (by linarith)]
  have hlor_scale (V : HVec) : lorentz Xn V = lorentz X V / rX := by
    simp only [Xn, lorentz]; ring
  let X' := actH (ρSym u⁻¹) Xn
  have hX'1 : lorentz X' X' = 1 := by
    dsimp [X']; rw [lorentz_actH _ (ρSym_det _), hXn1]
  have hX'0 : 0 < X'.1 := by
    have hpos := lorentz_ge_mul hXn0.le (by dsimp [Φ]; linarith [two_le_F_ρSym u] : 0 ≤ (Φ (ρSym u)).1)
      zero_le_one zero_le_one (by linarith) (by rw [lorentz_self_Φ _ (ρSym_det u)]; norm_num)
    have heq : X'.1 = lorentz Xn (Φ (ρSym u)) := by
      rw [← lorentz_Φ_idM X', show X' = actH (ρSym u⁻¹) Xn from rfl, ρSym_inv,
        lorentz_actH_adj (ρSym u) (ρSym_det u)]
      congr 2; apply same <;> simp [idM, diag, Character.mul]
    linarith
  have hD : ∀ w ∈ W22, X'.1 ≤ lorentz X' (Φ (ρSym (val r s w))) := by
    intro w _
    rw [← lorentz_Φ_idM X', show X' = actH (ρSym u⁻¹) Xn from rfl, ρSym_inv,
      lorentz_actH_adj (ρSym u) (ρSym_det u), lorentz_actH_adj (ρSym u) (ρSym_det u)]
    have h1 : Character.mul (ρSym u) idM = ρSym u := by
      apply same <;> simp [idM, diag, Character.mul]
    rw [h1, ← ρSym_mul, hlor_scale, hlor_scale]
    exact div_le_div_of_nonneg_right (hu.2 (u * val r s w)) hrX_pos.le
  have hrad : X'.1 ^ 2 < 10000 / 3439 := dirichlet_radius hX'0 hX'1 hD
  have hbis : lorentz X' (Φ (ρSym (u⁻¹ * v))) ≤ X'.1 := by
    rw [← lorentz_Φ_idM X', show X' = actH (ρSym u⁻¹) Xn from rfl, ρSym_inv,
      lorentz_actH_adj (ρSym u) (ρSym_det u), lorentz_actH_adj (ρSym u) (ρSym_det u)]
    have h1 : Character.mul (ρSym u) idM = ρSym u := by
      apply same <;> simp [idM, diag, Character.mul]
    rw [h1, ← ρSym_mul, mul_inv_cancel_left, hlor_scale, hlor_scale]
    exact div_le_div_of_nonneg_right (hv.2 u) hrX_pos.le
  have hF := F_le_of_bisector hX'0 hX'1 (ρSym_det (u⁻¹ * v)) hbis
  linarith

private lemma interpH_bilin_lip (a b c s t s₀ t₀ : ℝ)
    (hsL : 0 ≤ s) (hsR : s ≤ 1) (ht0 : 0 ≤ t₀) (ht1 : t₀ ≤ 1) :
    |((1 - t) * c + t * ((1 - s) * a + s * b)) - ((1 - t₀) * c + t₀ * ((1 - s₀) * a + s₀ * b))| ≤
      (|a| + |b| + |c|) * (|t - t₀| + |s - s₀|) := by
  have hid : ((1 - t) * c + t * ((1 - s) * a + s * b)) -
      ((1 - t₀) * c + t₀ * ((1 - s₀) * a + s₀ * b)) =
      (t - t₀) * ((1 - s) * a + s * b - c) + t₀ * (s - s₀) * (b - a) := by ring
  rw [hid]
  have h1 : |(t - t₀) * ((1 - s) * a + s * b - c)| ≤ |t - t₀| * (|a| + |b| + |c|) := by
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have ha : |(1 - s) * a| ≤ |a| := by
      rw [abs_mul, abs_of_nonneg (by linarith)]; nlinarith [abs_nonneg a]
    have hb : |s * b| ≤ |b| := by
      rw [abs_mul, abs_of_nonneg hsL]; nlinarith [abs_nonneg b]
    calc |(1 - s) * a + s * b - c|
        ≤ |(1 - s) * a + s * b| + |c| := abs_sub _ _
      _ ≤ |(1 - s) * a| + |s * b| + |c| := by linarith [abs_add_le ((1 - s) * a) (s * b)]
      _ ≤ |a| + |b| + |c| := by linarith
  have h2 : |t₀ * (s - s₀) * (b - a)| ≤ |s - s₀| * (|a| + |b| + |c|) := by
    rw [abs_mul, abs_mul, abs_of_nonneg ht0]
    have hba : |b - a| ≤ |a| + |b| + |c| := by
      calc |b - a| ≤ |b| + |a| := abs_sub _ _
        _ ≤ |a| + |b| + |c| := by linarith [abs_nonneg c]
    have hts : t₀ * |s - s₀| ≤ |s - s₀| := by nlinarith [abs_nonneg (s - s₀)]
    nlinarith [abs_nonneg (b - a), abs_nonneg (s - s₀)]
  calc |(t - t₀) * ((1 - s) * a + s * b - c) + t₀ * (s - s₀) * (b - a)|
      ≤ |(t - t₀) * ((1 - s) * a + s * b - c)| + |t₀ * (s - s₀) * (b - a)| := abs_add_le _ _
    _ ≤ |t - t₀| * (|a| + |b| + |c|) + |s - s₀| * (|a| + |b| + |c|) := add_le_add h1 h2
    _ = (|a| + |b| + |c|) * (|t - t₀| + |s - s₀|) := by ring

private lemma interpH_coord_lip (P Q : HVec) (s t s₀ t₀ d : ℝ)
    (hsL : 0 ≤ s) (hsR : s ≤ 1) (ht0 : 0 ≤ t₀) (ht1 : t₀ ≤ 1)
    (hds : |s - s₀| ≤ d) (hdt : |t - t₀| ≤ d) :
    let CP := |P.1| + |P.2.1| + |P.2.2.1| + |P.2.2.2| + |Q.1| + |Q.2.1| + |Q.2.2.1| + |Q.2.2.2| + 1
    let X0 := interpH P Q s₀ t₀
    |(interpH P Q s t).1 - X0.1| ≤ 2 * CP * d ∧
    |(interpH P Q s t).2.1 - X0.2.1| ≤ 2 * CP * d ∧
    |(interpH P Q s t).2.2.1 - X0.2.2.1| ≤ 2 * CP * d ∧
    |(interpH P Q s t).2.2.2 - X0.2.2.2| ≤ 2 * CP * d := by
  intro CP X0
  have hCP : 0 ≤ CP := by dsimp [CP]; positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := interpH_bilin_lip P.1 Q.1 1 s t s₀ t₀ hsL hsR ht0 ht1
    simp only [mul_one, abs_one] at h
    have hle : |P.1| + |Q.1| + 1 ≤ CP := by dsimp [CP]; linarith [abs_nonneg P.2.1, abs_nonneg P.2.2.1, abs_nonneg P.2.2.2, abs_nonneg Q.2.1, abs_nonneg Q.2.2.1, abs_nonneg Q.2.2.2]
    dsimp only [interpH, X0]; nlinarith [abs_nonneg (s - s₀), abs_nonneg (t - t₀)]
  · have h := interpH_bilin_lip P.2.1 Q.2.1 0 s t s₀ t₀ hsL hsR ht0 ht1
    simp only [mul_zero, zero_add, abs_zero, add_zero] at h
    have hle : |P.2.1| + |Q.2.1| ≤ CP := by dsimp [CP]; linarith [abs_nonneg P.1, abs_nonneg P.2.2.1, abs_nonneg P.2.2.2, abs_nonneg Q.1, abs_nonneg Q.2.2.1, abs_nonneg Q.2.2.2]
    dsimp only [interpH, X0]; nlinarith [abs_nonneg (s - s₀), abs_nonneg (t - t₀)]
  · have h := interpH_bilin_lip P.2.2.1 Q.2.2.1 0 s t s₀ t₀ hsL hsR ht0 ht1
    simp only [mul_zero, zero_add, abs_zero, add_zero] at h
    have hle : |P.2.2.1| + |Q.2.2.1| ≤ CP := by dsimp [CP]; linarith [abs_nonneg P.1, abs_nonneg P.2.1, abs_nonneg P.2.2.2, abs_nonneg Q.1, abs_nonneg Q.2.1, abs_nonneg Q.2.2.2]
    dsimp only [interpH, X0]; nlinarith [abs_nonneg (s - s₀), abs_nonneg (t - t₀)]
  · have h := interpH_bilin_lip P.2.2.2 Q.2.2.2 0 s t s₀ t₀ hsL hsR ht0 ht1
    simp only [mul_zero, zero_add, abs_zero, add_zero] at h
    have hle : |P.2.2.2| + |Q.2.2.2| ≤ CP := by dsimp [CP]; linarith [abs_nonneg P.1, abs_nonneg P.2.1, abs_nonneg P.2.2.1, abs_nonneg Q.1, abs_nonneg Q.2.1, abs_nonneg Q.2.2.1]
    dsimp only [interpH, X0]; nlinarith [abs_nonneg (s - s₀), abs_nonneg (t - t₀)]

private lemma minMat_in_sublevel (P Q : HVec)
    (hp0 : 0 < P.1) (hp1 : lorentz P P = 1)
    (hq0 : 0 < Q.1) (hq1 : lorentz Q Q = 1)
    {s t : ℝ} (hsL : 0 ≤ s) (hsR : s ≤ 1) (htL : 0 ≤ t) (htR : t ≤ 1)
    {m : Mat} (hm : IsMinMat (interpH P Q s t) m) :
    ∃ v ∈ (finite_sublevel (4 * (max P.1 Q.1) ^ 2 - 2)).toFinset.filter
        (fun v => ∃ g : Γ, ρSym g = evalSym v), evalSym v = m := by
  obtain ⟨⟨g, hg⟩, hmin⟩ := hm
  obtain ⟨hXX, hX1_ge, hX1_le⟩ := interpH_lorentz_ge_one hp0 hp1 hq0 hq1 hsL hsR htL htR
  let X := interpH P Q s t
  let rX := Real.sqrt (lorentz X X)
  have hrX_pos : 0 < rX := Real.sqrt_pos.mpr (by linarith)
  have hrX_ge : 1 ≤ rX := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hXX
  let Xn : HVec := (X.1 / rX, X.2.1 / rX, X.2.2.1 / rX, X.2.2.2 / rX)
  have hXn0 : 0 < Xn.1 := div_pos (by linarith) hrX_pos
  have hXn1 : lorentz Xn Xn = 1 := by
    have heq : lorentz Xn Xn = lorentz X X / rX ^ 2 := by simp only [Xn, lorentz]; ring
    rw [heq, Real.sq_sqrt (by linarith), div_self (by linarith)]
  have hle1 : lorentz X (Φ (ρSym g)) ≤ X.1 := by
    have := hmin 1
    rw [← hg, ρSym_one, lorentz_Φ_idM] at this
    exact this
  have hle_n : lorentz Xn (Φ (ρSym g)) ≤ Xn.1 := by
    have hsc : lorentz Xn (Φ (ρSym g)) = lorentz X (Φ (ρSym g)) / rX := by
      simp only [Xn, lorentz]; ring
    rw [hsc]; exact div_le_div_of_nonneg_right hle1 hrX_pos.le
  have hFg : F (ρSym g) ≤ 4 * Xn.1 ^ 2 - 2 := F_le_of_bisector hXn0 hXn1 (ρSym_det g) hle_n
  have hXn_le : Xn.1 ≤ max P.1 Q.1 := le_trans (div_le_self (by linarith) hrX_ge) hX1_le
  have hFgM : F (ρSym g) ≤ 4 * (max P.1 Q.1) ^ 2 - 2 := by nlinarith
  obtain ⟨wg, hwg⟩ := Five.represented g
  refine ⟨Five.coeff wg, ?_, by rw [← ρSym_val_eq_eval, hwg, hg]⟩
  rw [Finset.mem_filter, Set.Finite.mem_toFinset]
  refine ⟨?_, ⟨g, by rw [← hwg, ρSym_val_eq_eval]⟩⟩
  change F (evalSym (Five.coeff wg)) ≤ 4 * (max P.1 Q.1) ^ 2 - 2
  rwa [← ρSym_val_eq_eval, hwg]

/-- Upper semicontinuity of `IsMinMat` on `[0, 1]²`: around every `(s₀, t₀) ∈ [0, 1]²`,
there is `δ > 0` such that any global minimizer at `(s, t)` with `|s - s₀|, |t - t₀| < δ`
is ALREADY a global minimizer at `(s₀, t₀)`. -/
lemma minMat_usc (P Q : HVec)
    (hp0 : 0 < P.1) (hp1 : lorentz P P = 1)
    (hq0 : 0 < Q.1) (hq1 : lorentz Q Q = 1)
    (s₀ t₀ : ℝ) (hs0 : 0 ≤ s₀) (hs1 : s₀ ≤ 1) (ht0 : 0 ≤ t₀) (ht1 : t₀ ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
        |s - s₀| < δ → |t - t₀| < δ →
        IsMinMat (interpH P Q s₀ t₀) (minMat (interpH P Q s t)) := by
  let R := max P.1 Q.1
  let M : ℝ := 4 * R ^ 2 - 2
  have hfin := finite_sublevel M
  let S : Finset (Five.Four ℤ) :=
    hfin.toFinset.filter (fun v => ∃ g : Γ, ρSym g = evalSym v)
  have hS_contains : ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
      ∀ m : Mat, IsMinMat (interpH P Q s t) m → ∃ v ∈ S, evalSym v = m :=
    fun s t hsL hsR htL htR m hm => minMat_in_sublevel P Q hp0 hp1 hq0 hq1 hsL hsR htL htR hm
  -- Let X0 = interpH P Q s₀ t₀ and m0 = minMat X0
  let X0 := interpH P Q s₀ t₀
  obtain ⟨hX0_lor, hX0_ge, _⟩ := interpH_lorentz_ge_one hp0 hp1 hq0 hq1 hs0 hs1 ht0 ht1
  have hm0 : IsMinMat X0 (minMat X0) := minMat_spec (by linarith) hX0_lor
  let val0 := lorentz X0 (Φ (minMat X0))
  -- Strict gap ε > 0 on S \ Act(X0)
  let NonAct := S.filter (fun v => val0 < lorentz X0 (Φ (evalSym v)))
  have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ∀ v ∈ NonAct, val0 + ε ≤ lorentz X0 (Φ (evalSym v)) := by
    by_cases hne : NonAct.Nonempty
    · obtain ⟨v1, hv1, hv1_min⟩ :=
        Finset.exists_min_image NonAct (fun v => lorentz X0 (Φ (evalSym v)) - val0) hne
      have hgt : val0 < lorentz X0 (Φ (evalSym v1)) := (Finset.mem_filter.mp hv1).2
      refine ⟨lorentz X0 (Φ (evalSym v1)) - val0, by linarith, fun v hv => ?_⟩
      linarith [hv1_min v hv]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, one_pos, fun v hv => by simp [hne] at hv⟩
  obtain ⟨ε, hε_pos, hε⟩ := hex_eps
  let CP : ℝ := |P.1| + |P.2.1| + |P.2.2.1| + |P.2.2.2| + |Q.1| + |Q.2.1| + |Q.2.2.1| + |Q.2.2.2| + 1
  have hcoord_lip (s t : ℝ) (hsL : 0 ≤ s) (hsR : s ≤ 1) (_ : 0 ≤ t) (_ : t ≤ 1)
      (d : ℝ) (hds : |s - s₀| ≤ d) (hdt : |t - t₀| ≤ d) :
      |(interpH P Q s t).1 - X0.1| ≤ 2 * CP * d ∧
      |(interpH P Q s t).2.1 - X0.2.1| ≤ 2 * CP * d ∧
      |(interpH P Q s t).2.2.1 - X0.2.2.1| ≤ 2 * CP * d ∧
      |(interpH P Q s t).2.2.2 - X0.2.2.2| ≤ 2 * CP * d :=
    interpH_coord_lip P Q s t s₀ t₀ d hsL hsR ht0 ht1 hds hdt
  let vNorm (V : HVec) : ℝ := |V.1| + |V.2.1| + |V.2.2.1| + |V.2.2.2|
  have hSne : S.Nonempty := by
    obtain ⟨v, hv, _⟩ := hS_contains s₀ t₀ hs0 hs1 ht0 ht1 (minMat X0) hm0
    exact ⟨v, hv⟩
  let Bv : ℝ := 1 + S.sup' hSne (fun v => vNorm (Φ (evalSym v)))
  have hBv_ge : ∀ v ∈ S, vNorm (Φ (evalSym v)) ≤ Bv := fun v hv => by
    have := Finset.le_sup' (f := fun v => vNorm (Φ (evalSym v))) hv
    dsimp [Bv]; linarith
  have hBv_pos : 0 < Bv := by
    obtain ⟨v, hv, _⟩ := hS_contains s₀ t₀ hs0 hs1 ht0 ht1 (minMat X0) hm0
    have hnn : 0 ≤ vNorm (Φ (evalSym v)) := by dsimp [vNorm]; positivity
    have hle := Finset.le_sup' (f := fun v => vNorm (Φ (evalSym v))) hv
    dsimp [Bv]; linarith
  let L : ℝ := 2 * CP * Bv
  have hL_pos : 0 < L := mul_pos (mul_pos two_pos (by dsimp [CP]; positivity)) hBv_pos
  have hlor_lip : ∀ v ∈ S, ∀ s t, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
      ∀ d, |s - s₀| ≤ d → |t - t₀| ≤ d →
      |lorentz (interpH P Q s t) (Φ (evalSym v)) - lorentz X0 (Φ (evalSym v))| ≤ L * d := by
    intro v hv s t hsL hsR htL htR d hds hdt
    obtain ⟨c0, c1, c2, c3⟩ := hcoord_lip s t hsL hsR htL htR d hds hdt
    let V := Φ (evalSym v)
    let X := interpH P Q s t
    have hdiff : lorentz X V - lorentz X0 V =
        (X.1 - X0.1) * V.1 - (X.2.1 - X0.2.1) * V.2.1 -
        (X.2.2.1 - X0.2.2.1) * V.2.2.1 - (X.2.2.2 - X0.2.2.2) * V.2.2.2 := by
      simp only [lorentz]; ring
    rw [hdiff]
    have htri : |(X.1 - X0.1) * V.1 - (X.2.1 - X0.2.1) * V.2.1 -
        (X.2.2.1 - X0.2.2.1) * V.2.2.1 - (X.2.2.2 - X0.2.2.2) * V.2.2.2| ≤
        |X.1 - X0.1| * |V.1| + |X.2.1 - X0.2.1| * |V.2.1| +
        |X.2.2.1 - X0.2.2.1| * |V.2.2.1| + |X.2.2.2 - X0.2.2.2| * |V.2.2.2| := by
      calc _ ≤ |(X.1 - X0.1) * V.1 - (X.2.1 - X0.2.1) * V.2.1 - (X.2.2.1 - X0.2.2.1) * V.2.2.1| +
              |(X.2.2.2 - X0.2.2.2) * V.2.2.2| := abs_sub _ _
        _ ≤ |(X.1 - X0.1) * V.1 - (X.2.1 - X0.2.1) * V.2.1| +
              |(X.2.2.1 - X0.2.2.1) * V.2.2.1| + |(X.2.2.2 - X0.2.2.2) * V.2.2.2| := by
            linarith [abs_sub ((X.1 - X0.1) * V.1 - (X.2.1 - X0.2.1) * V.2.1) ((X.2.2.1 - X0.2.2.1) * V.2.2.1)]
        _ ≤ |(X.1 - X0.1) * V.1| + |(X.2.1 - X0.2.1) * V.2.1| +
              |(X.2.2.1 - X0.2.2.1) * V.2.2.1| + |(X.2.2.2 - X0.2.2.2) * V.2.2.2| := by
            linarith [abs_sub ((X.1 - X0.1) * V.1) ((X.2.1 - X0.2.1) * V.2.1)]
        _ = _ := by simp only [abs_mul]
    have hVle := hBv_ge v hv
    dsimp only [vNorm, L] at hVle ⊢
    have hbd : |X.1 - X0.1| * |V.1| + |X.2.1 - X0.2.1| * |V.2.1| +
        |X.2.2.1 - X0.2.2.1| * |V.2.2.1| + |X.2.2.2 - X0.2.2.2| * |V.2.2.2| ≤
        (2 * CP * d) * (|V.1| + |V.2.1| + |V.2.2.1| + |V.2.2.2|) := by
      nlinarith only [c0, c1, c2, c3, abs_nonneg V.1, abs_nonneg V.2.1, abs_nonneg V.2.2.1, abs_nonneg V.2.2.2]
    have hCPd : 0 ≤ 2 * CP * d := mul_nonneg (mul_nonneg zero_le_two (by dsimp [CP]; positivity)) (le_trans (abs_nonneg _) hds)
    nlinarith only [htri, hbd, hVle, hCPd]
  refine ⟨ε / (2 * L), div_pos hε_pos (by linarith), fun s t hsL hsR htL htR hds hdt => ?_⟩
  obtain ⟨hXX, hX1_ge, _⟩ := interpH_lorentz_ge_one hp0 hp1 hq0 hq1 hsL hsR htL htR
  have hmin_st : IsMinMat (interpH P Q s t) (minMat (interpH P Q s t)) :=
    minMat_spec (by linarith) hXX
  obtain ⟨v, hvS, hv_eq⟩ := hS_contains s t hsL hsR htL htR _ hmin_st
  obtain ⟨v0, hv0S, hv0_eq⟩ := hS_contains s₀ t₀ hs0 hs1 ht0 ht1 _ hm0
  -- Show lorentz X0 (Φ (evalSym v)) ≤ val0
  have hnot_gt : ¬ (val0 < lorentz X0 (Φ (evalSym v))) := by
    intro hgt
    have hvNA : v ∈ NonAct := Finset.mem_filter.mpr ⟨hvS, hgt⟩
    have hgap := hε v hvNA
    have hlip_v := hlor_lip v hvS s t hsL hsR htL htR (ε / (2 * L)) hds.le hdt.le
    have hlip_0 := hlor_lip v0 hv0S s t hsL hsR htL htR (ε / (2 * L)) hds.le hdt.le
    have hLd : L * (ε / (2 * L)) = ε / 2 := by field_simp [hL_pos.ne']
    rw [hLd] at hlip_v hlip_0
    -- Strict inequality: lorentz X (Φ (evalSym v)) > lorentz X (Φ (evalSym v0))
    -- Actually wait: use δ = ε / (3 * L) so strict inequality holds cleanly!
    have hle_st : lorentz (interpH P Q s t) (Φ (evalSym v)) ≤
        lorentz (interpH P Q s t) (Φ (evalSym v0)) := by
      rw [hv_eq, hv0_eq]
      obtain ⟨g0, hg0⟩ := hm0.1
      rw [← hg0]
      exact hmin_st.2 g0
    -- Wait: we only had ≤ ε/2, so tighten d = max |s - s₀| |t - t₀| < ε / (2 * L)!
    have hd_strict : max |s - s₀| |t - t₀| < ε / (2 * L) := max_lt hds hdt
    have hlip_v' := hlor_lip v hvS s t hsL hsR htL htR (max |s - s₀| |t - t₀|) (le_max_left _ _) (le_max_right _ _)
    have hlip_0' := hlor_lip v0 hv0S s t hsL hsR htL htR (max |s - s₀| |t - t₀|) (le_max_left _ _) (le_max_right _ _)
    have hLmax : L * max |s - s₀| |t - t₀| < ε / 2 := by
      have := mul_lt_mul_of_pos_left hd_strict hL_pos
      rwa [hLd] at this
    rw [abs_le] at hlip_v' hlip_0'
    rw [hv0_eq] at hlip_0' hle_st
    dsimp only [val0] at hgap
    linarith
  refine ⟨hmin_st.1, fun g => ?_⟩
  rw [← hv_eq]
  have hle0 : lorentz X0 (Φ (evalSym v)) ≤ val0 := not_lt.mp hnot_gt
  exact le_trans hle0 (hm0.2 g)

/-! ## Part 4: Top edge (`t = 1`) bound and generator telescoping -/

lemma F_ρSym_gen (c : L) : F (ρSym (val r s [c])) < 31 / 10 := by
  have hsc : F (ρSym (val r s [c])) = (1 + 3 * Real.sqrt 3) / 2 := by
    rw [ρSym_val_eq_eval]
    have hF := F_evalSym (Five.coeff [c])
    have hs : score (Five.coeff [c]) = (1, 3) := by cases c <;> decide +kernel
    rw [hs] at hF; norm_num at hF; linarith
  rw [hsc]
  have h3 : Real.sqrt 3 < 52 / 30 := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 52 / 30 by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- On the top edge `[Φ(g₀), Φ(g₀ * [c])]`, EVERY global minimizer lies in `g₀ * B₁₀`. -/
lemma top_edge_in_B10 (g₀ : Γ) (c : L) (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    {u : Γ} (hu : IsMinMat (interpH (Φ (ρSym g₀)) (Φ (ρSym (g₀ * val r s [c]))) σ 1) (ρSym u)) :
    F (ρSym (g₀⁻¹ * u)) ≤ 10 := by
  let g₁ := g₀ * val r s [c]
  let X := interpH (Φ (ρSym g₀)) (Φ (ρSym g₁)) σ 1
  let mc := ρSym (val r s [c])
  let Y : HVec := actH (ρSym g₀⁻¹) X
  have hYeq : Y = ((1 - σ) + σ * (Φ mc).1, σ * (Φ mc).2.1, σ * (Φ mc).2.2.1, σ * (Φ mc).2.2.2) := by
    let U0 : HVec := ((1 - σ) * (Φ (ρSym g₀)).1, (1 - σ) * (Φ (ρSym g₀)).2.1,
                      (1 - σ) * (Φ (ρSym g₀)).2.2.1, (1 - σ) * (Φ (ρSym g₀)).2.2.2)
    let U1 : HVec := (σ * (Φ (ρSym g₁)).1, σ * (Φ (ρSym g₁)).2.1,
                      σ * (Φ (ρSym g₁)).2.2.1, σ * (Φ (ρSym g₁)).2.2.2)
    have hX : X = (U0.1 + U1.1, U0.2.1 + U1.2.1, U0.2.2.1 + U1.2.2.1, U0.2.2.2 + U1.2.2.2) :=
      interpH_t1 ..
    have hU0 : actH (ρSym g₀⁻¹) U0 = ((1 - σ) * 1, (1 - σ) * 0, (1 - σ) * 0, (1 - σ) * 0) := by
      dsimp only [U0]
      rw [actH_smul, actH_Φ, ← ρSym_mul, inv_mul_cancel, ρSym_one, Φ_idM]
    have hU1 : actH (ρSym g₀⁻¹) U1 =
        (σ * (Φ mc).1, σ * (Φ mc).2.1, σ * (Φ mc).2.2.1, σ * (Φ mc).2.2.2) := by
      dsimp only [U1]
      rw [actH_smul, actH_Φ, ← ρSym_mul, show g₀⁻¹ * g₁ = val r s [c] by dsimp [g₁]; rw [inv_mul_cancel_left]]
    dsimp only [Y]
    rw [hX, actH_add, hU0, hU1]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> ring
  let a0 := (Φ mc).1
  have ha0_ge : 1 ≤ a0 := by dsimp [a0, Φ, mc]; linarith [two_le_F_ρSym (val r s [c])]
  have ha0_lt : a0 < 31 / 20 := by dsimp [a0, Φ, mc]; linarith [F_ρSym_gen c]
  have hYY : lorentz Y Y = (1 - σ) ^ 2 + 2 * σ * (1 - σ) * a0 + σ ^ 2 := by
    have hmc1 : lorentz (Φ mc) (Φ mc) = 1 := lorentz_self_Φ mc (ρSym_det _)
    rw [hYeq]
    simp only [lorentz, a0] at hmc1 ⊢
    linear_combination σ ^ 2 * hmc1
  have hYY_ge : 1 ≤ lorentz Y Y := by
    rw [hYY]; nlinarith [mul_nonneg hσ0 (show 0 ≤ 1 - σ by linarith)]
  let rY := Real.sqrt (lorentz Y Y)
  have hrY_pos : 0 < rY := Real.sqrt_pos.mpr (by linarith)
  let Yn : HVec := (Y.1 / rY, Y.2.1 / rY, Y.2.2.1 / rY, Y.2.2.2 / rY)
  have hYn0 : 0 < Yn.1 := div_pos (by rw [hYeq]; dsimp; nlinarith) hrY_pos
  have hYn1 : lorentz Yn Yn = 1 := by
    have heq : lorentz Yn Yn = lorentz Y Y / rY ^ 2 := by simp only [Yn, lorentz]; ring
    rw [heq, Real.sq_sqrt (by linarith), div_self (by linarith)]
  have hbisY : lorentz Y (Φ (ρSym (g₀⁻¹ * u))) ≤ Y.1 := by
    rw [← lorentz_Φ_idM Y, show Y = actH (ρSym g₀⁻¹) X from rfl, ρSym_inv,
      lorentz_actH_adj (ρSym g₀) (ρSym_det g₀), lorentz_actH_adj (ρSym g₀) (ρSym_det g₀)]
    have h1 : Character.mul (ρSym g₀) idM = ρSym g₀ := by
      apply same <;> simp [idM, diag, Character.mul]
    rw [h1, ← ρSym_mul, mul_inv_cancel_left]
    exact hu.2 g₀
  have hbisYn : lorentz Yn (Φ (ρSym (g₀⁻¹ * u))) ≤ Yn.1 := by
    have hsc : lorentz Yn (Φ (ρSym (g₀⁻¹ * u))) = lorentz Y (Φ (ρSym (g₀⁻¹ * u))) / rY := by
      simp only [Yn, lorentz]; ring
    rw [hsc]; exact div_le_div_of_nonneg_right hbisY hrY_pos.le
  have hF := F_le_of_bisector hYn0 hYn1 (ρSym_det (g₀⁻¹ * u)) hbisYn
  -- One-line algebraic identity: Yn.1² ≤ a0²
  have hYn1_sq : Yn.1 ^ 2 ≤ a0 ^ 2 := by
    have heq : Yn.1 ^ 2 = Y.1 ^ 2 / lorentz Y Y := by
      dsimp [Yn]; rw [div_pow, Real.sq_sqrt (by linarith)]
    rw [heq, div_le_iff₀ (by linarith), hYY]
    have hY1 : Y.1 = (1 - σ) + σ * a0 := by rw [hYeq]
    rw [hY1]
    have hdiff : a0 ^ 2 * ((1 - σ) ^ 2 + 2 * σ * (1 - σ) * a0 + σ ^ 2) - ((1 - σ) + σ * a0) ^ 2 =
        (a0 ^ 2 - 1) * (1 - σ) ^ 2 + 2 * σ * (1 - σ) * a0 * (a0 ^ 2 - 1) := by ring
    have hnonneg : 0 ≤ (a0 ^ 2 - 1) * (1 - σ) ^ 2 + 2 * σ * (1 - σ) * a0 * (a0 ^ 2 - 1) := by
      have ha2 : 0 ≤ a0 ^ 2 - 1 := by nlinarith
      have hms : 0 ≤ σ * (1 - σ) := mul_nonneg hσ0 (by linarith)
      nlinarith [sq_nonneg (1 - σ)]
    linarith
  nlinarith

/-! ## Part 5: Radial products, `N × N` grid telescoping, and `ρSym_inj` -/

/-- Canonical radial product along `[Φ idM, Φ m]` at resolution `N`. -/
def radialProd (N : ℕ) (m : Mat) : Γ :=
  (List.range N).foldl (fun acc (j : ℕ) =>
    acc * stepM (minMat (segH m ((j : ℝ) / (N : ℝ))))
                (minMat (segH m (((j + 1 : ℕ) : ℝ) / (N : ℝ))))) 1

/-- Prefix product of a sequence `f : ℕ → Γ` over `0 .. n-1`. -/
def prodPrefix (f : ℕ → Γ) : ℕ → Γ
  | 0 => 1
  | n + 1 => prodPrefix f n * f n

lemma foldl_range_eq_prodPrefix (f : ℕ → Γ) (n : ℕ) :
    (List.range n).foldl (fun acc j => acc * f j) 1 = prodPrefix f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, prodPrefix]

/-- Key one-step homotopy theorem: for any `g₀ : Γ` and generator `c : L`, there is a dyadic
threshold `k₀` such that for EVERY `k ≥ k₀`,
`radialProd (2 ^ k) (ρSym g₀) * val r s [c] = radialProd (2 ^ k) (ρSym (g₀ * val r s [c]))`. -/
theorem radialProd_step (g₀ : Γ) (c : L) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      radialProd (2 ^ k) (ρSym g₀) * val r s [c] =
        radialProd (2 ^ k) (ρSym (g₀ * val r s [c])) := by
  let g₁ := g₀ * val r s [c]
  let P := Φ (ρSym g₀)
  let Q := Φ (ρSym g₁)
  have hp0 : 0 < P.1 := by dsimp [P, Φ]; linarith [two_le_F_ρSym g₀]
  have hp1 : lorentz P P = 1 := lorentz_self_Φ _ (ρSym_det g₀)
  have hq0 : 0 < Q.1 := by dsimp [Q, Φ]; linarith [two_le_F_ρSym g₁]
  have hq1 : lorentz Q Q = 1 := lorentz_self_Φ _ (ρSym_det g₁)
  let δ : ℝ → ℝ → ℝ := fun s t =>
    if h : 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 then
      Classical.choose (minMat_usc P Q hp0 hp1 hq0 hq1 s t h.1 h.2.1 h.2.2.1 h.2.2.2)
    else 1
  have hδ_pos : ∀ s t, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 → 0 < δ s t := by
    intro s t hs0 hs1 ht0 ht1
    dsimp only [δ]; rw [dif_pos ⟨hs0, hs1, ht0, ht1⟩]
    exact (Classical.choose_spec (minMat_usc P Q hp0 hp1 hq0 hq1 s t hs0 hs1 ht0 ht1)).1
  have hδ_spec : ∀ s₀ t₀, 0 ≤ s₀ → s₀ ≤ 1 → 0 ≤ t₀ → t₀ ≤ 1 →
      ∀ s t, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
        |s - s₀| < δ s₀ t₀ → |t - t₀| < δ s₀ t₀ →
        IsMinMat (interpH P Q s₀ t₀) (minMat (interpH P Q s t)) := by
    intro s₀ t₀ hs0 hs1 ht0 ht1 s t hsL hsR htL htR hds hdt
    have hsp := (Classical.choose_spec (minMat_usc P Q hp0 hp1 hq0 hq1 s₀ t₀ hs0 hs1 ht0 ht1)).2
    have hd_eq : δ s₀ t₀ = Classical.choose (minMat_usc P Q hp0 hp1 hq0 hq1 s₀ t₀ hs0 hs1 ht0 ht1) := by
      dsimp only [δ]; rw [dif_pos ⟨hs0, hs1, ht0, ht1⟩]
    rw [hd_eq] at hds hdt
    exact hsp s t hsL hsR htL htR hds hdt
  obtain ⟨k₀, hk₀⟩ := dyadic_lebesgue_2d δ hδ_pos
  refine ⟨k₀, fun k hk => ?_⟩
  let N := 2 ^ k
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  -- Every unit cell at resolution 2^k lies inside a unit cell at resolution 2^k₀, hence in one Act(s₀, t₀)
  have hcell : ∀ i j : ℕ, i < N → j < N →
      ∃ s₀ t₀ : ℝ, 0 ≤ s₀ ∧ s₀ ≤ 1 ∧ 0 ≤ t₀ ∧ t₀ ≤ 1 ∧
        ∀ s t : ℝ,
          (i : ℝ) / (N : ℝ) ≤ s → s ≤ ((i + 1 : ℕ) : ℝ) / (N : ℝ) →
          (j : ℝ) / (N : ℝ) ≤ t → t ≤ ((j + 1 : ℕ) : ℝ) / (N : ℝ) →
          IsMinMat (interpH P Q s₀ t₀) (minMat (interpH P Q s t)) := by
    intro i j hi hj
    let d := k - k₀
    have hkd : k₀ + d = k := Nat.add_sub_cancel' hk
    have h2k : N = 2 ^ k₀ * 2 ^ d := by dsimp [N]; rw [← pow_add, hkd]
    have hd_pos : 0 < 2 ^ d := by positivity
    let i0 := i / 2 ^ d
    let j0 := j / 2 ^ d
    have hi0 : i0 < 2 ^ k₀ := by rw [Nat.div_lt_iff_lt_mul hd_pos, ← h2k]; exact hi
    have hj0 : j0 < 2 ^ k₀ := by rw [Nat.div_lt_iff_lt_mul hd_pos, ← h2k]; exact hj
    obtain ⟨s₀, t₀, hs0, hs1, ht0, ht1, hcov⟩ := hk₀ i0 j0 hi0 hj0
    refine ⟨s₀, t₀, hs0, hs1, ht0, ht1, fun s t hsL hsR htL htR => ?_⟩
    have h2d : (0 : ℝ) < (2 ^ d : ℝ) := by positivity
    have h2k0 : (0 : ℝ) < (2 ^ k₀ : ℝ) := by positivity
    have hNr : (N : ℝ) = (2 ^ k₀ : ℝ) * (2 ^ d : ℝ) := by exact_mod_cast h2k
    have hsL0 : (i0 : ℝ) / (2 ^ k₀ : ℝ) ≤ s := by
      have hle : (i0 : ℝ) * (2 ^ d : ℝ) ≤ (i : ℝ) := by exact_mod_cast Nat.div_mul_le_self i (2 ^ d)
      have : (i0 : ℝ) / (2 ^ k₀ : ℝ) ≤ (i : ℝ) / (N : ℝ) := by
        rw [hNr, div_le_div_iff₀ h2k0 (mul_pos h2k0 h2d)]; nlinarith
      linarith
    have hsR0 : s ≤ ((i0 + 1 : ℕ) : ℝ) / (2 ^ k₀ : ℝ) := by
      have hlt : i < (i0 + 1) * 2 ^ d := by
        rw [add_mul, one_mul]; exact Nat.lt_div_mul_add (a := i) hd_pos
      have hle : ((i + 1 : ℕ) : ℝ) ≤ ((i0 + 1 : ℕ) : ℝ) * (2 ^ d : ℝ) := by
        exact_mod_cast (show i + 1 ≤ (i0 + 1) * 2 ^ d by omega)
      have : ((i + 1 : ℕ) : ℝ) / (N : ℝ) ≤ ((i0 + 1 : ℕ) : ℝ) / (2 ^ k₀ : ℝ) := by
        rw [hNr, div_le_div_iff₀ (mul_pos h2k0 h2d) h2k0]; nlinarith
      linarith
    have htL0 : (j0 : ℝ) / (2 ^ k₀ : ℝ) ≤ t := by
      have hle : (j0 : ℝ) * (2 ^ d : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.div_mul_le_self j (2 ^ d)
      have : (j0 : ℝ) / (2 ^ k₀ : ℝ) ≤ (j : ℝ) / (N : ℝ) := by
        rw [hNr, div_le_div_iff₀ h2k0 (mul_pos h2k0 h2d)]; nlinarith
      linarith
    have htR0 : t ≤ ((j0 + 1 : ℕ) : ℝ) / (2 ^ k₀ : ℝ) := by
      have hlt : j < (j0 + 1) * 2 ^ d := by
        rw [add_mul, one_mul]; exact Nat.lt_div_mul_add (a := j) hd_pos
      have hle : ((j + 1 : ℕ) : ℝ) ≤ ((j0 + 1 : ℕ) : ℝ) * (2 ^ d : ℝ) := by
        exact_mod_cast (show j + 1 ≤ (j0 + 1) * 2 ^ d by omega)
      have : ((j + 1 : ℕ) : ℝ) / (N : ℝ) ≤ ((j0 + 1 : ℕ) : ℝ) / (2 ^ k₀ : ℝ) := by
        rw [hNr, div_le_div_iff₀ (mul_pos h2k0 h2d) h2k0]; nlinarith
      linarith
    have h01s : 0 ≤ s ∧ s ≤ 1 := by
      have hiN : ((i + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show i + 1 ≤ N by omega)
      exact ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hN_pos.le) hsL,
             le_trans hsR ((div_le_one hN_pos).mpr hiN)⟩
    have h01t : 0 ≤ t ∧ t ≤ 1 := by
      have hjN : ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show j + 1 ≤ N by omega)
      exact ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hN_pos.le) htL,
             le_trans htR ((div_le_one hN_pos).mpr hjN)⟩
    obtain ⟨hds, hdt⟩ := hcov s t hsL0 hsR0 htL0 htR0
    exact hδ_spec s₀ t₀ hs0 hs1 ht0 ht1 s t h01s.1 h01s.2 h01t.1 h01t.2 hds hdt
  -- Grid node matrix M(i, j)
  let M (i j : ℕ) : Mat := minMat (interpH P Q ((i : ℝ) / (N : ℝ)) ((j : ℝ) / (N : ℝ)))
  -- Every unit square commutes
  have hsq : ∀ i j : ℕ, i < N → j < N →
      stepM (M i j) (M i (j + 1)) * stepM (M i (j + 1)) (M (i + 1) (j + 1)) =
        stepM (M i j) (M (i + 1) j) * stepM (M (i + 1) j) (M (i + 1) (j + 1)) := by
    intro i j hi hj
    obtain ⟨s₀, t₀, hs0, hs1, ht0, ht1, hmin⟩ := hcell i j hi hj
    have hle_i : (i : ℝ) / (N : ℝ) ≤ ((i + 1 : ℕ) : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right (by push_cast; linarith) hN_pos.le
    have hle_j : (j : ℝ) / (N : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right (by push_cast; linarith) hN_pos.le
    have h1 := hmin _ _ le_rfl hle_i le_rfl hle_j
    have h2 := hmin _ _ le_rfl hle_i hle_j le_rfl
    have h3 := hmin _ _ hle_i le_rfl hle_j le_rfl
    have h4 := hmin _ _ hle_i le_rfl le_rfl hle_j
    obtain ⟨u1, hu1⟩ := h1.1
    obtain ⟨u2, hu2⟩ := h2.1
    obtain ⟨u3, hu3⟩ := h3.1
    obtain ⟨u4, hu4⟩ := h4.1
    rw [← hu1] at h1; rw [← hu2] at h2; rw [← hu3] at h3; rw [← hu4] at h4
    obtain ⟨hlor, hX1_ge, _⟩ := interpH_lorentz_ge_one hp0 hp1 hq0 hq1 hs0 hs1 ht0 ht1
    change stepM (minMat _) (minMat _) * stepM (minMat _) (minMat _) =
      stepM (minMat _) (minMat _) * stepM (minMat _) (minMat _)
    rw [← hu1, ← hu2, ← hu3, ← hu4]
    exact stepM_square
      (isMinMat_clique (by linarith) hlor h1 h2)
      (isMinMat_clique (by linarith) hlor h2 h3)
      (isMinMat_clique (by linarith) hlor h1 h3)
      (isMinMat_clique (by linarith) hlor h1 h4)
      (isMinMat_clique (by linarith) hlor h4 h3)
  -- Bottom edge: M(i, 0) = idM
  have hbot : ∀ i : ℕ, M i 0 = idM := fun i => by
    dsimp [M]; rw [Nat.cast_zero, zero_div, interpH_t0]; exact minMat_Φ_idM
  -- Column product induction: colProd i * stepM (M i N) (M (i+1) N) = colProd (i + 1)
  let colPref (i n : ℕ) : Γ := prodPrefix (fun j => stepM (M i j) (M i (j + 1))) n
  have hcol_step : ∀ i : ℕ, i < N → ∀ n : ℕ, n ≤ N →
      colPref i n * stepM (M i n) (M (i + 1) n) = colPref (i + 1) n := by
    intro i hi n
    induction n with
    | zero =>
      intro _
      dsimp [colPref, prodPrefix]
      rw [hbot i, hbot (i + 1), stepM_self (by simp [idM, diag, Character.det]), one_mul]
    | succ n ih =>
      intro hn
      have hlt : n < N := Nat.lt_of_succ_le hn
      dsimp only [colPref, prodPrefix]
      calc (colPref i n * stepM (M i n) (M i (n + 1))) * stepM (M i (n + 1)) (M (i + 1) (n + 1))
          = colPref i n * (stepM (M i n) (M i (n + 1)) * stepM (M i (n + 1)) (M (i + 1) (n + 1))) := mul_assoc ..
        _ = colPref i n * (stepM (M i n) (M (i + 1) n) * stepM (M (i + 1) n) (M (i + 1) (n + 1))) := by
              rw [hsq i n hi hlt]
        _ = (colPref i n * stepM (M i n) (M (i + 1) n)) * stepM (M (i + 1) n) (M (i + 1) (n + 1)) := (mul_assoc ..).symm
        _ = colPref (i + 1) n * stepM (M (i + 1) n) (M (i + 1) (n + 1)) := by rw [ih hlt.le]
  -- Horizontal induction across columns i = 0 .. N
  let topPref (m : ℕ) : Γ := prodPrefix (fun i => stepM (M i N) (M (i + 1) N)) m
  have hgrid : ∀ m : ℕ, m ≤ N → colPref 0 N * topPref m = colPref m N := by
    intro m
    induction m with
    | zero => intro _; dsimp [topPref, prodPrefix]; rw [mul_one]
    | succ m ih =>
      intro hm
      have hlt : m < N := Nat.lt_of_succ_le hm
      dsimp only [topPref, prodPrefix]
      rw [← mul_assoc, ih hlt.le, hcol_step m hlt N le_rfl]
  -- Top edge telescopes to stepM (ρSym g₀) (M m N), hence at m = N equals val r s [c]
  have htop_tele : ∀ m : ℕ, m ≤ N → topPref m = stepM (ρSym g₀) (M m N) := by
    intro m
    induction m with
    | zero =>
      intro _
      dsimp [topPref, prodPrefix, M]
      rw [Nat.cast_zero, zero_div, div_self hN_pos.ne', interpH_t1]
      have h0 : ((1 - (0 : ℝ)) * P.1 + 0 * Q.1, (1 - 0) * P.2.1 + 0 * Q.2.1,
                 (1 - 0) * P.2.2.1 + 0 * Q.2.2.1, (1 - 0) * P.2.2.2 + 0 * Q.2.2.2) = P := by
        simp [P]
      rw [h0, minMat_Φ, stepM_self (ρSym_det g₀)]
    | succ m ih =>
      intro hm
      have hlt : m < N := Nat.lt_of_succ_le hm
      change topPref m * stepM (M m N) (M (m + 1) N) = stepM (ρSym g₀) (M (m + 1) N)
      rw [ih hlt.le]
      -- Get u_m, u_{m+1} representing M m N and M (m+1) N
      have hs_m : 0 ≤ (m : ℝ) / (N : ℝ) ∧ (m : ℝ) / (N : ℝ) ≤ 1 :=
        ⟨div_nonneg (Nat.cast_nonneg _) hN_pos.le, (div_le_one hN_pos).mpr (by exact_mod_cast hlt.le)⟩
      have hs_m1 : 0 ≤ ((m + 1 : ℕ) : ℝ) / (N : ℝ) ∧ ((m + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 :=
        ⟨div_nonneg (Nat.cast_nonneg _) hN_pos.le, (div_le_one hN_pos).mpr (by exact_mod_cast hm)⟩
      have hNm : (N : ℝ) / (N : ℝ) = 1 := div_self hN_pos.ne'
      obtain ⟨hlor_m, hge_m, _⟩ := interpH_lorentz_ge_one hp0 hp1 hq0 hq1 hs_m.1 hs_m.2 zero_le_one le_rfl
      obtain ⟨hlor_m1, hge_m1, _⟩ := interpH_lorentz_ge_one hp0 hp1 hq0 hq1 hs_m1.1 hs_m1.2 zero_le_one le_rfl
      have hmin_m : IsMinMat (interpH P Q ((m : ℝ) / (N : ℝ)) 1) (M m N) := by
        dsimp [M]; rw [hNm]; exact minMat_spec (by linarith) hlor_m
      have hmin_m1 : IsMinMat (interpH P Q (((m + 1 : ℕ) : ℝ) / (N : ℝ)) 1) (M (m + 1) N) := by
        dsimp [M]; rw [hNm]; exact minMat_spec (by linarith) hlor_m1
      obtain ⟨um, hum⟩ := hmin_m.1
      obtain ⟨um1, hum1⟩ := hmin_m1.1
      rw [← hum] at hmin_m
      rw [← hum1] at hmin_m1
      have hB1 : F (ρSym (g₀⁻¹ * um)) ≤ 10 := top_edge_in_B10 g₀ c _ hs_m.1 hs_m.2 hmin_m
      have hB3 : F (ρSym (g₀⁻¹ * um1)) ≤ 10 := top_edge_in_B10 g₀ c _ hs_m1.1 hs_m1.2 hmin_m1
      -- And um, um1 share a cell at j = N - 1!
      have hN1 : N - 1 < N := Nat.sub_lt (by positivity) one_pos
      obtain ⟨s₀, t₀, hs0, hs1, ht0, ht1, hcov⟩ := hcell m (N - 1) hlt hN1
      have hle_i : (m : ℝ) / (N : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by push_cast; linarith) hN_pos.le
      have hle_j : ((N - 1 : ℕ) : ℝ) / (N : ℝ) ≤ ((N - 1 + 1 : ℕ) : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by push_cast; linarith) hN_pos.le
      have hN_sub : N - 1 + 1 = N := Nat.sub_add_cancel Nat.one_le_two_pow
      have hc1 : IsMinMat (interpH P Q s₀ t₀) (M m N) := by
        have := hcov _ _ le_rfl hle_i hle_j le_rfl
        rwa [hN_sub] at this
      have hc2 : IsMinMat (interpH P Q s₀ t₀) (M (m + 1) N) := by
        have := hcov _ _ hle_i le_rfl hle_j le_rfl
        rwa [hN_sub] at this
      rw [← hum] at hc1; rw [← hum1] at hc2
      obtain ⟨hlor0, hge0, _⟩ := interpH_lorentz_ge_one hp0 hp1 hq0 hq1 hs0 hs1 ht0 ht1
      have hB2 : F (ρSym (um⁻¹ * um1)) ≤ 10 := isMinMat_clique (by linarith) hlor0 hc1 hc2
      rw [← hum, ← hum1]
      exact stepM_mul hB1 hB2 hB3
  -- Conclude!
  have hfinal := hgrid N le_rfl
  rw [htop_tele N le_rfl] at hfinal
  have hMN : M N N = ρSym g₁ := by
    dsimp [M]; rw [div_self hN_pos.ne', interpH_t1]
    have h1 : ((1 - (1 : ℝ)) * P.1 + 1 * Q.1, (1 - 1) * P.2.1 + 1 * Q.2.1,
               (1 - 1) * P.2.2.1 + 1 * Q.2.2.1, (1 - 1) * P.2.2.2 + 1 * Q.2.2.2) = Q := by
      simp [Q]
    rw [h1, minMat_Φ]
  have hcol0 : colPref 0 N = radialProd N (ρSym g₀) := by
    dsimp only [colPref, radialProd]
    rw [foldl_range_eq_prodPrefix]
    congr 1; funext j; dsimp [M, segH, P]
    rw [Nat.cast_zero, zero_div, interpH_s0, interpH_s0]
  have hcolN : colPref N N = radialProd N (ρSym g₁) := by
    dsimp only [colPref, radialProd]
    rw [foldl_range_eq_prodPrefix]
    congr 1; funext j; dsimp [M, segH, Q]
    rw [div_self hN_pos.ne', interpH_s1, interpH_s1]
  rw [hcol0, hcolN, hMN, stepM_ρSym] at hfinal
  have hmul : g₀⁻¹ * g₁ = val r s [c] := by dsimp [g₁]; rw [inv_mul_cancel_left]
  rw [hmul, liftB10_gen c] at hfinal
  exact hfinal

/-- Induction along any word `w`: there is a single resolution `K` at which
`radialProd (2 ^ K) idM * val r s w = radialProd (2 ^ K) (ρSym (val r s w))`. -/
lemma radialProd_word (w : Word) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      radialProd (2 ^ k) idM * val r s w = radialProd (2 ^ k) (ρSym (val r s w)) := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨0, fun k _ => ?_⟩
    rw [show val r s [] = 1 from rfl, mul_one, ρSym_one]
  | append_singleton u c ih =>
    obtain ⟨K1, hK1⟩ := ih
    obtain ⟨K2, hK2⟩ := radialProd_step (val r s u) c
    refine ⟨max K1 K2, fun k hk => ?_⟩
    rw [show val r s (u ++ [c]) = val r s u * val r s [c] from ev_cat _ _ _,
      ← mul_assoc, hK1 k (le_trans (le_max_left ..) hk), hK2 k (le_trans (le_max_right ..) hk)]

/-- Item 3 (in `ρSym`): `ρSym : Γ → Mat` is injective! -/
theorem ρSym_inj : Function.Injective ρSym := by
  intro g₁ g₂ heq
  have h1 : ρSym (g₁⁻¹ * g₂) = idM := by
    rw [ρSym_mul, ρSym_inv, heq]
    have hdet := ρSym_det g₂
    simp only [Character.det] at hdet
    apply same <;> simp only [Character.mul, adj, idM, diag]
    · linear_combination hdet
    · ring
    · ring
    · linear_combination hdet
  obtain ⟨w, hw⟩ := Five.represented (g₁⁻¹ * g₂)
  obtain ⟨K, hK⟩ := radialProd_word w
  have hstep := hK K le_rfl
  rw [hw, h1] at hstep
  have htriv : g₁⁻¹ * g₂ = 1 := mul_left_cancel (hstep.trans (mul_one _).symm)
  exact eq_of_inv_mul_eq_one htriv

/-- Item 3: the holonomy representation `Rep.ρ : Γ → Mat` is injective! -/
theorem ρ_inj : Function.Injective Rep.ρ := ρSym_inj_iff.mp ρSym_inj

/-! ## Part 6: Unconditional `Boundary.Model`, `Boundary.Frame`, and bridge to `M036.G` -/

/-- Unconditional `Boundary.Model` (items 1–5 completely proved with standard axioms). -/
def model : Boundary.Model := Rep.mkModel ρ_inj noThird

lemma model_ρ : model.ρ = Rep.ρ := rfl

/-- Item 7 (unconditional in `Γ`, without `ρSym` quotient): every short element of `model`
is conjugate in `Γ` to one of the 48 explicit words in `Partners.pairs`. -/
theorem short_conj (g : Γ) (hg : Short model g) :
    ∃ x : Γ, ∃ w ∈ Partners.pairs.map Prod.fst, x * g * x⁻¹ = val r s w := by
  obtain ⟨h, w, hw, heq⟩ := short_conj_sym g hg
  refine ⟨h⁻¹, w, hw, ?_⟩
  rw [inv_inv]
  exact ρSym_inj heq

/-- Unconditional `Boundary.Frame model` (items 1–9 completely proved with standard axioms). -/
def frame : Boundary.Frame model := M036.Auto.mkFrame model_ρ short_conj

/-- Transport `UniqueProds` across a group isomorphism. -/
theorem uniqueProds_of_mulEquiv {H₁ H₂ : Type*} [Group H₁] [Group H₂]
    (e : H₁ ≃* H₂) (h : UniqueProds H₁) : UniqueProds H₂ := by
  refine ⟨fun {A B} hA hB => ?_⟩
  let A' : Finset H₁ := A.map e.symm.toEquiv.toEmbedding
  let B' : Finset H₁ := B.map e.symm.toEquiv.toEmbedding
  obtain ⟨a', ha', b', hb', huniq⟩ := h.uniqueMul_of_nonempty hA.map hB.map
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp ha'
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hb'
  refine ⟨a, ha, b, hb, fun x y hx hy hxy => ?_⟩
  have hxy' : e.symm x * e.symm y = e.symm a * e.symm b := by
    rw [← map_mul, ← map_mul, hxy]
  have hx' : e.symm x ∈ A' := Finset.mem_map.mpr ⟨x, hx, rfl⟩
  have hy' : e.symm y ∈ B' := Finset.mem_map.mpr ⟨y, hy, rfl⟩
  obtain ⟨hxEq, hyEq⟩ := huniq hx' hy' hxy'
  exact ⟨e.symm.injective hxEq, e.symm.injective hyEq⟩

/-- Bridge from `Boundary.Full` + `Boundary.Cover` directly to the frozen `UniqueProds M036.G`. -/
theorem up_of_full_cover (pool : Finset Γ) (full : Boundary.Full model pool)
    (cover : Boundary.Cover frame pool) : UniqueProds M036.G :=
  uniqueProds_of_mulEquiv M036.Proved.equivM44.symm (Boundary.unique frame pool full cover)

end Proofs
end M036.Faithful
end
