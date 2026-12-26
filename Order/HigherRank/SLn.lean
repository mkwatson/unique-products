module
public import Order.HigherRank.Hexagon
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Tactic.FinCases

/-!
# Applications to `HexagonGroup`, `Γ(N) ≤ SLₙ(ℤ)`, and finite-index subgroups of `SLₙ(ℤ)`

Constructs elementary transvection matrices `elemSL i j c ∈ SLₙ(ℤ)`, proves their Steinberg
commutator and commutation relations, embeds the Heisenberg hexagon into `Γ(N)` and into every
finite-index subgroup of `SLₙ(ℤ)` (`n ≥ 3`), and derives all remaining corollaries of the
Heisenberg hexagon criterion.
-/

@[expose] public section
namespace HigherRank.Proof

/-! ### Elementary transvections in `SLₙ(ℤ)` -/

/-- Single-entry matrix `c * E_{i, j}` in `Mₙ(ℤ)`. -/
def singleMat {n : ℕ} (i j : Fin n) (c : ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun r s => if r = i ∧ s = j then c else 0

private lemma singleMat_apply {n : ℕ} (i j : Fin n) (c : ℤ) (r s : Fin n) :
    singleMat i j c r s = if r = i ∧ s = j then c else 0 := rfl

private lemma singleMat_zero {n : ℕ} (i j : Fin n) : singleMat i j 0 = 0 := by
  ext r s
  simp [singleMat_apply]

private lemma singleMat_add {n : ℕ} (i j : Fin n) (a b : ℤ) :
    singleMat i j a + singleMat i j b = singleMat i j (a + b) := by
  ext r s
  by_cases h : r = i ∧ s = j <;> simp [singleMat_apply, h]

private lemma singleMat_mul_eq_zero {n : ℕ} {i j k l : Fin n} (hjk : j ≠ k) (a b : ℤ) :
    singleMat i j a * singleMat k l b = 0 := by
  ext r s
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro t _
  by_cases htj : t = j
  · subst htj
    simp [singleMat_apply, hjk]
  · simp [singleMat_apply, htj]

private lemma singleMat_mul_chain {n : ℕ} {i j k : Fin n} (a b : ℤ) :
    singleMat i j a * singleMat j k b = singleMat i k (a * b) := by
  ext r s
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · by_cases hri : r = i <;> by_cases hsk : s = k <;> simp [singleMat_apply, hri, hsk]
  · intro t _ htj
    simp [singleMat_apply, htj]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- The elementary transvection matrix `I + c * E_{i, j}` in `Mₙ(ℤ)`. -/
def elemMat {n : ℕ} (i j : Fin n) (c : ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  1 + singleMat i j c

private lemma elemMat_apply {n : ℕ} (i j : Fin n) (c : ℤ) (r s : Fin n) :
    elemMat i j c r s = (if r = s then 1 else 0) + if r = i ∧ s = j then c else 0 := by
  simp [elemMat, Matrix.one_apply, singleMat_apply]

private lemma elemMat_zero {n : ℕ} (i j : Fin n) : elemMat i j 0 = 1 := by
  simp [elemMat, singleMat_zero]

private lemma elemMat_mul_same {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a b : ℤ) :
    elemMat i j a * elemMat i j b = elemMat i j (a + b) := by
  simp only [elemMat, add_mul, mul_add, one_mul, mul_one,
    singleMat_mul_eq_zero hij.symm, add_zero, add_assoc, singleMat_add]

/-- Every elementary transvection `I + c * E_{i, j}` (`i ≠ j`) has determinant `1`. -/
lemma elemMat_det {n : ℕ} {i j : Fin n} (hij : i ≠ j) (c : ℤ) :
    (elemMat i j c).det = 1 := by
  rw [Matrix.det_apply]
  have hzero : ∀ σ : Equiv.Perm (Fin n), σ ≠ 1 →
      Equiv.Perm.sign σ • ∏ r : Fin n, elemMat i j c (σ r) r = 0 := by
    intro σ hσ
    suffices hprod : ∏ r : Fin n, elemMat i j c (σ r) r = 0 by simp [hprod]
    have hex : ∃ r : Fin n, σ r ≠ r := by
      by_contra hall
      push Not at hall
      exact hσ (Equiv.ext fun r => hall r)
    obtain ⟨r, hr⟩ := hex
    by_cases hrj : r = j ∧ σ r = i
    · have hσi : σ i ≠ i := by
        intro hfix
        exact hr (σ.injective (by rw [hrj.2, hfix]))
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [elemMat_apply, hσi, hij]
    · refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
      have hnot : ¬ (σ r = i ∧ r = j) := fun ⟨h1, h2⟩ => hrj ⟨h2, h1⟩
      simp [elemMat_apply, hr, hnot]
  rw [Finset.sum_eq_single 1 (fun σ _ hσ => hzero σ hσ) (by simp)]
  have hdiag : ∀ r : Fin n, elemMat i j c r r = 1 := fun r => by
    have : ¬ (r = i ∧ r = j) := fun ⟨h1, h2⟩ => hij (h1.symm.trans h2)
    simp [elemMat_apply, this]
  simp [hdiag]

/-- The elementary transvection `I + c * E_{i, j}` in `SLₙ(ℤ)` (for `i ≠ j`). -/
def elemSL {n : ℕ} {i j : Fin n} (hij : i ≠ j) (c : ℤ) :
    Matrix.SpecialLinearGroup (Fin n) ℤ :=
  ⟨elemMat i j c, elemMat_det hij c⟩

private lemma elemSL_coe {n : ℕ} {i j : Fin n} (hij : i ≠ j) (c : ℤ) :
    (elemSL hij c : Matrix (Fin n) (Fin n) ℤ) = elemMat i j c := rfl

private lemma elemSL_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    elemSL hij 0 = 1 := by
  ext r s
  simpa [elemSL_coe] using congrFun (congrFun (elemMat_zero i j) r) s

private lemma elemSL_mul_same {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a b : ℤ) :
    elemSL hij a * elemSL hij b = elemSL hij (a + b) := by
  ext r s
  simpa [elemSL_coe] using congrFun (congrFun (elemMat_mul_same hij a b) r) s

private lemma elemSL_inv {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a : ℤ) :
    (elemSL hij a)⁻¹ = elemSL hij (-a) := by
  apply inv_eq_of_mul_eq_one_right
  rw [elemSL_mul_same, add_neg_cancel, elemSL_zero]

private lemma elemSL_zpow {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a m : ℤ) :
    (elemSL hij a) ^ m = elemSL hij (m * a) := by
  induction m using Int.induction_on with
  | zero => simp [elemSL_zero]
  | succ k ih =>
    rw [zpow_add, zpow_one, ih, elemSL_mul_same]
    congr 1; ring
  | pred k ih =>
    rw [zpow_sub, zpow_one, ih, elemSL_inv, elemSL_mul_same]
    congr 1; ring

private lemma elemSL_pow {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a : ℤ) (k : ℕ) :
    (elemSL hij a) ^ k = elemSL hij ((k : ℤ) * a) := by
  simpa using elemSL_zpow hij a (k : ℤ)

private lemma elemSL_zpow_ne_one {n : ℕ} {i j : Fin n} (hij : i ≠ j) {a m : ℤ}
    (ha : a ≠ 0) (hm : m ≠ 0) :
    (elemSL hij a) ^ m ≠ 1 := by
  rw [elemSL_zpow]
  intro heq
  have hent := congrArg (fun M : Matrix.SpecialLinearGroup (Fin n) ℤ => (M : Matrix (Fin n) (Fin n) ℤ) i j) heq
  simp [elemSL_coe, elemMat_apply, hij] at hent
  rcases hent with rfl | rfl
  · exact hm rfl
  · exact ha rfl

private lemma elemSL_commute {n : ℕ} {i j k l : Fin n}
    (hij : i ≠ j) (hkl : k ≠ l) (hjk : j ≠ k) (hli : l ≠ i) (a b : ℤ) :
    Commute (elemSL hij a) (elemSL hkl b) := by
  show elemSL hij a * elemSL hkl b = elemSL hkl b * elemSL hij a
  apply Subtype.ext
  change elemMat i j a * elemMat k l b = elemMat k l b * elemMat i j a
  simp only [elemMat, add_mul, mul_add, one_mul, mul_one,
    singleMat_mul_eq_zero hjk, singleMat_mul_eq_zero hli, add_zero]
  abel

private lemma elemSL_commutator {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a b : ℤ) :
    elemSL hij a * elemSL hjk b * (elemSL hij a)⁻¹ * (elemSL hjk b)⁻¹ =
      elemSL hik (a * b) := by
  have hchain : elemSL hij a * elemSL hjk b =
      elemSL hjk b * elemSL hij a * elemSL hik (a * b) := by
    apply Subtype.ext
    change elemMat i j a * elemMat j k b = elemMat j k b * elemMat i j a * elemMat i k (a * b)
    simp only [elemMat, add_mul, mul_add, one_mul, mul_one,
      singleMat_mul_chain,
      singleMat_mul_eq_zero hik.symm,
      singleMat_mul_eq_zero hij.symm,
      add_zero]
    abel
  have hc1 : Commute (elemSL hik (a * b)) (elemSL hij a)⁻¹ := by
    rw [elemSL_inv]
    exact elemSL_commute hik hij hik.symm hij.symm (a * b) (-a)
  have hc2 : Commute (elemSL hik (a * b)) (elemSL hjk b)⁻¹ := by
    rw [elemSL_inv]
    exact elemSL_commute hik hjk hjk.symm hik.symm (a * b) (-b)
  calc
    elemSL hij a * elemSL hjk b * (elemSL hij a)⁻¹ * (elemSL hjk b)⁻¹
        = elemSL hjk b * elemSL hij a * (elemSL hik (a * b) * (elemSL hij a)⁻¹) *
            (elemSL hjk b)⁻¹ := by rw [hchain]; simp only [mul_assoc]
    _ = elemSL hjk b * elemSL hij a * (elemSL hij a)⁻¹ *
            (elemSL hik (a * b) * (elemSL hjk b)⁻¹) := by
          rw [hc1.eq]; simp only [mul_assoc]
    _ = elemSL hjk b * (elemSL hjk b)⁻¹ * elemSL hik (a * b) := by
          rw [hc2.eq]; simp only [mul_assoc, mul_inv_cancel_left]
    _ = elemSL hik (a * b) := by simp

private lemma elemSL_commutator_rev {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a b : ℤ) :
    elemSL hjk b * elemSL hij a * (elemSL hjk b)⁻¹ * (elemSL hij a)⁻¹ =
      elemSL hik (-(a * b)) := by
  have h := congrArg Inv.inv (elemSL_commutator hij hjk hik a b)
  simpa [mul_inv_rev, mul_assoc, elemSL_inv] using h

private lemma elemSL_mem_gamma {n N : ℕ} {i j : Fin n} (hij : i ≠ j) (c : ℤ) :
    elemSL hij (c * (N : ℤ)) ∈ Gamma n N := by
  change modNHom n N (elemSL hij (c * (N : ℤ))) = 1
  ext r s
  change ((elemMat i j (c * (N : ℤ)) r s : ℤ) : ZMod N) = (1 : Matrix (Fin n) (Fin n) (ZMod N)) r s
  simp only [elemMat_apply, Matrix.one_apply]
  by_cases hrs : r = s <;> by_cases hri : r = i <;> by_cases hsj : s = j <;>
    simp [hrs, hri, hsj]

/-! ### The six elementary root generators in `SLₙ(ℤ)` (`n ≥ 3`) -/

/-- The six elementary matrices in the upper-left `3 × 3` block of `SLₙ(ℤ)` forming a Heisenberg
hexagon with uniform exponent `N : ℤ`. -/
def slHexGen {n : ℕ} (hn : 3 ≤ n) (N : ℤ) (i : ZMod 6) :
    Matrix.SpecialLinearGroup (Fin n) ℤ :=
  let f0 : Fin n := ⟨0, by omega⟩
  let f1 : Fin n := ⟨1, by omega⟩
  let f2 : Fin n := ⟨2, by omega⟩
  have h01 : f0 ≠ f1 := by simp [f0, f1, Fin.ext_iff]
  have h02 : f0 ≠ f2 := by simp [f0, f2, Fin.ext_iff]
  have h12 : f1 ≠ f2 := by simp [f1, f2, Fin.ext_iff]
  have h10 : f1 ≠ f0 := h01.symm
  have h20 : f2 ≠ f0 := h02.symm
  have h21 : f2 ≠ f1 := h12.symm
  match i with
  | 0 => elemSL h01 (-N)
  | 1 => elemSL h02 N
  | 2 => elemSL h12 (-N)
  | 3 => elemSL h10 N
  | 4 => elemSL h20 (-N)
  | 5 => elemSL h21 N

/-- `slHexGen hn N` forms a Heisenberg hexagon in `SLₙ(ℤ)` with uniform exponent `N` whenever
`N ≠ 0`. -/
lemma slHexGen_isHeisenbergHexagon {n : ℕ} (hn : 3 ≤ n) {N : ℤ} (hN : N ≠ 0) :
    IsHeisenbergHexagon (slHexGen hn N) (fun _ => N) := by
  let f0 : Fin n := ⟨0, by omega⟩
  let f1 : Fin n := ⟨1, by omega⟩
  let f2 : Fin n := ⟨2, by omega⟩
  have h01 : f0 ≠ f1 := by simp [f0, f1, Fin.ext_iff]
  have h02 : f0 ≠ f2 := by simp [f0, f2, Fin.ext_iff]
  have h12 : f1 ≠ f2 := by simp [f1, f2, Fin.ext_iff]
  have h10 : f1 ≠ f0 := h01.symm
  have h20 : f2 ≠ f0 := h02.symm
  have h21 : f2 ≠ f1 := h12.symm
  refine ⟨?_, ?_, fun _ => hN, ⟨0, ?_⟩⟩
  · intro i
    fin_cases i
    · exact elemSL_commute h01 h02 h10 h20 (-N) N
    · exact elemSL_commute h02 h12 h21 h20 N (-N)
    · exact elemSL_commute h12 h10 h21 h01 (-N) N
    · exact elemSL_commute h10 h20 h02 h01 N (-N)
    · exact elemSL_commute h20 h21 h02 h12 (-N) N
    · exact elemSL_commute h21 h01 h10 h12 N (-N)
  · intro i
    fin_cases i
    · change elemSL h21 N * elemSL h02 N * (elemSL h21 N)⁻¹ * (elemSL h02 N)⁻¹ =
          (elemSL h01 (-N)) ^ N
      rw [elemSL_commutator_rev h02 h21 h01 N N, elemSL_zpow]
      congr 1; ring
    · change elemSL h01 (-N) * elemSL h12 (-N) * (elemSL h01 (-N))⁻¹ * (elemSL h12 (-N))⁻¹ =
          (elemSL h02 N) ^ N
      rw [elemSL_commutator h01 h12 h02 (-N) (-N), elemSL_zpow]
      congr 1; ring
    · change elemSL h02 N * elemSL h10 N * (elemSL h02 N)⁻¹ * (elemSL h10 N)⁻¹ =
          (elemSL h12 (-N)) ^ N
      rw [elemSL_commutator_rev h10 h02 h12 N N, elemSL_zpow]
      congr 1; ring
    · change elemSL h12 (-N) * elemSL h20 (-N) * (elemSL h12 (-N))⁻¹ * (elemSL h20 (-N))⁻¹ =
          (elemSL h10 N) ^ N
      rw [elemSL_commutator h12 h20 h10 (-N) (-N), elemSL_zpow]
      congr 1; ring
    · change elemSL h10 N * elemSL h21 N * (elemSL h10 N)⁻¹ * (elemSL h21 N)⁻¹ =
          (elemSL h20 (-N)) ^ N
      rw [elemSL_commutator_rev h21 h10 h20 N N, elemSL_zpow]
      congr 1; ring
    · change elemSL h20 (-N) * elemSL h01 (-N) * (elemSL h20 (-N))⁻¹ * (elemSL h01 (-N))⁻¹ =
          (elemSL h21 N) ^ N
      rw [elemSL_commutator h20 h01 h21 (-N) (-N), elemSL_zpow]
      congr 1; ring
  · have h1 := elemSL_zpow_ne_one h01 (neg_ne_zero.mpr hN) (one_ne_zero)
    simpa [slHexGen] using h1

/-- Every generator `slHexGen hn N i` has infinite order when `N ≠ 0`. -/
lemma slHexGen_inf_order {n : ℕ} (hn : 3 ≤ n) {N : ℤ} (hN : N ≠ 0) :
    ∀ i : ZMod 6, ∀ k : ℤ, k ≠ 0 → (slHexGen hn N i) ^ k ≠ 1 := by
  let f0 : Fin n := ⟨0, by omega⟩
  let f1 : Fin n := ⟨1, by omega⟩
  let f2 : Fin n := ⟨2, by omega⟩
  have h01 : f0 ≠ f1 := by simp [f0, f1, Fin.ext_iff]
  have h02 : f0 ≠ f2 := by simp [f0, f2, Fin.ext_iff]
  have h12 : f1 ≠ f2 := by simp [f1, f2, Fin.ext_iff]
  intro i k hk
  fin_cases i
  · exact elemSL_zpow_ne_one h01 (neg_ne_zero.mpr hN) hk
  · exact elemSL_zpow_ne_one h02 hN hk
  · exact elemSL_zpow_ne_one h12 (neg_ne_zero.mpr hN) hk
  · exact elemSL_zpow_ne_one h01.symm hN hk
  · exact elemSL_zpow_ne_one h02.symm (neg_ne_zero.mpr hN) hk
  · exact elemSL_zpow_ne_one h12.symm hN hk

/-! ### Corollaries for `HexagonGroup`, `Γ(N)`, and finite-index subgroups of `SLₙ(ℤ)` -/

private lemma presentedGroup_mk_eq_one {α : Type*} {rels : Set (FreeGroup α)}
    {r : FreeGroup α} (hr : r ∈ rels) :
    PresentedGroup.mk rels r = 1 :=
  (QuotientGroup.eq_one_iff r).mpr (Subgroup.subset_normalClosure hr)

/-- Any group receiving a homomorphism from `HexagonGroup m` (with all `m i ≠ 0`) that is
nontrivial on at least one generator is not diffuse. -/
theorem hexagonGroup_hom_not_diffuse {H : Type*} [Group H]
    {m : ZMod 6 → ℤ} (hm : ∀ i : ZMod 6, m i ≠ 0)
    (φ : HexagonGroup m →* H) (hφ : ∃ i : ZMod 6, φ (PresentedGroup.of i) ≠ 1) :
    ¬ Diffuse H := by
  let s : ZMod 6 → H := fun i => φ (PresentedGroup.of i)
  have hhex : IsHeisenbergHexagon s m := by
    refine ⟨?_, ?_, hm, hφ⟩
    · intro i
      have hrel : FreeGroup.of i * FreeGroup.of (i + 1) * (FreeGroup.of i)⁻¹ *
          (FreeGroup.of (i + 1))⁻¹ ∈ hexagonRelators m :=
        Or.inl ⟨i, rfl⟩
      have h1 := congrArg φ (presentedGroup_mk_eq_one hrel)
      have hcomm : s i * s (i + 1) * (s i)⁻¹ * (s (i + 1))⁻¹ = 1 := by
        simpa only [s, PresentedGroup.of, map_mul, map_inv, map_one] using h1
      show s i * s (i + 1) = s (i + 1) * s i
      calc
        s i * s (i + 1) = (s i * s (i + 1) * (s i)⁻¹ * (s (i + 1))⁻¹) * s (i + 1) * s i := by
          simp [mul_assoc]
        _ = s (i + 1) * s i := by rw [hcomm, one_mul]
    · intro i
      have hrel : FreeGroup.of (i - 1) * FreeGroup.of (i + 1) * (FreeGroup.of (i - 1))⁻¹ *
          (FreeGroup.of (i + 1))⁻¹ * (FreeGroup.of i) ^ (-m i) ∈ hexagonRelators m :=
        Or.inr ⟨i, rfl⟩
      have h1 := congrArg φ (presentedGroup_mk_eq_one hrel)
      have hprod : s (i - 1) * s (i + 1) * (s (i - 1))⁻¹ * (s (i + 1))⁻¹ * s i ^ (-m i) = 1 := by
        simpa only [s, PresentedGroup.of, map_mul, map_inv, map_zpow, map_one] using h1
      calc
        s (i - 1) * s (i + 1) * (s (i - 1))⁻¹ * (s (i + 1))⁻¹
            = (s (i - 1) * s (i + 1) * (s (i - 1))⁻¹ * (s (i + 1))⁻¹) *
                (s i ^ (-m i) * s i ^ m i) := by
              rw [← zpow_add, neg_add_cancel, zpow_zero, mul_one]
        _ = (s (i - 1) * s (i + 1) * (s (i - 1))⁻¹ * (s (i + 1))⁻¹ * s i ^ (-m i)) *
                s i ^ m i := by rw [← mul_assoc]
        _ = s i ^ m i := by rw [hprod, one_mul]
  exact heisenbergHexagon_not_diffuse hhex

/-- Any group containing a copy of the finitely presented group `HexagonGroup (fun _ => N)`
(for any nonzero integer `N`) is not diffuse. -/
theorem hexagonGroup_embed_not_diffuse {H : Type*} [Group H]
    {N : ℤ} (hN : N ≠ 0) (φ : HexagonGroup (fun _ => N) →* H)
    (hφ : Function.Injective φ) :
    ¬ Diffuse H := by
  have hhex := slHexGen_isHeisenbergHexagon (n := 3) le_rfl hN
  have hof : ∀ x : ZMod 6, FreeGroup.lift (slHexGen (n := 3) le_rfl N) (FreeGroup.of x) =
      slHexGen (n := 3) le_rfl N x := fun x => by simp
  have hrels : ∀ r ∈ hexagonRelators (fun _ => N), FreeGroup.lift (slHexGen (n := 3) le_rfl N) r = 1 := by
    intro r hr
    rcases hr with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp only [map_mul, map_inv, hof]
      rw [(hhex.comm_adj i).eq]
      simp [mul_assoc]
    · simp only [map_mul, map_inv, map_zpow, hof]
      rw [hhex.comm_dist2 i, ← zpow_add, add_neg_cancel, zpow_zero]
  let ψ : HexagonGroup (fun _ => N) →* Matrix.SpecialLinearGroup (Fin 3) ℤ :=
    PresentedGroup.toGroup hrels
  have hgen0 : PresentedGroup.of (0 : ZMod 6) ≠ (1 : HexagonGroup (fun _ => N)) := by
    intro h0
    have hψ := congrArg ψ h0
    have hne := slHexGen_inf_order (n := 3) le_rfl hN 0 1 one_ne_zero
    rw [zpow_one] at hne
    apply hne
    simpa [ψ, PresentedGroup.toGroup.of] using hψ
  have hφ0 : φ (PresentedGroup.of (0 : ZMod 6)) ≠ 1 := by
    intro heq
    apply hgen0
    exact hφ (heq.trans (map_one φ).symm)
  exact hexagonGroup_hom_not_diffuse (fun _ => hN) φ ⟨0, hφ0⟩

/-- Lift a Heisenberg hexagon in `SLₙ(ℤ)` whose generators lie in a subgroup `H` into `H`. -/
private lemma subgroup_exists_ravel_of_slHex {n : ℕ} (hn : 3 ≤ n)
    (H : Subgroup (Matrix.SpecialLinearGroup (Fin n) ℤ)) {N : ℕ} (hN : 1 ≤ N)
    (hmem : ∀ i : ZMod 6, slHexGen hn (N : ℤ) i ∈ H) :
    ∃ A : Finset H, IsRavel A ∧ A.card ≤ 920 * Nat.log 2 N + 1610 := by
  have hNZ : (N : ℤ) ≠ 0 := by omega
  have hhexSL := slHexGen_isHeisenbergHexagon hn hNZ
  have hinfSL := slHexGen_inf_order hn hNZ
  let s : ZMod 6 → H := fun i => ⟨slHexGen hn (N : ℤ) i, hmem i⟩
  have hhex : IsHeisenbergHexagon s (fun _ => (N : ℤ)) := by
    refine ⟨?_, ?_, fun _ => hNZ, ?_⟩
    · intro i
      show s i * s (i + 1) = s (i + 1) * s i
      ext r c
      simpa [s] using congrFun (congrFun (congrArg Subtype.val (hhexSL.comm_adj i).eq) r) c
    · intro i
      apply Subtype.ext
      simpa [s] using hhexSL.comm_dist2 i
    · rcases hhexSL.nontrivial with ⟨i, hi⟩
      refine ⟨i, fun h1 => hi (congrArg Subtype.val h1)⟩
  have hinf : ∀ i : ZMod 6, ∀ k : ℤ, k ≠ 0 → s i ^ k ≠ 1 := by
    intro i k hk h1
    exact hinfSL i k hk (by simpa [s] using congrArg Subtype.val h1)
  rcases heisenbergHexagon_exists_ravel hhex hinf with ⟨A, hA, hcard⟩
  have hsup : (Finset.univ.sup fun _ : ZMod 6 => ((N : ℤ)).natAbs) = N := by
    apply le_antisymm
    · exact Finset.sup_le fun _ _ => by simp
    · exact Finset.le_sup (f := fun _ : ZMod 6 => ((N : ℤ)).natAbs) (Finset.mem_univ 0)
  rw [hsup] at hcard
  exact ⟨A, hA, hcard⟩

/-- For every `n ≥ 3` and `N ≥ 1`, the principal congruence subgroup `Γ(N) ≤ SLₙ(ℤ)` contains
a ravel of cardinality at most `920 * Nat.log 2 N + 1610`. -/
theorem gamma_exists_ravel {n N : ℕ} (hn : 3 ≤ n) (hN : 1 ≤ N) :
    ∃ A : Finset (Gamma n N), IsRavel A ∧ A.card ≤ 920 * Nat.log 2 N + 1610 := by
  apply subgroup_exists_ravel_of_slHex hn (Gamma n N) hN
  let f0 : Fin n := ⟨0, by omega⟩
  let f1 : Fin n := ⟨1, by omega⟩
  let f2 : Fin n := ⟨2, by omega⟩
  have h01 : f0 ≠ f1 := by simp [f0, f1, Fin.ext_iff]
  have h02 : f0 ≠ f2 := by simp [f0, f2, Fin.ext_iff]
  have h12 : f1 ≠ f2 := by simp [f1, f2, Fin.ext_iff]
  intro i
  fin_cases i
  · simpa [slHexGen] using elemSL_mem_gamma (N := N) h01 (-1)
  · simpa [slHexGen] using elemSL_mem_gamma (N := N) h02 1
  · simpa [slHexGen] using elemSL_mem_gamma (N := N) h12 (-1)
  · simpa [slHexGen] using elemSL_mem_gamma (N := N) h01.symm 1
  · simpa [slHexGen] using elemSL_mem_gamma (N := N) h02.symm (-1)
  · simpa [slHexGen] using elemSL_mem_gamma (N := N) h12.symm 1

/-- Pigeonhole power lemma: in any finite-index subgroup `H ≤ G`, every element `g : G` has a
positive power `g ^ d ∈ H` with `1 ≤ d ≤ H.index`. -/
private lemma exists_pow_mem_of_finiteIndex {G : Type*} [Group G] (H : Subgroup G)
    [H.FiniteIndex] (g : G) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ H.index ∧ g ^ d ∈ H := by
  have hne : H.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hfin : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero (by simpa [Subgroup.index] using hne)
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  have hlt : Fintype.card (G ⧸ H) < Fintype.card (Fin (H.index + 1)) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    change H.index < H.index + 1
    omega
  obtain ⟨a, b, hab, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (H.index + 1) => ((g ^ (k : ℕ) : G) : G ⧸ H)) hlt
  have hstep : ∀ u v : Fin (H.index + 1), u.val < v.val →
      ((g ^ (u : ℕ) : G) : G ⧸ H) = ((g ^ (v : ℕ) : G) : G ⧸ H) →
      ∃ d : ℕ, 1 ≤ d ∧ d ≤ H.index ∧ g ^ d ∈ H := by
    intro u v huv heq'
    refine ⟨v.val - u.val, by omega, by omega, ?_⟩
    have hmem : (g ^ u.val)⁻¹ * g ^ v.val ∈ H := QuotientGroup.eq.mp heq'
    have hpow : (g ^ u.val)⁻¹ * g ^ v.val = g ^ (v.val - u.val) := by
      have hadd : u.val + (v.val - u.val) = v.val := by omega
      calc
        (g ^ u.val)⁻¹ * g ^ v.val = (g ^ u.val)⁻¹ * (g ^ u.val * g ^ (v.val - u.val)) := by
          rw [← pow_add, hadd]
        _ = g ^ (v.val - u.val) := by simp
    rwa [← hpow]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
  · exact hstep a b h heq
  · exact hstep b a h heq.symm

/-- For every `n ≥ 3`, every finite-index subgroup `H ≤ SLₙ(ℤ)` contains a ravel of cardinality at
most `920 * Nat.log 2 (H.index ^ 6) + 1610`. -/
theorem sl_finiteIndex_exists_ravel {n : ℕ} (hn : 3 ≤ n)
    (H : Subgroup (Matrix.SpecialLinearGroup (Fin n) ℤ)) [H.FiniteIndex] :
    ∃ A : Finset H, IsRavel A ∧ A.card ≤ 920 * Nat.log 2 (H.index ^ 6) + 1610 := by
  let f0 : Fin n := ⟨0, by omega⟩
  let f1 : Fin n := ⟨1, by omega⟩
  let f2 : Fin n := ⟨2, by omega⟩
  have h01 : f0 ≠ f1 := by simp [f0, f1, Fin.ext_iff]
  have h02 : f0 ≠ f2 := by simp [f0, f2, Fin.ext_iff]
  have h12 : f1 ≠ f2 := by simp [f1, f2, Fin.ext_iff]
  obtain ⟨d0, hd0_pos, hd0_le, hd0_mem⟩ := exists_pow_mem_of_finiteIndex H (elemSL h01 1)
  obtain ⟨d1, hd1_pos, hd1_le, hd1_mem⟩ := exists_pow_mem_of_finiteIndex H (elemSL h02 1)
  obtain ⟨d2, hd2_pos, hd2_le, hd2_mem⟩ := exists_pow_mem_of_finiteIndex H (elemSL h12 1)
  obtain ⟨d3, hd3_pos, hd3_le, hd3_mem⟩ := exists_pow_mem_of_finiteIndex H (elemSL h01.symm 1)
  obtain ⟨d4, hd4_pos, hd4_le, hd4_mem⟩ := exists_pow_mem_of_finiteIndex H (elemSL h02.symm 1)
  obtain ⟨d5, hd5_pos, hd5_le, hd5_mem⟩ := exists_pow_mem_of_finiteIndex H (elemSL h12.symm 1)
  let N : ℕ := d0 * d1 * d2 * d3 * d4 * d5
  have hN_pos : 1 ≤ N := by
    have : 0 < N := by positivity
    omega
  have hN_le : N ≤ H.index ^ 6 := by
    calc
      N = d0 * d1 * d2 * d3 * d4 * d5 := rfl
      _ ≤ H.index * H.index * H.index * H.index * H.index * H.index := by gcongr
      _ = H.index ^ 6 := by ring
  have mem_mul : ∀ {i j : Fin n} (hij : i ≠ j) {d : ℕ},
      (elemSL hij 1) ^ d ∈ H → d ∣ N → elemSL hij (N : ℤ) ∈ H := by
    intro i j hij d hd ⟨q, hq⟩
    have hpow : elemSL hij (N : ℤ) = ((elemSL hij 1) ^ d) ^ q := by
      rw [← pow_mul, elemSL_pow, hq]
      simp
    rw [hpow]
    exact H.pow_mem hd q
  have mem_neg_mul : ∀ {i j : Fin n} (hij : i ≠ j) {d : ℕ},
      (elemSL hij 1) ^ d ∈ H → d ∣ N → elemSL hij (-(N : ℤ)) ∈ H := by
    intro i j hij d hd hdvd
    rw [← elemSL_inv]
    exact H.inv_mem (mem_mul hij hd hdvd)
  have hmem : ∀ i : ZMod 6, slHexGen hn (N : ℤ) i ∈ H := by
    intro i
    fin_cases i
    · exact mem_neg_mul h01 hd0_mem ⟨d1 * d2 * d3 * d4 * d5, by simp only [N]; ring⟩
    · exact mem_mul h02 hd1_mem ⟨d0 * d2 * d3 * d4 * d5, by simp only [N]; ring⟩
    · exact mem_neg_mul h12 hd2_mem ⟨d0 * d1 * d3 * d4 * d5, by simp only [N]; ring⟩
    · exact mem_mul h01.symm hd3_mem ⟨d0 * d1 * d2 * d4 * d5, by simp only [N]; ring⟩
    · exact mem_neg_mul h02.symm hd4_mem ⟨d0 * d1 * d2 * d3 * d5, by simp only [N]; ring⟩
    · exact mem_mul h12.symm hd5_mem ⟨d0 * d1 * d2 * d3 * d4, by simp only [N]; ring⟩
  obtain ⟨A, hA, hcard⟩ := subgroup_exists_ravel_of_slHex hn H hN_pos hmem
  have hlog : Nat.log 2 N ≤ Nat.log 2 (H.index ^ 6) := Nat.log_mono_right hN_le
  exact ⟨A, hA, by omega⟩

/-- For every `n ≥ 3`, no finite-index subgroup of `SLₙ(ℤ)` is diffuse; in particular, `SLₙ(ℤ)`
is not virtually diffuse. -/
theorem sl_finiteIndex_not_diffuse {n : ℕ} (hn : 3 ≤ n)
    (H : Subgroup (Matrix.SpecialLinearGroup (Fin n) ℤ)) [H.FiniteIndex] :
    ¬ Diffuse H := by
  obtain ⟨A, hA, _⟩ := sl_finiteIndex_exists_ravel hn H
  exact not_diffuse_of_isRavel hA

end HigherRank.Proof
end
