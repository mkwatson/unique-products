module

public import Order.Flagship2.CutInvariant
public import Order.UnitGen.TreePeel

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Tree-cut invariants on `UniversalCoxeter ι` extensions

Generalizes the ray-stabilization cut machinery of `Flagship2.CutInvariant` from `D_∞` to the
`|ι|`-regular Cayley tree of `UniversalCoxeter ι`, defining the stabilized branch cuts `cutBranch`
and complement cuts `cutComp` and proving reflection invariance (`cutBranch_fixed`), block-change
invariance (`cutBranch_block_mul_of_ne`, `cutComp_block_mul`), branch submultiplicativity
(`cutBranch_dvd_cutComp_prod`), and the local width-gain inequality (`tree_cut_width_gain`).
Splitting finite ball approximations at radius `2 R_u` decouples far words via the `k[ℤⁿ]`-linear
restriction projection to obtain a uniform finite-ball divisibility bound, after which the 3-set
`relIndex` cocycle identity and vertex-`1` balance equation yield all branch relations.
-/

@[expose] public section

namespace UnitGen

open Associates Finset Flagship2.CutInvariant MonoidAlgebra

/-! ### General monotonicity and 3-set cocycle law for `relIndex` -/

section RelIndexLaws

variable {R V : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
  [AddCommGroup V] [Module R V]

private theorem nodup_append_of_disjoint {α : Type*} {X Y : List α}
    (hX : X.Nodup) (hY : Y.Nodup) (h : List.Disjoint X Y) : (X ++ Y).Nodup :=
  List.nodup_append.mpr ⟨hX, hY, fun _ ha _ hb heq ↦ h ha (heq ▸ hb)⟩

private theorem perm_append_filter_not {α : Type*} [DecidableEq α] {A A' : List α}
    (hA : A.Nodup) (hA' : A'.Nodup) (hsub : ∀ x ∈ A, x ∈ A') :
    A'.Perm (A ++ A'.filter (fun x ↦ decide (x ∉ A))) := by
  refine (List.perm_ext_iff_of_nodup hA' (nodup_append_of_disjoint hA (hA'.filter _) fun x hx hd ↦
    (of_decide_eq_true (List.mem_filter.mp hd).2) hx)).mpr fun x ↦ ?_
  simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
  by_cases hx : x ∈ A
  · exact ⟨fun _ ↦ .inl hx, fun _ ↦ hsub x hx⟩
  · exact ⟨fun h' ↦ .inr ⟨h', hx⟩, fun h ↦ h.elim (fun h' ↦ (hx h').elim) (·.1)⟩

/-- Appending vectors to the right list can only increase `relIndex`. -/
theorem relIndex_mono_right {A B C : List V} (h : flagVol (R := R) (A ++ (B ++ C)) ≠ 0) :
    relIndex (R := R) A B ≤ relIndex A (B ++ C) := by
  induction A with
  | nil => simp [relIndex]
  | cons v A ih =>
    simp only [List.cons_append, flagVol, mul_ne_zero_iff] at h
    have hvA : colGcd (R := R) v A ≠ 0 := by
      have h1 := (relIndex_factors_ne_zero (A := v :: A) (B := B ++ C)
        (by rw [List.cons_append]; simp only [flagVol]; exact mul_ne_zero h.1 h.2)).2.1
      exact (mul_ne_zero_iff.mp h1).1
    simp only [relIndex]
    have h1 : colGcd (R := R) v A ∣ colGcd v (A ++ B) :=
      colGcd_le_of_kills_imp fun _ hz ↦ (kills_append.mp hz).1
    have h2 : colGcd (R := R) v A ∣ colGcd v (A ++ (B ++ C)) :=
      colGcd_le_of_kills_imp fun _ hz ↦ (kills_append.mp hz).1
    have hle_gcd : colGcd (R := R) v (A ++ B) ≤ colGcd v (A ++ (B ++ C)) :=
      colGcd_le_of_kills_imp fun _ hz ↦ by rw [kills_append] at hz ⊢; exact ⟨hz.1, (kills_append.mp hz.2).1⟩
    have hq : Classical.choose h1 ≤ Classical.choose h2 := by
      obtain ⟨c, hc⟩ : colGcd (R := R) v A * Classical.choose h1 ≤
          colGcd (R := R) v A * Classical.choose h2 := by
        rw [← Classical.choose_spec h1, ← Classical.choose_spec h2]; exact hle_gcd
      rw [mul_assoc] at hc
      exact ⟨c, mul_left_cancel₀ hvA hc⟩
    exact mul_dvd_mul hq (ih h.2)

/-- Growing both lists can only increase `relIndex`. -/
theorem relIndex_mono {A B D C : List V} (h : flagVol (R := R) ((A ++ D) ++ (B ++ C)) ≠ 0) :
    relIndex (R := R) A B ≤ relIndex (A ++ D) (B ++ C) := by
  have h1 : flagVol (R := R) (A ++ (B ++ C)) ≠ 0 := by
    have hperm : ((A ++ D) ++ (B ++ C)).Perm ((A ++ (B ++ C)) ++ D) := by
      simpa only [List.append_assoc] using
        (List.Perm.refl A).append (List.perm_append_comm (l₁ := D) (l₂ := B ++ C))
    rw [flagVol_perm hperm, flagVol_append] at h
    exact (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).2).1
  have h2 : flagVol (R := R) ((B ++ C) ++ (A ++ D)) ≠ 0 := by
    rw [flagVol_perm List.perm_append_comm]; exact h
  exact (relIndex_mono_right h1).trans
    (relIndex_symm h1 ▸ (relIndex_mono_right h2).trans (le_of_eq (relIndex_symm h2)))

/-- **3-set cocycle identity** for `relIndex`:
`relIndex A (B ++ C) * relIndex B C = relIndex (A ++ B) C * relIndex A B`. -/
theorem relIndex_cocycle {A B C : List V} (h : flagVol (R := R) ((A ++ B) ++ C) ≠ 0) :
    relIndex (R := R) A (B ++ C) * relIndex B C = relIndex (A ++ B) C * relIndex A B := by
  have h1 := h; rw [flagVol_append, flagVol_append] at h1
  have hne_ABC : flagVol (R := R) A * flagVol B * flagVol C ≠ 0 := by
    have hAB := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h1).2).1
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hAB).2).1
      (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hAB).2).2)
      (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h1).2).2
  have heq : flagVol (R := R) (A ++ (B ++ C)) = flagVol (R := R) ((A ++ B) ++ C) := by
    rw [List.append_assoc]
  rw [flagVol_append, flagVol_append, flagVol_append, flagVol_append] at heq
  apply mul_right_cancel₀ hne_ABC
  convert heq using 1 <;> ac_rfl

/-- Submultiplicative divisibility corollary of the 3-set cocycle identity. -/
theorem relIndex_dvd_cocycle {A B C : List V} (h : flagVol (R := R) ((A ++ B) ++ C) ≠ 0) :
    relIndex (R := R) A (B ++ C) ≤ relIndex (A ++ B) C * relIndex A B := by
  rw [← relIndex_cocycle h]; exact dvd_mul_right _ _

/-- `relIndex` is monotone under inclusion of duplicate-free lists. -/
theorem relIndex_subset_le {A B A' B' : List V}
    (hA : A.Nodup) (hB : B.Nodup) (hA' : A'.Nodup) (hB' : B'.Nodup)
    (hsubA : ∀ x ∈ A, x ∈ A') (hsubB : ∀ y ∈ B, y ∈ B')
    (hne : flagVol (R := R) (A' ++ B') ≠ 0) :
    relIndex (R := R) A B ≤ relIndex A' B' := by
  classical
  have hpermA := perm_append_filter_not hA hA' hsubA
  have hpermB := perm_append_filter_not hB hB' hsubB
  rw [relIndex_perm hne hpermA hpermB]
  exact relIndex_mono (by rwa [← flagVol_perm (hpermA.append hpermB)])

end RelIndexLaws

/-! ### Module structure and stabilized tree cuts on `CoxeterExt` -/

section TreeCuts

universe u

variable {G : Type u} [Group G] {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
  (C : CoxeterExt G ι n) {k : Type*} [Field k]

/-- Type alias viewing `MonoidAlgebra k G` as a left `LaurentPoly k n`-module via `C.scalar k`. -/
abbrev CoxeterSpace (_ : CoxeterExt G ι n) (k : Type*) [Field k] := MonoidAlgebra k G

/-- Left `k[ℤⁿ]`-module structure on `CoxeterSpace C k`. -/
noncomputable instance coxeterSpaceModule : Module (LaurentPoly k n) (CoxeterSpace C k) :=
  Module.compHom (MonoidAlgebra k G) (C.scalar k)

/-- The `i`-th semilinear involution on `CoxeterSpace C k` given by left multiplication by
`C.a i`. -/
noncomputable def coxeterTurn (k : Type*) [Field k] (i : ι) :
    SemilinearTurn (LaurentPoly k n) (CoxeterSpace C k) where
  σ := C.twist (k := k) (C.a i)
  σ_inv f := C.twist_gen_involutive i f
  a := AddMonoidHom.mulLeft (MonoidAlgebra.of k G (C.a i))
  map_smul c x := by
    change MonoidAlgebra.of k G (C.a i) * (C.scalar k c * x) =
      C.scalar k (C.twist (C.a i) c) * (MonoidAlgebra.of k G (C.a i) * x)
    rw [← mul_assoc, C.of_mul_scalar, mul_assoc]
  y := monomialY k (C.sqVec i)
  y_unit := isUnit_monomialY (C.sqVec i)
  a_sq x := by
    change MonoidAlgebra.of k G (C.a i) * (MonoidAlgebra.of k G (C.a i) * x) =
      C.scalar k (monomialY k (C.sqVec i)) * x
    rw [← mul_assoc, ← map_mul, ← C.lat_sqVec i, monomialY, C.scalar_single, MonoidAlgebra.of_apply]

/-- `vec u w = of (lift w) * u` in `CoxeterSpace C k`. -/
noncomputable def vec (u : CoxeterSpace C k) (w : UniversalCoxeter ι) : CoxeterSpace C k :=
  MonoidAlgebra.of k G (C.lift w) * u

/-- `k[ℤⁿ]`-linear coordinate functional `x ↦ slice w₀ (x * v)`. -/
noncomputable def readAt (v : CoxeterSpace C k) (w₀ : UniversalCoxeter ι) :
    CoxeterSpace C k →ₗ[LaurentPoly k n] LaurentPoly k n where
  toFun x := C.slice w₀ (x * v)
  map_add' _ _ := by rw [add_mul, C.slice_add]
  map_smul' c x := by change C.slice w₀ (C.scalar k c * x * v) = c * C.slice w₀ (x * v); rw [mul_assoc, C.slice_scalar_mul]

/-- `k[ℤⁿ]`-linear restriction endomorphism on `CoxeterSpace C k`. -/
noncomputable def restrictLin (S : Set (UniversalCoxeter ι)) [DecidablePred (· ∈ S)] :
    CoxeterSpace C k →ₗ[LaurentPoly k n] CoxeterSpace C k where
  toFun x := C.restrict S x
  map_add' x y := (C.restrict S).map_add x y
  map_smul' c x := C.restrict_scalar_mul S c x

omit [Fintype ι] in
theorem readAt_vec {u v : CoxeterSpace C k} {d : LaurentPoly k n}
    (huv : u * v = C.scalar k d) (w₀ w : UniversalCoxeter ι) :
    readAt C v w₀ (vec C u w) = if w = w₀ then C.twist (C.lift w) d else 0 := by
  change C.slice w₀ (MonoidAlgebra.of k G (C.lift w) * u * v) = _
  rw [mul_assoc, huv, C.of_mul_scalar]
  exact C.slice_piece w w₀ (C.twist (C.lift w) d)

omit [Fintype ι] in
private theorem vec_injective {u : CoxeterSpace C k} (hright : C.HasRightScalarInv u) :
    Function.Injective (vec C u) := by
  obtain ⟨v, d, hd, huv⟩ := hright
  intro w₁ w₂ heq
  have h1 := congrArg (readAt C v w₁) heq
  rw [readAt_vec C huv, readAt_vec C huv, ite_eq_left rfl] at h1
  by_contra hne_w
  rw [ite_eq_right (fun h ↦ hne_w h.symm)] at h1
  exact hd ((C.twist _).injective (h1.trans (map_zero _).symm))

omit [Fintype ι] in
theorem colGcd_vec_le {u v : CoxeterSpace C k} {d : LaurentPoly k n}
    (huv : u * v = C.scalar k d) {w : UniversalCoxeter ι} {L : List (UniversalCoxeter ι)}
    (hw : w ∉ L) :
    colGcd (R := LaurentPoly k n) (vec C u w) (L.map (vec C u)) ≤
      Associates.mk (C.twist (C.lift w) d) := by
  have hkills : Kills (readAt C v w) (L.map (vec C u)) := fun _ hx ↦ by
    obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hx
    rw [readAt_vec C huv, ite_eq_right (fun (h : w' = w) ↦ hw (h ▸ hw'))]
  have h : colGcd (R := LaurentPoly k n) (vec C u w) (L.map (vec C u)) ≤
      Associates.mk (readAt C v w (vec C u w)) :=
    le_colGcd_iff.mp le_rfl (readAt C v w) hkills
  rwa [readAt_vec C huv, ite_eq_left rfl] at h

omit [Fintype ι] in
theorem flagVol_map_vec_ne_zero {u : CoxeterSpace C k} (hright : C.HasRightScalarInv u)
    {L : List (UniversalCoxeter ι)} (hL : L.Nodup) :
    flagVol (R := LaurentPoly k n) (L.map (vec C u)) ≠ 0 := by
  obtain ⟨v, d, hd, huv⟩ := hright
  induction L with
  | nil => simp [flagVol]
  | cons w t ih =>
    rw [List.nodup_cons] at hL; rw [List.map_cons, flagVol]
    have htw : C.twist (k := k) (C.lift w) d ≠ 0 := fun h0 ↦
      hd ((C.twist _).injective (h0.trans (map_zero _).symm))
    exact mul_ne_zero (ne_zero_of_dvd_ne_zero (mk_ne_zero.mpr htw) (colGcd_vec_le C huv hL.1)) (ih hL.2)

omit [Fintype ι] in
private theorem flagVol_partition_ne_zero {u : CoxeterSpace C k} (hright : C.HasRightScalarInv u)
    {P : UniversalCoxeter ι → Bool} {X Y : List (UniversalCoxeter ι)} (hX : X.Nodup) (hY : Y.Nodup)
    (hXP : ∀ x ∈ X, P x = true) (hYQ : ∀ y ∈ Y, P y = false) :
    flagVol (R := LaurentPoly k n) (X.map (vec C u) ++ Y.map (vec C u)) ≠ 0 := by
  rw [← List.map_append]
  exact flagVol_map_vec_ne_zero C hright (nodup_append_of_disjoint hX hY fun w h1 h2 ↦ by
    have := hXP w h1; have := hYQ w h2; simp_all)

private theorem flagVol_ball_filter_ne_zero (P : UniversalCoxeter ι → Bool) (N : ℕ)
    {u : CoxeterSpace C k} (hright : C.HasRightScalarInv u) :
    flagVol (R := LaurentPoly k n)
      (((coxeterBall ι N).filter P).map (vec C u) ++
       ((coxeterBall ι N).filter fun w ↦ !P w).map (vec C u)) ≠ 0 :=
  flagVol_partition_ne_zero C hright ((coxeterBall_nodup (ι := ι) N).filter _)
    ((coxeterBall_nodup (ι := ι) N).filter _)
    (fun _ h ↦ (List.mem_filter.mp h).2) (fun _ h ↦ by simpa using (List.mem_filter.mp h).2)

/-- Maximum word length of `u` (0 if `u = 0`). -/
noncomputable def wordRadius (u : CoxeterSpace C k) : ℕ := (C.wordSupp u).sup wordLen

omit [Fintype ι] in
theorem mem_wordSupp_vec {u : CoxeterSpace C k} {w z : UniversalCoxeter ι}
    (hz : z ∈ C.wordSupp (vec C u w)) : ∃ t ∈ C.wordSupp u, z = w * t := by
  have hne : C.slice z (vec C u w) ≠ 0 := C.mem_wordSupp_iff.mp hz
  rw [show vec C u w = C.piece w 1 * u by simp [vec, CoxeterExt.piece], C.slice_mul] at hne
  by_contra hall; push Not at hall; apply hne
  refine Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun t ht ↦ ?_
  have hx_eq : x = w := by
    have hne_x := C.mem_wordSupp_iff.mp hx; rw [C.slice_piece] at hne_x
    by_contra hxw; exact hne_x (ite_eq_right (Ne.symm hxw))
  subst hx_eq; rw [ite_eq_right (Ne.symm (hall t ht))]

/-- A predicate `P : UniversalCoxeter ι → Bool` is a *branch-union partition* if its value on
every non-identity word `w ≠ 1` depends only on the leading letter `(wordList w).head?`. -/
def IsBranchPartition (P : UniversalCoxeter ι → Bool) : Prop :=
  ∀ u v : UniversalCoxeter ι, u ≠ 1 → v ≠ 1 → (wordList u).head? = (wordList v).head? → P u = P v

omit [Fintype ι] in
theorem isBranchPartition_startsWith (k : ι) : IsBranchPartition (startsWith (ι := ι) k) :=
  fun _ _ _ _ h ↦ by simp [startsWith, h]

omit [Fintype ι] in
theorem isBranchPartition_not {P : UniversalCoxeter ι → Bool} (hP : IsBranchPartition P) :
    IsBranchPartition (fun w ↦ !P w) := fun u v hu hv h ↦ by simp [hP u v hu hv h]

omit [Fintype ι] in
theorem isBranchPartition_startsWith_or_one (i : ι) :
    IsBranchPartition (fun w ↦ startsWith i w || decide (w = 1)) :=
  fun _ _ hu hv h ↦ by simp [startsWith, hu, hv, h]

/-- **Uniform finite-ball bound**: for any branch-union partition `P` and right-scalar-invertible
`u` (`u * v_R = scalar d_R`), `relIndex (X · u) (Y · u)` divides the fixed finite-ball product
`∏_{x ∈ ball (2 * R_u)} twist x d_R` uniformly over all finite `X ⊆ P` and `Y ⊆ !P`. -/
theorem relIndex_dvd_ball_prod {u v : CoxeterSpace C k} {d : LaurentPoly k n}
    (hd : d ≠ 0) (huv : u * v = C.scalar k d)
    {P : UniversalCoxeter ι → Bool} (hP : IsBranchPartition P)
    {X Y : List (UniversalCoxeter ι)} (hX : X.Nodup) (hY : Y.Nodup)
    (hXP : ∀ x ∈ X, P x = true) (hYQ : ∀ y ∈ Y, P y = false) :
    relIndex (R := LaurentPoly k n) (X.map (vec C u)) (Y.map (vec C u)) ≤
      ∏ x ∈ (coxeterBall ι (2 * wordRadius C u)).toFinset,
        Associates.mk (C.twist (C.lift x) d) := by
  classical
  have hright : C.HasRightScalarInv u := ⟨v, d, hd, huv⟩
  have hdisj : List.Disjoint X Y := fun w hwX hwY ↦ by have := hXP w hwX; have := hYQ w hwY; simp_all
  let R := wordRadius C u
  let X_near := X.filter (fun x ↦ decide (wordLen x ≤ 2 * R))
  let X_far := X.filter (fun x ↦ decide (2 * R < wordLen x))
  have hpermX : X.Perm (X_near ++ X_far) := by
    refine (List.perm_ext_iff_of_nodup hX (nodup_append_of_disjoint (hX.filter _) (hX.filter _)
      fun _ ha hb ↦ by simp only [List.mem_filter, decide_eq_true_eq] at ha hb; omega)).mpr
      fun x ↦ ?_
    simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
    by_cases hle : wordLen x ≤ 2 * R
    · exact ⟨fun hx ↦ .inl ⟨hx, hle⟩, fun h ↦ h.elim (·.1) (·.1)⟩
    · exact ⟨fun hx ↦ .inr ⟨hx, by omega⟩, fun h ↦ h.elim (·.1) (·.1)⟩
  have hne_XY := flagVol_partition_ne_zero C hright hX hY hXP hYQ
  rw [relIndex_perm hne_XY (hpermX.map _) (List.Perm.refl _), List.map_append]
  let P_out : Set (UniversalCoxeter ι) := { z | R < wordLen z ∧ P z = true }
  have hfar_in : ∀ x ∈ X_far, ∀ z ∈ C.wordSupp (vec C u x), z ∈ P_out := by
    intro x hx z hz
    simp only [X_far, List.mem_filter, decide_eq_true_eq] at hx
    obtain ⟨t, ht, rfl⟩ := mem_wordSupp_vec C hz
    have ht_le : wordLen t ≤ R := Finset.le_sup (f := wordLen) ht
    have hgt : R < wordLen (x * t) := by have := wordLen_sub_le_mul x t; omega
    exact ⟨hgt, (hP (x * t) x (fun h1 ↦ by rw [h1, wordLen_one] at hgt; omega)
      (fun h1 ↦ by rw [h1, wordLen_one] at hx; omega) (head?_mul_of_wordLen_lt (by omega))).trans (hXP x hx.1)⟩
  have hY_out : ∀ y ∈ Y, ∀ z ∈ C.wordSupp (vec C u y), z ∉ P_out := by
    intro y hy z hz hzP
    obtain ⟨t, ht, rfl⟩ := mem_wordSupp_vec C hz
    have ht_le : wordLen t ≤ R := Finset.le_sup (f := wordLen) ht
    have hgt : R < wordLen (y * t) := hzP.1
    have hy_eq : y = (y * t) * t⁻¹ := by group
    have hy_pos : 0 < wordLen y := by
      have := wordLen_sub_le_mul (y * t) t⁻¹; rw [← hy_eq, wordLen_inv] at this; omega
    have hhead : (wordList y).head? = (wordList (y * t)).head? := by
      conv_lhs => rw [hy_eq]; exact head?_mul_of_wordLen_lt (by rw [wordLen_inv]; omega)
    have hPy : P y = true := (hP y (y * t) (fun h1 ↦ by rw [h1, wordLen_one] at hy_pos; omega)
      (fun h1 ↦ by rw [h1, wordLen_one] at hgt; omega) hhead).trans hzP.2
    have := hYQ y hy; simp [hPy] at this
  have hfar_one : relIndex (R := LaurentPoly k n) (X_far.map (vec C u)) (Y.map (vec C u)) = 1 := by
    have haux : ∀ L : List (UniversalCoxeter ι), (∀ x ∈ L, x ∈ X_far) → L.Nodup →
        relIndex (R := LaurentPoly k n) (L.map (vec C u)) (Y.map (vec C u)) = 1 := by
      intro L hsub hL
      induction L with
      | nil => rfl
      | cons w t ih =>
        rw [List.nodup_cons] at hL
        have hsub_t : ∀ x ∈ t, x ∈ X_far := fun x hx ↦ hsub x (List.mem_cons_of_mem w hx)
        have hLt_ne := flagVol_partition_ne_zero C hright (List.nodup_cons.mpr hL) hY
          (fun x hx ↦ hXP x (List.mem_of_mem_filter (hsub x hx))) hYQ
        have hgcd : colGcd (R := LaurentPoly k n) (vec C u w) (t.map (vec C u) ++ Y.map (vec C u)) =
            colGcd (R := LaurentPoly k n) (vec C u w) (t.map (vec C u)) := by
          apply le_antisymm
          · refine le_colGcd_iff.mpr fun l hl ↦ ?_
            let l' := l.comp (restrictLin C P_out)
            have hl' : Kills l' (t.map (vec C u) ++ Y.map (vec C u)) := kills_append.mpr
              ⟨fun _ hz ↦ by
                obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
                change l (C.restrict P_out (vec C u x)) = 0
                rw [C.restrict_eq_self (hfar_in x (hsub_t x hx))]; exact hl _ (List.mem_map_of_mem hx),
               fun _ hz ↦ by
                obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
                change l (C.restrict P_out (vec C u y)) = 0
                rw [C.restrict_eq_zero (hY_out y hy), map_zero]⟩
            have hle : colGcd (R := LaurentPoly k n) (vec C u w) (t.map (vec C u) ++ Y.map (vec C u)) ≤
                Associates.mk (l' (vec C u w)) := le_colGcd_iff.mp le_rfl l' hl'
            change _ ≤ Associates.mk (l (C.restrict P_out (vec C u w))) at hle
            rwa [C.restrict_eq_self (hfar_in w (hsub w List.mem_cons_self))] at hle
          · exact colGcd_le_of_kills_imp fun _ hl ↦ (kills_append.mp hl).1
        rw [List.map_cons, relIndex_extend hLt_ne hgcd, ih hsub_t hL.2]
    exact haux X_far (fun _ hx ↦ hx) (hX.filter _)
  have hnear_dvd : ∀ L : List (UniversalCoxeter ι), L.Nodup → (∀ x ∈ L, x ∉ X_far ∧ x ∉ Y) →
      relIndex (R := LaurentPoly k n) ((L.map (vec C u)) ++ X_far.map (vec C u)) (Y.map (vec C u)) ≤
        (L.map fun x ↦ Associates.mk (C.twist (C.lift x) d)).prod := by
    intro L hL hdisjL
    induction L with
    | nil => simp [hfar_one]
    | cons x t ih =>
      rw [List.nodup_cons] at hL
      rw [List.map_cons, List.cons_append, relIndex, List.map_cons, List.prod_cons]
      have hx_notmem : x ∉ t ++ X_far ++ Y := by
        simp only [List.mem_append, not_or]
        exact ⟨⟨hL.1, (hdisjL x List.mem_cons_self).1⟩, (hdisjL x List.mem_cons_self).2⟩
      have hdiv : colGcd (R := LaurentPoly k n) (vec C u x) (t.map (vec C u) ++ X_far.map (vec C u)) ∣
          colGcd (R := LaurentPoly k n) (vec C u x) ((t.map (vec C u) ++ X_far.map (vec C u)) ++ Y.map (vec C u)) :=
        colGcd_le_of_kills_imp fun _ hz ↦ (kills_append.mp hz).1
      have hfac_le : Classical.choose hdiv ≤ Associates.mk (C.twist (C.lift x) d) :=
        le_trans ⟨_, (Classical.choose_spec hdiv).trans (mul_comm _ _)⟩
          (by rw [← List.map_append, ← List.map_append]; exact colGcd_vec_le C huv hx_notmem)
      exact mul_dvd_mul hfac_le (ih hL.2 fun y hy ↦ hdisjL y (List.mem_cons_of_mem x hy))
  have hstep := hnear_dvd X_near (hX.filter _) fun x hx ↦ by
    simp only [X_near, X_far, List.mem_filter, decide_eq_true_eq] at hx ⊢
    exact ⟨fun _ ↦ by omega, fun hY_mem ↦ hdisj hx.1 hY_mem⟩
  refine hstep.trans ?_
  rw [← List.prod_toFinset _ (hX.filter _)]
  exact Finset.prod_dvd_prod_of_subset _ _ _ fun x hx ↦ by
    rw [List.mem_toFinset] at hx ⊢; rw [mem_coxeterBall_iff]
    exact of_decide_eq_true (List.mem_filter.mp hx).2

/-! ### Stabilized tree cuts and sandwich theorem -/

/-- Finite-ball cut approximation at radius `N` for partition `P`. -/
noncomputable def cutApprox (P : UniversalCoxeter ι → Bool) (u : CoxeterSpace C k) (N : ℕ) :
    Associates (LaurentPoly k n) :=
  relIndex (R := LaurentPoly k n)
    (((coxeterBall ι N).filter P).map (vec C u))
    (((coxeterBall ι N).filter fun w ↦ !P w).map (vec C u))

theorem cutApprox_mono (P : UniversalCoxeter ι → Bool) {u : CoxeterSpace C k}
    (hright : C.HasRightScalarInv u) : Monotone (cutApprox C P u) := by
  intro N M hNM
  have hvec_inj := vec_injective C hright
  have hsub : ∀ Q : UniversalCoxeter ι → Bool, ∀ z ∈ ((coxeterBall ι N).filter Q).map (vec C u),
      z ∈ ((coxeterBall ι M).filter Q).map (vec C u) := fun Q _ hz ↦ by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    rw [List.mem_filter, mem_coxeterBall_iff] at hw
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨(mem_coxeterBall_iff M w).mpr (hw.1.trans hNM), hw.2⟩)
  exact relIndex_subset_le
    (((coxeterBall_nodup (ι := ι) N).filter _).map hvec_inj)
    (((coxeterBall_nodup (ι := ι) N).filter _).map hvec_inj)
    (((coxeterBall_nodup (ι := ι) M).filter _).map hvec_inj)
    (((coxeterBall_nodup (ι := ι) M).filter _).map hvec_inj)
    (hsub P) (hsub fun w ↦ !P w) (flagVol_ball_filter_ne_zero C P M hright)

theorem exists_cut_stable {P : UniversalCoxeter ι → Bool} (hP : IsBranchPartition P)
    {u : CoxeterSpace C k} (hright : C.HasRightScalarInv u) :
    ∃ N, ∀ M ≥ N, cutApprox C P u M = cutApprox C P u N := by
  have ⟨v, d, hd, huv⟩ := hright
  let B := ∏ x ∈ (coxeterBall ι (2 * wordRadius C u)).toFinset, Associates.mk (C.twist (C.lift x) d)
  have hB : B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ ↦
    mk_ne_zero.mpr fun h0 ↦ hd ((C.twist _).injective (h0.trans (map_zero _).symm))
  exact associates_stabilize (cutApprox C P u) (cutApprox_mono C P hright) hB fun N ↦
    relIndex_dvd_ball_prod C hd huv hP ((coxeterBall_nodup (ι := ι) N).filter _)
      ((coxeterBall_nodup (ι := ι) N).filter _)
      (fun _ h ↦ (List.mem_filter.mp h).2) (fun _ h ↦ by simpa using (List.mem_filter.mp h).2)

/-- Stabilization radius for `cutApprox C P u`. -/
noncomputable def cutRadius (P : UniversalCoxeter ι → Bool) (u : CoxeterSpace C k) : ℕ :=
  letI := Classical.dec (IsBranchPartition P ∧ C.HasRightScalarInv u)
  if h : IsBranchPartition P ∧ C.HasRightScalarInv u then Classical.choose (exists_cut_stable C h.1 h.2)
  else 0

/-- The stabilized tree-cut invariant `cut C P u ∈ Associates (LaurentPoly k n)`. -/
noncomputable def cut (P : UniversalCoxeter ι → Bool) (u : CoxeterSpace C k) :
    Associates (LaurentPoly k n) :=
  cutApprox C P u (cutRadius C P u)

theorem cutApprox_eq_cut {P : UniversalCoxeter ι → Bool} (hP : IsBranchPartition P)
    {u : CoxeterSpace C k} (hright : C.HasRightScalarInv u) {N : ℕ}
    (hN : cutRadius C P u ≤ N) : cutApprox C P u N = cut C P u := by
  unfold cut cutRadius at *
  simp only [dite_eq_left (⟨hP, hright⟩ : IsBranchPartition P ∧ C.HasRightScalarInv u)] at *
  exact Classical.choose_spec (exists_cut_stable C hP hright) N hN

theorem cut_ne_zero {P : UniversalCoxeter ι → Bool} {u : CoxeterSpace C k}
    (hright : C.HasRightScalarInv u) : cut C P u ≠ 0 :=
  (relIndex_factors_ne_zero (flagVol_ball_filter_ne_zero C P (cutRadius C P u) hright)).1

/-- **Sandwich lemma**: any duplicate-free finite lists `X ⊆ P` and `Y ⊆ !P` containing the
`cutRadius`-ball slices have `relIndex (X · u) (Y · u) = cut C P u`. -/
theorem relIndex_eq_cut {P : UniversalCoxeter ι → Bool} (hP : IsBranchPartition P)
    {u : CoxeterSpace C k} (hright : C.HasRightScalarInv u)
    {X Y : List (UniversalCoxeter ι)} (hX : X.Nodup) (hY : Y.Nodup)
    (hXP : ∀ x ∈ X, P x = true) (hYQ : ∀ y ∈ Y, P y = false)
    (hX_cov : ∀ x, wordLen x ≤ cutRadius C P u → P x = true → x ∈ X)
    (hY_cov : ∀ y, wordLen y ≤ cutRadius C P u → P y = false → y ∈ Y) :
    relIndex (R := LaurentPoly k n) (X.map (vec C u)) (Y.map (vec C u)) = cut C P u := by
  classical
  have hvec_inj := vec_injective C hright
  let N := cutRadius C P u
  let M := max N ((X.toFinset ∪ Y.toFinset).sup wordLen)
  have hlo : cut C P u ≤ relIndex (R := LaurentPoly k n) (X.map (vec C u)) (Y.map (vec C u)) :=
    relIndex_subset_le (((coxeterBall_nodup (ι := ι) N).filter _).map hvec_inj)
      (((coxeterBall_nodup (ι := ι) N).filter _).map hvec_inj) (hX.map hvec_inj) (hY.map hvec_inj)
      (fun _ hz ↦ by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz; rw [List.mem_filter, mem_coxeterBall_iff] at hx
        exact List.mem_map_of_mem (hX_cov x hx.1 hx.2))
      (fun _ hz ↦ by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz; rw [List.mem_filter, mem_coxeterBall_iff] at hy
        exact List.mem_map_of_mem (hY_cov y hy.1 (by simpa using hy.2)))
      (flagVol_partition_ne_zero C hright hX hY hXP hYQ)
  have hhi : relIndex (R := LaurentPoly k n) (X.map (vec C u)) (Y.map (vec C u)) ≤ cut C P u := by
    rw [← cutApprox_eq_cut C hP hright (le_max_left N _)]
    exact relIndex_subset_le (hX.map hvec_inj) (hY.map hvec_inj)
      (((coxeterBall_nodup (ι := ι) M).filter _).map hvec_inj)
      (((coxeterBall_nodup (ι := ι) M).filter _).map hvec_inj)
      (fun _ hz ↦ by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
        exact List.mem_map_of_mem (List.mem_filter.mpr
          ⟨(mem_coxeterBall_iff M x).mpr ((Finset.le_sup (f := wordLen)
            (Finset.mem_union_left _ (List.mem_toFinset.mpr hx))).trans (le_max_right _ _)), hXP x hx⟩))
      (fun _ hz ↦ by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
        exact List.mem_map_of_mem (List.mem_filter.mpr
          ⟨(mem_coxeterBall_iff M y).mpr ((Finset.le_sup (f := wordLen)
            (Finset.mem_union_right _ (List.mem_toFinset.mpr hy))).trans (le_max_right _ _)),
            by simp [hYQ y hy]⟩))
      (flagVol_ball_filter_ne_zero C P M hright)
  exact le_antisymm hhi hlo

/-! ### Units, single-coset elements, scalar invariance, and branch cuts -/

theorem cut_compl {P : UniversalCoxeter ι → Bool} (hP : IsBranchPartition P)
    {u : CoxeterSpace C k} (hright : C.HasRightScalarInv u) :
    cut C (fun w ↦ !P w) u = cut C P u := by
  let N := max (cutRadius C P u) (cutRadius C (fun w ↦ !P w) u)
  rw [← cutApprox_eq_cut C (isBranchPartition_not hP) hright (le_max_right _ _),
    ← cutApprox_eq_cut C hP hright (le_max_left _ _)]
  unfold cutApprox
  have hnot : (fun w ↦ !!P w) = P := funext fun w ↦ Bool.not_not (P w)
  rw [hnot]
  exact relIndex_symm (flagVol_partition_ne_zero C hright ((coxeterBall_nodup (ι := ι) N).filter _)
    ((coxeterBall_nodup (ι := ι) N).filter _)
    (fun _ h ↦ (List.mem_filter.mp h).2) (fun _ h ↦ by simpa using (List.mem_filter.mp h).2) (P := fun w ↦ !P w))

theorem cut_eq_one_of_isUnit {P : UniversalCoxeter ι → Bool} (hP : IsBranchPartition P)
    {u : CoxeterSpace C k} (hu : IsUnit u) : cut C P u = 1 := by
  obtain ⟨x, rfl⟩ := hu
  have hdvd := relIndex_dvd_ball_prod C one_ne_zero
    (show (x.val : CoxeterSpace C k) * (x⁻¹ : (CoxeterSpace C k)ˣ).val = C.scalar k 1 by simp) hP
    ((coxeterBall_nodup (ι := ι) (cutRadius C P x.val)).filter P)
    ((coxeterBall_nodup (ι := ι) (cutRadius C P x.val)).filter fun w ↦ !P w)
    (fun _ hw ↦ (List.mem_filter.mp hw).2) (fun _ hw ↦ by simpa using (List.mem_filter.mp hw).2)
  rw [show (∏ y ∈ (coxeterBall ι (2 * wordRadius C x.val)).toFinset,
    Associates.mk (C.twist (C.lift y) (1 : LaurentPoly k n))) = 1 by simp [map_one]] at hdvd
  exact le_antisymm hdvd (one_dvd _)

theorem cut_scalar_mul {P : UniversalCoxeter ι → Bool} (hP : IsBranchPartition P)
    {u : CoxeterSpace C k} (hright : C.HasRightScalarInv u) {f : LaurentPoly k n} (hf : f ≠ 0) :
    cut C P (C.scalar k f * u) = cut C P u := by
  have hright' := C.hasRightScalarInv_scalar_mul hright hf
  let N := max (cutRadius C P u) (cutRadius C P (C.scalar k f * u))
  rw [← cutApprox_eq_cut C hP hright' (le_max_right _ _),
    ← cutApprox_eq_cut C hP hright (le_max_left _ _)]
  have hann : ∀ L : List (UniversalCoxeter ι),
      AnnEquiv (LaurentPoly k n) (L.map (vec C (C.scalar k f * u))) (L.map (vec C u)) := fun L l ↦ by
    simp only [Kills, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun w _ ↦ ?_
    have hvec : vec C (C.scalar k f * u) w = C.twist (C.lift w) f • vec C u w := by
      change MonoidAlgebra.of k G (C.lift w) * (C.scalar k f * u) =
        C.scalar k (C.twist (C.lift w) f) * (MonoidAlgebra.of k G (C.lift w) * u)
      rw [← mul_assoc, C.of_mul_scalar, mul_assoc]
    have htw_ne : C.twist (k := k) (C.lift w) f ≠ 0 := fun h0 ↦
      hf ((C.twist _).injective (h0.trans (map_zero _).symm))
    rw [hvec, map_smul, smul_eq_mul, mul_eq_zero]; simp [htw_ne]
  exact relIndex_congr (flagVol_ball_filter_ne_zero C P N hright')
    (flagVol_ball_filter_ne_zero C P N hright) (hann _) (hann _)

theorem cut_eq_one_of_isSingleCoset {P : UniversalCoxeter ι → Bool} (hP : IsBranchPartition P)
    {u : CoxeterSpace C k} (hs : C.IsSingleCoset u) (hne : u ≠ 0) : cut C P u = 1 := by
  obtain ⟨w, hw⟩ := hs
  have hu : u = C.scalar k (C.slice w u) * MonoidAlgebra.of k G (C.lift w) :=
    C.eq_piece_of_isSingleCoset hw
  have hslice_ne : C.slice w u ≠ 0 := fun h0 ↦ by rw [h0, map_zero, zero_mul] at hu; exact hne hu
  have hunit : IsUnit (MonoidAlgebra.of k G (C.lift w) : CoxeterSpace C k) :=
    ⟨⟨MonoidAlgebra.of k G (C.lift w), MonoidAlgebra.of k G (C.lift w)⁻¹,
      by rw [← map_mul, mul_inv_cancel, map_one], by rw [← map_mul, inv_mul_cancel, map_one]⟩, rfl⟩
  have hright_unit : C.HasRightScalarInv (MonoidAlgebra.of k G (C.lift w) : CoxeterSpace C k) :=
    ⟨MonoidAlgebra.of k G (C.lift w)⁻¹, 1, one_ne_zero, by rw [← map_mul, mul_inv_cancel, map_one, map_one]⟩
  rw [hu, cut_scalar_mul C hP hright_unit hslice_ne]
  exact cut_eq_one_of_isUnit C hP hunit

/-- Branch cut `cutBranch i u = cut_{T_i, {1} ∪ T_{\neq i}}(u)`. -/
noncomputable def cutBranch (i : ι) (u : CoxeterSpace C k) : Associates (LaurentPoly k n) :=
  cut C (startsWith i) u

/-- Complement cut `cutComp i u = cut_{{1} ∪ T_i, T_{\neq i}}(u)`. -/
noncomputable def cutComp (i : ι) (u : CoxeterSpace C k) : Associates (LaurentPoly k n) :=
  cut C (fun w ↦ startsWith i w || decide (w = 1)) u

theorem cutBranch_ne_zero (i : ι) {u : CoxeterSpace C k} (hright : C.HasRightScalarInv u) :
    cutBranch C i u ≠ 0 := cut_ne_zero C hright

theorem cutComp_ne_zero (i : ι) {u : CoxeterSpace C k} (hright : C.HasRightScalarInv u) :
    cutComp C i u ≠ 0 := cut_ne_zero C hright

/-- **Reflection invariance of branch cuts**: `act (C.twist (C.a i)) (cutBranch i u) = cutBranch i u`. -/
theorem cutBranch_fixed (i : ι) {u : CoxeterSpace C k} (hright : C.HasRightScalarInv u) :
    act (C.twist (k := k) (C.a i)) (cutBranch C i u) = cutBranch C i u := by
  let N := max (cutRadius C (startsWith i) u) (cutRadius C (fun w ↦ !startsWith i w) u) + 1
  let X := (coxeterBall ι N).filter (startsWith i)
  let Y := (coxeterBall ι N).filter fun w ↦ !startsWith i w
  have hne := flagVol_ball_filter_ne_zero C (startsWith i) N hright
  have hrel_eq : relIndex (R := LaurentPoly k n) (X.map (vec C u)) (Y.map (vec C u)) = cutBranch C i u :=
    cutApprox_eq_cut C (isBranchPartition_startsWith i) hright (by omega)
  rw [← hrel_eq]
  change act (coxeterTurn C k i).σ _ = _
  rw [← (coxeterTurn C k i).relIndex_map hne]
  let X' := X.map (universalGen i * ·)
  let Y' := Y.map (universalGen i * ·)
  have hX'_nodup : X'.Nodup := ((coxeterBall_nodup (ι := ι) N).filter _).map (mul_right_injective _)
  have hY'_nodup : Y'.Nodup := ((coxeterBall_nodup (ι := ι) N).filter _).map (mul_right_injective _)
  have hswap : ∀ w : UniversalCoxeter ι, startsWith i (universalGen i * w) = !startsWith i w := fun w ↦ by
    cases hw : wordList w with
    | nil => obtain rfl : w = 1 := wordList_injective (by rw [hw, wordList_one]); simp [startsWith]
    | cons j t =>
      by_cases hij : i = j
      · subst hij
        have ht_ne : t.head? ≠ some i := by
          cases t with
          | nil => simp
          | cons k t' => simp [(List.isChain_cons_cons.mp (hw ▸ wordList_isChain w)).1.symm]
        simp [startsWith, hw, wordList_gen_mul_of_head hw, ht_ne]
      · rw [startsWith, wordList_gen_mul_of_head_ne (by simp [hw, Ne.symm hij]), startsWith, hw]
        simp [Ne.symm hij]
  have hX'_P : ∀ x ∈ X', (!startsWith i x) = true := fun x hx ↦ by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx; rw [hswap, Bool.not_not]; exact (List.mem_filter.mp hw).2
  have hY'_Q : ∀ y ∈ Y', (!startsWith i y) = false := fun y hy ↦ by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy; rw [hswap, Bool.not_not]; simpa using (List.mem_filter.mp hw).2
  have hsq_gen : ∀ w, universalGen i * (universalGen i * w) = w := fun w ↦ by
    rw [← mul_assoc, universalGen_mul_self, one_mul]
  have hcov : ∀ {L : List (UniversalCoxeter ι)} {b : Bool} (x : UniversalCoxeter ι),
      L = (coxeterBall ι N).filter (fun w ↦ startsWith i w == b) →
      wordLen x ≤ cutRadius C (fun w ↦ !startsWith i w) u → (!startsWith i x) = b →
      x ∈ L.map (universalGen i * ·) := fun {L b} x hL hxlen hxb ↦ by
    rw [hL]
    refine List.mem_map.mpr ⟨universalGen i * x, List.mem_filter.mpr ⟨(mem_coxeterBall_iff N _).mpr ?_, ?_⟩,
      hsq_gen x⟩
    · have := wordLen_mul_le (universalGen i) x; rw [wordLen_gen] at this; omega
    · simp [hswap, hxb]
  have hne' := flagVol_partition_ne_zero C hright hX'_nodup hY'_nodup hX'_P hY'_Q
  have hne_map : flagVol (R := LaurentPoly k n)
      ((X.map (vec C u)).map (coxeterTurn C k i).a ++ (Y.map (vec C u)).map (coxeterTurn C k i).a) ≠ 0 := by
    rw [← List.map_append, (coxeterTurn C k i).flagVol_map]; exact (coxeterTurn C k i).act_ne_zero hne
  have hann_turn : ∀ L : List (UniversalCoxeter ι),
      AnnEquiv (LaurentPoly k n) ((L.map (vec C u)).map (coxeterTurn C k i).a)
        ((L.map (universalGen i * ·)).map (vec C u)) := fun L l ↦ by
    simp only [Kills, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun w _ ↦ ?_
    by_cases hhead : (wordList w).head? = some i
    · cases hw : wordList w with
      | nil => simp [hw] at hhead
      | cons j t =>
        have hji : j = i := by simpa [hw] using hhead
        subst j
        have hveq : (coxeterTurn C k i).a (vec C u w) =
            monomialY k (C.sqVec i) • vec C u (universalGen i * w) := by
          change MonoidAlgebra.of k G (C.a i) * (MonoidAlgebra.of k G (C.lift w) * u) =
            C.scalar k (monomialY k (C.sqVec i)) * (MonoidAlgebra.of k G (C.lift (universalGen i * w)) * u)
          rw [← mul_assoc, ← map_mul, C.lift_gen_mul_of_head hw, map_mul, monomialY,
            C.scalar_single, MonoidAlgebra.of_apply, mul_assoc]
        rw [hveq, map_smul, smul_eq_mul, mul_eq_zero]; simp [monomialY_ne_zero]
    · have hveq : (coxeterTurn C k i).a (vec C u w) = vec C u (universalGen i * w) := by
        change MonoidAlgebra.of k G (C.a i) * (MonoidAlgebra.of k G (C.lift w) * u) =
          MonoidAlgebra.of k G (C.lift (universalGen i * w)) * u
        rw [← mul_assoc, ← map_mul, C.lift_gen_mul_of_head_ne hhead]
      rw [hveq]
  rw [relIndex_congr hne_map hne' (hann_turn X) (hann_turn Y),
    relIndex_eq_cut C (isBranchPartition_not (isBranchPartition_startsWith i)) hright
      hX'_nodup hY'_nodup hX'_P hY'_Q
      (fun x hxlen hxP ↦ hcov x (by simp [X]) hxlen hxP)
      (fun y hylen hyQ ↦ hcov y (by simp [Y]) hylen hyQ),
    cut_compl C (isBranchPartition_startsWith i) hright]
  exact hrel_eq.symm

/-! ### Block-change invariance on right-`s_i`-closed partitions -/

private noncomputable def pairedBall (i : ι) (P : UniversalCoxeter ι → Bool) (b : Bool) (N : ℕ) :
    List (UniversalCoxeter ι) :=
  ((coxeterBall ι (N + 1)).filter fun w ↦
    P w == b && decide ((wordList w).getLast? ≠ some i)).flatMap fun w ↦ [w, w * universalGen i]

private theorem pairedBall_nodup (i : ι) (P : UniversalCoxeter ι → Bool) (b : Bool) (N : ℕ) :
    (pairedBall i P b N).Nodup := by
  unfold pairedBall; rw [List.nodup_flatMap]
  refine ⟨fun w _ ↦ ?_, ((coxeterBall_nodup (ι := ι) (N + 1)).filter _).imp_of_mem
    fun {w₁ w₂} hw₁ hw₂ hne x hx₁ hx₂ ↦ ?_⟩
  · have hne : w ≠ w * universalGen i := fun h ↦ by
      have : universalGen i = 1 := mul_left_cancel (h.symm.trans (mul_one w).symm)
      have := congrArg wordLen this; simp at this
    simp [hne]
  · simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw₁ hw₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
    · exact hne h
    · exact hw₁.2.2 (by rw [h, wordList_mul_gen_of_last_ne hw₂.2.2, List.getLast?_concat])
    · exact hw₂.2.2 (by rw [← h, wordList_mul_gen_of_last_ne hw₁.2.2, List.getLast?_concat])
    · exact hne (mul_right_cancel h)

private theorem pairedBall_mem_pred (i : ι) {P : UniversalCoxeter ι → Bool}
    (hright_inv : ∀ w, P (w * universalGen i) = P w) (b : Bool) (N : ℕ) :
    ∀ w ∈ pairedBall i P b N, P w = b := fun w hw ↦ by
  simp only [pairedBall, List.mem_flatMap, List.mem_filter, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with ⟨x, ⟨_, hPx, _⟩, rfl | rfl⟩
  · exact hPx
  · rw [hright_inv, hPx]

private theorem pairedBall_covers (i : ι) {P : UniversalCoxeter ι → Bool}
    (hright_inv : ∀ w, P (w * universalGen i) = P w) (b : Bool) (N : ℕ) :
    ∀ w, wordLen w ≤ N → P w = b → w ∈ pairedBall i P b N := by
  intro w hlen hPw
  simp only [pairedBall, List.mem_flatMap, List.mem_filter, mem_coxeterBall_iff,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
  by_cases hlast : (wordList w).getLast? = some i
  · obtain ⟨p, hp⟩ := List.getLast?_eq_some_iff.mp hlast
    let w' := w * universalGen i
    have hw'_list : wordList w' = p := wordList_mul_gen_of_last hp
    have hw'_last : (wordList w').getLast? ≠ some i := by
      rw [hw'_list]; intro hsome
      obtain ⟨q, hq⟩ := List.getLast?_eq_some_iff.mp hsome
      have hchain : (q ++ [i] ++ [i]).IsChain (· ≠ ·) := by
        rw [← hq, ← hp]; exact wordList_isChain w
      exact (List.isChain_append.mp hchain).2.2 i
        (by rw [List.getLast?_concat]; rfl) i (by simp) rfl
    have hw'_len : wordLen w' ≤ N + 1 := by
      have : wordLen w = p.length + 1 := by rw [wordLen, hp, List.length_append, List.length_singleton]
      rw [wordLen, hw'_list]; omega
    exact ⟨w', ⟨hw'_len, by rw [hright_inv, hPw], hw'_last⟩,
      .inr (by dsimp [w']; rw [mul_assoc, universalGen_mul_self, mul_one])⟩
  · exact ⟨w, ⟨by omega, hPw, hlast⟩, .inl rfl⟩

omit [Fintype ι] in
private theorem annEquiv_paired_block (i : ι) {f g : LaurentPoly k n}
    (hΔ : blockDelta (C.sigma (C.a i)) (C.sqVec i) f g ≠ 0)
    (u : CoxeterSpace C k) (L : List (UniversalCoxeter ι))
    (hL : ∀ w ∈ L, (wordList w).getLast? ≠ some i) :
    AnnEquiv (LaurentPoly k n)
      ((L.flatMap fun w ↦ [w, w * universalGen i]).map (vec C (C.block i f g * u)))
      ((L.flatMap fun w ↦ [w, w * universalGen i]).map (vec C u)) := by
  intro l
  simp only [Kills, List.mem_map, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  have hvecs : ∀ w ∈ L,
      vec C (C.block i f g * u) w =
        C.twist (C.lift w) f • vec C u w + C.twist (C.lift w) g • vec C u (w * universalGen i) ∧
      vec C (C.block i f g * u) (w * universalGen i) =
        C.twist (C.lift w) (monomialY k (C.sqVec i) * flipPoly (C.sigma (C.a i)) g) • vec C u w +
        C.twist (C.lift w) (flipPoly (C.sigma (C.a i)) f) • vec C u (w * universalGen i) := by
    intro w hw
    have hlift : C.lift (w * universalGen i) = C.lift w * C.a i := C.lift_mul_gen_of_last_ne (hL w hw)
    constructor
    · change MonoidAlgebra.of k G (C.lift w) *
          ((C.scalar k f + C.scalar k g * MonoidAlgebra.of k G (C.a i)) * u) =
        C.scalar k (C.twist (C.lift w) f) * (MonoidAlgebra.of k G (C.lift w) * u) +
        C.scalar k (C.twist (C.lift w) g) * (MonoidAlgebra.of k G (C.lift (w * universalGen i)) * u)
      rw [add_mul, mul_add]
      congr 1
      · rw [← mul_assoc, C.of_mul_scalar, mul_assoc]
      · rw [← mul_assoc, ← mul_assoc, C.of_mul_scalar, mul_assoc, mul_assoc,
          ← mul_assoc (MonoidAlgebra.of k G (C.lift w)), ← map_mul, ← hlift]
    · change MonoidAlgebra.of k G (C.lift (w * universalGen i)) *
          ((C.scalar k f + C.scalar k g * MonoidAlgebra.of k G (C.a i)) * u) = _
      rw [hlift, add_mul, mul_add, map_mul]
      have ht1 : MonoidAlgebra.of k G (C.lift w) * MonoidAlgebra.of k G (C.a i) * (C.scalar k f * u) =
          C.twist (C.lift w) (flipPoly (C.sigma (C.a i)) f) • vec C u (w * universalGen i) := by
        change _ = C.scalar k (C.twist (C.lift w) (C.twist (C.a i) f)) *
          (MonoidAlgebra.of k G (C.lift (w * universalGen i)) * u)
        rw [← C.twist_mul, ← map_mul, ← mul_assoc, C.of_mul_scalar, mul_assoc, hlift]
      have ht2 : MonoidAlgebra.of k G (C.lift w) * MonoidAlgebra.of k G (C.a i) *
            (C.scalar k g * MonoidAlgebra.of k G (C.a i) * u) =
          C.twist (C.lift w) (monomialY k (C.sqVec i) * flipPoly (C.sigma (C.a i)) g) • vec C u w := by
        change _ = C.scalar k (C.twist (C.lift w) (monomialY k (C.sqVec i) * C.twist (C.a i) g)) *
            (MonoidAlgebra.of k G (C.lift w) * u)
        have haa : MonoidAlgebra.of k G (C.a i) * (C.scalar k g * MonoidAlgebra.of k G (C.a i)) =
            C.scalar k (monomialY k (C.sqVec i) * C.twist (C.a i) g) := by
          rw [← mul_assoc, C.of_mul_scalar, mul_assoc, ← map_mul, ← C.lat_sqVec i,
            MonoidAlgebra.of_apply, ← C.scalar_single (C.sqVec i) 1, ← map_mul, mul_comm, monomialY]
        rw [mul_assoc (MonoidAlgebra.of k G (C.lift w)), ← mul_assoc (MonoidAlgebra.of k G (C.a i)),
          mul_assoc (MonoidAlgebra.of k G (C.a i)) _ u, ← mul_assoc _ _ u, haa, ← mul_assoc,
          C.of_mul_scalar, mul_assoc]
      rw [ht1, ht2, add_comm]
  constructor <;> rintro h _ ⟨y, ⟨w, hw, hy⟩, rfl⟩
  · obtain ⟨hv1, hv2⟩ := hvecs w hw
    have h1 : l (vec C (C.block i f g * u) w) = 0 := h _ ⟨w, ⟨w, hw, .inl rfl⟩, rfl⟩
    have h2 : l (vec C (C.block i f g * u) (w * universalGen i)) = 0 :=
      h _ ⟨w * universalGen i, ⟨w, hw, .inr rfl⟩, rfl⟩
    rw [hv1, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1
    rw [hv2, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h2
    have hΔw : C.twist (k := k) (C.lift w) (blockDelta (C.sigma (C.a i)) (C.sqVec i) f g) ≠ 0 :=
      fun h0 ↦ hΔ ((C.twist _).injective (h0.trans (map_zero _).symm))
    have hΔ_exp : C.twist (k := k) (C.lift w) (blockDelta (C.sigma (C.a i)) (C.sqVec i) f g) =
        C.twist (C.lift w) f * C.twist (C.lift w) (flipPoly (C.sigma (C.a i)) f) -
        C.twist (C.lift w) (monomialY k (C.sqVec i) * flipPoly (C.sigma (C.a i)) g) *
          C.twist (C.lift w) g := by unfold blockDelta; rw [map_sub, map_mul, map_mul]
    rcases hy with rfl | rfl
    · exact (mul_eq_zero.mp (by
        rw [hΔ_exp]; linear_combination C.twist (C.lift y) (flipPoly (C.sigma (C.a i)) f) * h1 -
          C.twist (C.lift y) g * h2)).resolve_left hΔw
    · exact (mul_eq_zero.mp (by
        rw [hΔ_exp]; linear_combination C.twist (C.lift w) f * h2 -
          C.twist (C.lift w) (monomialY k (C.sqVec i) * flipPoly (C.sigma (C.a i)) g) * h1)).resolve_left hΔw
  · obtain ⟨hv1, hv2⟩ := hvecs w hw
    have h1 : l (vec C u w) = 0 := h _ ⟨w, ⟨w, hw, .inl rfl⟩, rfl⟩
    have h2 : l (vec C u (w * universalGen i)) = 0 := h _ ⟨w * universalGen i, ⟨w, hw, .inr rfl⟩, rfl⟩
    rcases hy with rfl | rfl <;> simp [hv1, hv2, h1, h2]

/-- **Right-`s_i`-closed cut invariance**: for any branch-union partition `P` invariant under
right multiplication by `universalGen i`, left multiplication by a nonsingular block `B_i(f, g)`
leaves `cut C P` unchanged. -/
theorem cut_block_mul_of_right_inv {P : UniversalCoxeter ι → Bool} (hP : IsBranchPartition P)
    (i : ι) (hright_inv : ∀ w, P (w * universalGen i) = P w)
    {u : CoxeterSpace C k} (hright : C.HasRightScalarInv u)
    {f g : LaurentPoly k n} (hΔ : blockDelta (C.sigma (C.a i)) (C.sqVec i) f g ≠ 0) :
    cut C P (C.block i f g * u) = cut C P u := by
  let z : CoxeterSpace C k := C.block i f g * u
  have hrightz : C.HasRightScalarInv z := C.hasRightScalarInv_block_mul i f g hright hΔ
  let N := max (cutRadius C P u) (cutRadius C P z)
  let X := pairedBall i P true N; let Y := pairedBall i P false N
  have hX_nodup := pairedBall_nodup i P true N; have hY_nodup := pairedBall_nodup i P false N
  have hXP := pairedBall_mem_pred i hright_inv true N
  have hYQ := pairedBall_mem_pred i hright_inv false N
  rw [← relIndex_eq_cut C hP hrightz hX_nodup hY_nodup hXP hYQ
      (fun x hx hPx ↦ pairedBall_covers i hright_inv true N x (hx.trans (le_max_right _ _)) hPx)
      (fun y hy hPy ↦ pairedBall_covers i hright_inv false N y (hy.trans (le_max_right _ _)) hPy),
    ← relIndex_eq_cut C hP hright hX_nodup hY_nodup hXP hYQ
      (fun x hx hPx ↦ pairedBall_covers i hright_inv true N x (hx.trans (le_max_left _ _)) hPx)
      (fun y hy hPy ↦ pairedBall_covers i hright_inv false N y (hy.trans (le_max_left _ _)) hPy)]
  exact relIndex_congr (flagVol_partition_ne_zero C hrightz hX_nodup hY_nodup hXP hYQ)
    (flagVol_partition_ne_zero C hright hX_nodup hY_nodup hXP hYQ)
    (annEquiv_paired_block C i hΔ u _ fun _ hw ↦ (by simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hw; exact hw.2.2))
    (annEquiv_paired_block C i hΔ u _ fun _ hw ↦ (by simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hw; exact hw.2.2))

theorem cutBranch_block_mul_of_ne {i k₀ : ι} (hki : k₀ ≠ i)
    {u : CoxeterSpace C k} (hright : C.HasRightScalarInv u)
    {f g : LaurentPoly k n} (hΔ : blockDelta (C.sigma (C.a i)) (C.sqVec i) f g ≠ 0) :
    cutBranch C k₀ (C.block i f g * u) = cutBranch C k₀ u :=
  cut_block_mul_of_right_inv C (isBranchPartition_startsWith k₀) i
    (startsWith_mul_gen_of_ne hki) hright hΔ

theorem cutComp_block_mul (i : ι) {u : CoxeterSpace C k} (hright : C.HasRightScalarInv u)
    {f g : LaurentPoly k n} (hΔ : blockDelta (C.sigma (C.a i)) (C.sqVec i) f g ≠ 0) :
    cutComp C i (C.block i f g * u) = cutComp C i u :=
  cut_block_mul_of_right_inv C (isBranchPartition_startsWith_or_one i) i
    (startsWith_or_one_mul_gen i) hright hΔ

/-! ### Branch submultiplicativity: `cutBranch j ∣ cutComp i * ∏_{k ≠ i, j} cutBranch k` -/

omit [Fintype ι] in
private theorem eq_of_startsWith_true {a b : ι} {w : UniversalCoxeter ι}
    (ha : startsWith a w = true) (hb : startsWith b w = true) : a = b := by
  have h1 : (wordList w).head? = some a := by simpa [startsWith] using ha
  have h2 : (wordList w).head? = some b := by simpa [startsWith] using hb
  exact Option.some.inj (h1.symm.trans h2)

/-- **Branch submultiplicativity**: for any distinct `i ≠ j` and right-scalar-invertible `u`,
`cutBranch j u ≤ cutComp i u * ∏_{k ∈ (univ.erase i).erase j} cutBranch k u`. -/
theorem cutBranch_dvd_cutComp_prod {i j : ι} (hij : i ≠ j)
    {u : CoxeterSpace C k} (hright : C.HasRightScalarInv u) :
    cutBranch C j u ≤
      cutComp C i u * ∏ l ∈ (Finset.univ.erase i).erase j, cutBranch C l u := by
  classical
  let s_rem : Finset ι := (Finset.univ.erase i).erase j
  let N := max (cutRadius C (startsWith j) u)
    (max (cutRadius C (fun w ↦ startsWith i w || decide (w = 1)) u)
      (s_rem.sup fun l ↦ cutRadius C (startsWith l) u))
  have hNj : cutRadius C (startsWith j) u ≤ N := le_max_left _ _
  have hNi : cutRadius C (fun w ↦ startsWith i w || decide (w = 1)) u ≤ N :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hNl : ∀ l ∈ s_rem, cutRadius C (startsWith l) u ≤ N := fun l hl ↦
    (Finset.le_sup (f := fun l ↦ cutRadius C (startsWith l) u) hl).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  let B := coxeterBall ι N
  have hB : B.Nodup := coxeterBall_nodup (ι := ι) N
  have hvec_inj := vec_injective C hright
  let A_j := B.filter (startsWith j)
  let C_i := B.filter fun w ↦ startsWith i w || decide (w = 1)
  let R_set (s : Finset ι) : List (UniversalCoxeter ι) :=
    B.filter fun w ↦ decide (∃ l ∈ s, startsWith l w = true)
  have hrem_dvd : ∀ (s : Finset ι) (A : List (UniversalCoxeter ι)),
      s ⊆ s_rem → A.Nodup → (∀ w ∈ A, w ∈ B) →
      (∀ w ∈ A, ∀ l ∈ s, startsWith l w = false) →
      relIndex (R := LaurentPoly k n) (A.map (vec C u)) ((R_set s).map (vec C u)) ≤
        ∏ l ∈ s, cutBranch C l u := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro A _ hA _ _
      have hR : R_set ∅ = [] := by simp [R_set]
      rw [hR, List.map_nil, Finset.prod_empty,
        relIndex_symm (by rw [List.append_nil]; exact flagVol_map_vec_ne_zero C hright hA)]; rfl
    | @insert l s hls ih =>
      intro A hs hA hAB hAdisj
      let T_l := B.filter (startsWith l)
      have hdisj_l_s : List.Disjoint T_l (R_set s) := fun w h1 h2 ↦ by
        simp only [T_l, R_set, List.mem_filter, decide_eq_true_eq] at h1 h2
        obtain ⟨l', hl', hw'⟩ := h2.2
        exact hls ((eq_of_startsWith_true h1.2 hw') ▸ hl')
      have hperm_R : (R_set (insert l s)).Perm (R_set s ++ T_l) := by
        refine (List.perm_ext_iff_of_nodup (hB.filter _)
          (nodup_append_of_disjoint (hB.filter _) (hB.filter _) hdisj_l_s.symm)).mpr fun w ↦ ?_
        simp only [List.mem_append, List.mem_filter, Finset.mem_insert, decide_eq_true_eq]
        exact ⟨fun ⟨hwB, l', hl', hst⟩ ↦ hl'.elim (fun e ↦ .inr ⟨hwB, e ▸ hst⟩) (fun h ↦ .inl ⟨hwB, l', h, hst⟩),
          fun h ↦ h.elim (fun ⟨hwB, l', hl', hst⟩ ↦ ⟨hwB, l', .inr hl', hst⟩)
            (fun ⟨hwB, hst⟩ ↦ ⟨hwB, l, .inl rfl, hst⟩)⟩
      have hdisj_A_R : List.Disjoint A (R_set s) := fun w hwA hwR ↦ by
        obtain ⟨l', hl', hst⟩ := of_decide_eq_true (List.mem_filter.mp hwR).2
        have := hAdisj w hwA l' (Finset.mem_insert_of_mem hl'); simp [this] at hst
      have hdisj_AR_l : List.Disjoint (A ++ R_set s) T_l := fun w hw1 hw2 ↦ by
        rcases List.mem_append.mp hw1 with hwA | hwR
        · have := hAdisj w hwA l (Finset.mem_insert_self l s); simp [T_l, this] at hw2
        · exact hdisj_l_s hw2 hwR
      have hne_all : flagVol (R := LaurentPoly k n)
          (((A.map (vec C u)) ++ (R_set s).map (vec C u)) ++ T_l.map (vec C u)) ≠ 0 := by
        rw [← List.map_append, ← List.map_append]
        exact flagVol_map_vec_ne_zero C hright (nodup_append_of_disjoint
          (nodup_append_of_disjoint hA (hB.filter _) hdisj_A_R) (hB.filter _) hdisj_AR_l)
      have hne_perm : flagVol (R := LaurentPoly k n)
          (A.map (vec C u) ++ (R_set (insert l s)).map (vec C u)) ≠ 0 := by
        have hperm_all : (A ++ R_set (insert l s)).Perm ((A ++ R_set s) ++ T_l) := by
          rw [List.append_assoc]; exact (List.Perm.refl A).append hperm_R
        rw [← List.map_append, flagVol_perm (hperm_all.map _), List.map_append, List.map_append]
        exact hne_all
      rw [relIndex_perm hne_perm (List.Perm.refl _) (hperm_R.map _), List.map_append, Finset.prod_insert hls]
      have hTl_le : relIndex (R := LaurentPoly k n)
          ((A.map (vec C u)) ++ (R_set s).map (vec C u)) (T_l.map (vec C u)) ≤ cutBranch C l u := by
        rw [cutBranch, ← cutApprox_eq_cut C (isBranchPartition_startsWith l) hright
          (hNl l (hs (Finset.mem_insert_self l s)))]
        unfold cutApprox; rw [relIndex_symm hne_all, ← List.map_append]
        exact relIndex_subset_le ((hB.filter _).map hvec_inj)
          ((nodup_append_of_disjoint hA (hB.filter _) hdisj_A_R).map hvec_inj)
          ((hB.filter _).map hvec_inj) ((hB.filter _).map hvec_inj) (fun _ hx ↦ hx)
          (fun _ hz ↦ by
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
            have hwB : w ∈ B := (List.mem_append.mp hw).elim (hAB w) (fun h ↦ (List.mem_filter.mp h).1)
            exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hwB, by
              by_contra hst; exact hdisj_AR_l hw (List.mem_filter.mpr ⟨hwB, by simpa using hst⟩)⟩))
          (flagVol_ball_filter_ne_zero C (startsWith l) N hright)
      exact (relIndex_dvd_cocycle hne_all).trans (mul_dvd_mul hTl_le
        (ih A ((Finset.subset_insert l s).trans hs) hA hAB fun w hw l' hl' ↦
          hAdisj w hw l' (Finset.mem_insert_of_mem hl')))
  have hdisj_j_R : List.Disjoint A_j (R_set s_rem) := fun w h1 h2 ↦ by
    obtain ⟨l, hl, hst⟩ := of_decide_eq_true (List.mem_filter.mp h2).2
    exact (Finset.mem_erase.mp hl).1 (eq_of_startsWith_true (List.mem_filter.mp h1).2 hst).symm
  have hdisj_jR_i : List.Disjoint (A_j ++ R_set s_rem) C_i := fun w h1 h2 ↦ by
    simp only [C_i, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq] at h2
    have hnot1 : w ≠ 1 := fun hw1 ↦ by
      subst hw1
      rcases List.mem_append.mp h1 with hj | hR
      · simp [A_j, startsWith] at hj
      · simp [R_set, startsWith] at hR
    have hsti : startsWith i w = true := h2.2.resolve_right hnot1
    rcases List.mem_append.mp h1 with hj | hR
    · exact hij (eq_of_startsWith_true hsti (List.mem_filter.mp hj).2)
    · obtain ⟨l, hl, hst⟩ := of_decide_eq_true (List.mem_filter.mp hR).2
      exact (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1 (eq_of_startsWith_true hsti hst).symm
  have hne_all : flagVol (R := LaurentPoly k n)
      (((A_j.map (vec C u)) ++ (R_set s_rem).map (vec C u)) ++ C_i.map (vec C u)) ≠ 0 := by
    rw [← List.map_append, ← List.map_append]
    exact flagVol_map_vec_ne_zero C hright (nodup_append_of_disjoint
      (nodup_append_of_disjoint (hB.filter _) (hB.filter _) hdisj_j_R) (hB.filter _) hdisj_jR_i)
  have hperm_notj : (B.filter fun w ↦ !startsWith j w).Perm (R_set s_rem ++ C_i) := by
    refine (List.perm_ext_iff_of_nodup (hB.filter _)
      (nodup_append_of_disjoint (hB.filter _) (hB.filter _) fun w h1 h2 ↦
        hdisj_jR_i (List.mem_append_right _ h1) h2)).mpr fun w ↦ ?_
    simp only [List.mem_append, List.mem_filter, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hwB, hnotj⟩
      cases hwl : wordList w with
      | nil => exact .inr ⟨hwB, .inr (wordList_injective (by rw [hwl, wordList_one]))⟩
      | cons l t =>
        have hstl : startsWith l w = true := by simp [startsWith, hwl]
        by_cases hli : l = i
        · exact .inr ⟨hwB, .inl (hli ▸ hstl)⟩
        · exact .inl ⟨hwB, l, Finset.mem_erase.mpr ⟨fun h ↦ by subst h; simp [hstl] at hnotj,
            Finset.mem_erase.mpr ⟨hli, Finset.mem_univ _⟩⟩, hstl⟩
    · rintro (⟨hwB, l, hl, hstl⟩ | ⟨hwB, hsti | rfl⟩)
      · exact ⟨hwB, by
          have hhead : (wordList w).head? = some l := by simpa [startsWith] using hstl
          simp [startsWith, hhead, (Finset.mem_erase.mp hl).1]⟩
      · exact ⟨hwB, by
          have hhead : (wordList w).head? = some i := by simpa [startsWith] using hsti
          simp [startsWith, hhead, hij]⟩
      · exact ⟨hwB, by simp [startsWith]⟩
  have hperm_noti : (B.filter fun w ↦ !(startsWith i w || decide (w = 1))).Perm (A_j ++ R_set s_rem) := by
    refine (List.perm_ext_iff_of_nodup (hB.filter _)
      (nodup_append_of_disjoint (hB.filter _) (hB.filter _) hdisj_j_R)).mpr fun w ↦ ?_
    simp only [List.mem_append, List.mem_filter, Bool.not_eq_true', Bool.or_eq_false_iff,
      decide_eq_false_iff_not, decide_eq_true_eq]
    constructor
    · rintro ⟨hwB, hnoti, hne1⟩
      cases hwl : wordList w with
      | nil => exact (hne1 (wordList_injective (by rw [hwl, wordList_one]))).elim
      | cons l t =>
        have hstl : startsWith l w = true := by simp [startsWith, hwl]
        have hli : l ≠ i := fun h ↦ by subst h; simp [hstl] at hnoti
        by_cases hlj : l = j
        · exact .inl ⟨hwB, hlj ▸ hstl⟩
        · exact .inr ⟨hwB, l, Finset.mem_erase.mpr ⟨hlj, Finset.mem_erase.mpr ⟨hli, Finset.mem_univ _⟩⟩, hstl⟩
    · rintro (⟨hwB, hstj⟩ | ⟨hwB, l, hl, hstl⟩)
      · have hhead : (wordList w).head? = some j := by simpa [startsWith] using hstj
        exact ⟨hwB, by simp [startsWith, hhead, hij.symm], fun h1 ↦ by subst h1; simp at hhead⟩
      · have hhead : (wordList w).head? = some l := by simpa [startsWith] using hstl
        exact ⟨hwB, by simp [startsWith, hhead, (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1],
          fun h1 ↦ by subst h1; simp at hhead⟩
  have hcut_j : cutBranch C j u =
      relIndex (R := LaurentPoly k n) (A_j.map (vec C u)) ((R_set s_rem).map (vec C u) ++ C_i.map (vec C u)) := by
    rw [cutBranch, ← cutApprox_eq_cut C (isBranchPartition_startsWith j) hright hNj]
    unfold cutApprox
    rw [relIndex_perm (flagVol_ball_filter_ne_zero C (startsWith j) N hright)
      (List.Perm.refl _) (hperm_notj.map _), List.map_append]
  have hcut_i : cutComp C i u =
      relIndex (R := LaurentPoly k n) (A_j.map (vec C u) ++ (R_set s_rem).map (vec C u)) (C_i.map (vec C u)) := by
    rw [cutComp, ← cutApprox_eq_cut C (isBranchPartition_startsWith_or_one i) hright hNi]
    unfold cutApprox
    have hne_i := flagVol_ball_filter_ne_zero C (fun w ↦ startsWith i w || decide (w = 1)) N hright
    rw [relIndex_symm hne_i,
      relIndex_perm (by rw [flagVol_perm List.perm_append_comm]; exact hne_i)
        (hperm_noti.map _) (List.Perm.refl _), List.map_append]
  rw [hcut_j, hcut_i]
  refine (relIndex_dvd_cocycle hne_all).trans (mul_dvd_mul_left _ (hrem_dvd s_rem A_j
    (Finset.Subset.refl _) (hB.filter _) (fun _ hw ↦ (List.mem_filter.mp hw).1) fun w hw l hl ↦ ?_))
  have hhead : (wordList w).head? = some j := by simpa [A_j, startsWith] using (List.mem_filter.mp hw).2
  simp [startsWith, hhead, (Finset.mem_erase.mp hl).1.symm]

/-! ### Balance equation, local margin bounds, and tree-cut width gain -/

/-- **Tree-cut width gain inequality**: under a nonsingular left block multiplication
`z = B_i(f, g) * u` (`g ≠ 0`),
`2 * w_i(cutComp i u) + w_i(Δ_i(f, g)) ≤ w_i(cutBranch i u) + w_i(cutBranch i z) + 2 * w_i(g)`. -/
theorem tree_cut_width_gain (i : ι) {φ_i : (Fin n → ℤ) →+ ℝ}
    (hinv : ∀ v, φ_i (C.sigma (C.a i) v) = φ_i v)
    (hpar : ∀ v, φ_i (C.sqVec i) ≠ 2 * φ_i v)
    {u : CoxeterSpace C k} (hright : C.HasRightScalarInv u)
    {f g : LaurentPoly k n} (hg : g ≠ 0) :
    2 * assocWidth φ_i (cutComp C i u) +
        width φ_i (blockDelta (C.sigma (C.a i)) (C.sqVec i) f g) ≤
      assocWidth φ_i (cutBranch C i u) +
      assocWidth φ_i (cutBranch C i (C.block i f g * u)) +
      2 * width φ_i g := by
  let z : CoxeterSpace C k := C.block i f g * u
  have hΔ : blockDelta (C.sigma (C.a i)) (C.sqVec i) f g ≠ 0 := (blockDelta_bound hinv hpar f hg).1
  have hrightz : C.HasRightScalarInv z := C.hasRightScalarInv_block_mul i f g hright hΔ
  let P_comp (w : UniversalCoxeter ι) : Bool := startsWith i w || decide (w = 1)
  let N := max (max (cutRadius C (startsWith i) u) (cutRadius C (startsWith i) z))
    (max (cutRadius C P_comp u) (cutRadius C P_comp z)) + 1
  let A := pairedBall i P_comp false N
  let B := A.map (universalGen i * ·)
  have hA_nodup := pairedBall_nodup i P_comp false N
  have hB_nodup : B.Nodup := hA_nodup.map (mul_right_injective _)
  have hA_not : ∀ w ∈ A, startsWith i w = false ∧ w ≠ 1 := fun w hw ↦ by
    simpa [P_comp] using pairedBall_mem_pred i (startsWith_or_one_mul_gen i) false N w hw
  have hB_spec : ∀ w ∈ B, startsWith i w = true ∧ w ≠ universalGen i := fun w hw ↦ by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    obtain ⟨hx_noti, hx_ne1⟩ := hA_not x hx
    exact ⟨by simp [startsWith, wordList_gen_mul_of_head_ne (by simpa [startsWith] using hx_noti)],
      fun h ↦ hx_ne1 (mul_left_cancel (h.trans (mul_one _).symm))⟩
  have h1_notA : (1 : UniversalCoxeter ι) ∉ A := fun h ↦ (hA_not 1 h).2 rfl
  have h1_notB : (1 : UniversalCoxeter ι) ∉ B := fun h ↦ by have := (hB_spec 1 h).1; simp [startsWith] at this
  have hsi_notA : universalGen i ∉ A := fun h ↦ by have := (hA_not (universalGen i) h).1; simp [startsWith] at this
  have hsi_notB : universalGen i ∉ B := fun h ↦ (hB_spec (universalGen i) h).2 rfl
  have hcov_1A : ∀ w, wordLen w ≤ N → startsWith i w = false → w ∈ (1 :: A) := fun w hlen hnoti ↦ by
    by_cases hw1 : w = 1
    · subst hw1; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (pairedBall_covers i (startsWith_or_one_mul_gen i) false N w hlen
        (by simp [P_comp, hnoti, hw1]))
  have hcov_siB : ∀ w, wordLen w ≤ N - 1 → startsWith i w = true → w ∈ (universalGen i :: B) := by
    intro w hlen hsti
    by_cases hwsi : w = universalGen i
    · subst hwsi; exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨universalGen i * w, ?_,
        by rw [← mul_assoc, universalGen_mul_self, one_mul]⟩)
      have hhead : (wordList w).head? = some i := by simpa [startsWith] using hsti
      cases hwl : wordList w with
      | nil => simp [hwl] at hhead
      | cons x t =>
        have hxi : x = i := by simpa [hwl] using hhead
        subst x
        have ht_ne1 : universalGen i * w ≠ 1 := fun h1 ↦ hwsi (by
          calc w = universalGen i * (universalGen i * w) := by rw [← mul_assoc, universalGen_mul_self, one_mul]
            _ = universalGen i := by rw [h1, mul_one])
        have ht_noti : startsWith i (universalGen i * w) = false := by
          rw [startsWith, wordList_gen_mul_of_head hwl]
          cases t with
          | nil => simp
          | cons y t' => simp [(List.isChain_cons_cons.mp (hwl ▸ wordList_isChain w)).1.symm]
        exact pairedBall_covers i (startsWith_or_one_mul_gen i) false N _
          (by have := wordLen_mul_le (universalGen i) w; rw [wordLen_gen] at this; omega)
          (by simp [P_comp, ht_noti, ht_ne1])
  have hbal : ∀ (w₀ : CoxeterSpace C k) (hw_right : C.HasRightScalarInv w₀),
      cutRadius C (startsWith i) w₀ ≤ N - 1 → cutRadius C P_comp w₀ ≤ N - 1 →
      cutBranch C i w₀ * colGcd (R := LaurentPoly k n) w₀ (A.map (vec C w₀)) =
        cutComp C i w₀ *
          act (C.twist (k := k) (C.a i))
            (colGcd (R := LaurentPoly k n) ((coxeterTurn C k i).a w₀) (w₀ :: A.map (vec C w₀))) := by
    intro w₀ hw_right hN_br hN_cp
    have h1A_nodup : (1 :: A).Nodup := List.nodup_cons.mpr ⟨h1_notA, hA_nodup⟩
    have hsiB_nodup : (universalGen i :: B).Nodup := List.nodup_cons.mpr ⟨hsi_notB, hB_nodup⟩
    have h1A_not : ∀ x ∈ (1 :: A), startsWith i x = false := fun x hx ↦
      (List.mem_cons.mp hx).elim (fun e ↦ by subst e; simp [startsWith]) (fun hxA ↦ (hA_not x hxA).1)
    have hsiB_yes : ∀ y ∈ (universalGen i :: B), startsWith i y = true := fun y hy ↦
      (List.mem_cons.mp hy).elim (fun e ↦ by subst e; simp [startsWith]) (fun hyB ↦ (hB_spec y hyB).1)
    have hne_all : flagVol (R := LaurentPoly k n)
        (((1 :: A).map (vec C w₀)) ++ ((universalGen i :: B).map (vec C w₀))) ≠ 0 := by
      rw [flagVol_perm List.perm_append_comm]
      exact flagVol_partition_ne_zero C hw_right hsiB_nodup h1A_nodup hsiB_yes h1A_not
    have hvec1 : vec C w₀ 1 = w₀ := by unfold vec; rw [C.lift_one, map_one, one_mul]
    have hvecsi : vec C w₀ (universalGen i) = (coxeterTurn C k i).a w₀ := by
      change MonoidAlgebra.of k G (C.lift (universalGen i)) * w₀ = MonoidAlgebra.of k G (C.a i) * w₀
      rw [C.lift_gen]
    have hrel_br' : relIndex (R := LaurentPoly k n)
        ((1 :: A).map (vec C w₀)) ((universalGen i :: B).map (vec C w₀)) = cutBranch C i w₀ := by
      rw [relIndex_symm hne_all]
      exact relIndex_eq_cut C (isBranchPartition_startsWith i) hw_right hsiB_nodup h1A_nodup
        hsiB_yes h1A_not (fun y hylen hyP ↦ hcov_siB y (hylen.trans hN_br) hyP)
        (fun x hxlen hxQ ↦ hcov_1A x (hxlen.trans (by omega)) hxQ)
    have hrel_cp : relIndex (R := LaurentPoly k n)
        (A.map (vec C w₀)) ((1 :: universalGen i :: B).map (vec C w₀)) = cutComp C i w₀ := by
      have hne_cp : flagVol (R := LaurentPoly k n)
          ((A.map (vec C w₀)) ++ ((1 :: universalGen i :: B).map (vec C w₀))) ≠ 0 := by
        rw [← List.map_append, ← flagVol_perm (List.perm_middle.symm.map _), ← List.cons_append,
          List.map_append]; exact hne_all
      rw [relIndex_symm hne_cp]
      exact relIndex_eq_cut C (isBranchPartition_startsWith_or_one i) hw_right
        (List.nodup_cons.mpr ⟨by simp [h1_notB, show (1 : UniversalCoxeter ι) ≠ universalGen i from
          fun h ↦ by have := congrArg wordLen h; simp at this], hsiB_nodup⟩)
        hA_nodup
        (fun y hy ↦ (List.mem_cons.mp hy).elim (fun e ↦ by subst e; simp) (fun hy' ↦ by simp [hsiB_yes y hy']))
        (fun x hx ↦ by simp [(hA_not x hx).1, (hA_not x hx).2])
        (fun y hylen hyP ↦ by
          by_cases hy1 : y = 1
          · subst hy1; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hcov_siB y (hylen.trans hN_cp) (by simpa [P_comp, hy1] using hyP)))
        (fun x hxlen hxQ ↦ pairedBall_covers i (startsWith_or_one_mul_gen i) false N x
          (hxlen.trans (hN_cp.trans (Nat.sub_le N 1))) hxQ)
    have hmove := relIndex_move (R := LaurentPoly k n) (v := w₀) (A := A.map (vec C w₀))
      (B := (universalGen i :: B).map (vec C w₀)) (by simpa only [List.map_cons, hvec1] using hne_all)
    rw [show w₀ :: A.map (vec C w₀) = (1 :: A).map (vec C w₀) by simp [hvec1],
      show w₀ :: (universalGen i :: B).map (vec C w₀) = (1 :: universalGen i :: B).map (vec C w₀) by simp [hvec1],
      hrel_br', hrel_cp] at hmove
    rw [hmove]; congr 1
    have hB_map : B.map (vec C w₀) = (A.map (vec C w₀)).map (coxeterTurn C k i).a := by
      dsimp [B]; rw [List.map_map, List.map_map]
      refine List.map_congr_left fun x hx ↦ ?_
      change MonoidAlgebra.of k G (C.lift (universalGen i * x)) * w₀ =
        MonoidAlgebra.of k G (C.a i) * (MonoidAlgebra.of k G (C.lift x) * w₀)
      rw [C.lift_gen_mul_of_head_ne (by simpa [startsWith] using (hA_not x hx).1), map_mul, mul_assoc]
    change colGcd (R := LaurentPoly k n) w₀ ((universalGen i :: B).map (vec C w₀)) =
      act (coxeterTurn C k i).σ
        (colGcd (R := LaurentPoly k n) ((coxeterTurn C k i).a w₀) (w₀ :: A.map (vec C w₀)))
    rw [← (coxeterTurn C k i).colGcd_map, List.map_cons, (coxeterTurn C k i).a_sq,
      List.map_cons, hvecsi, hB_map]
    refine le_antisymm (le_colGcd_iff.mpr fun l hl ↦ ?_) (le_colGcd_iff.mpr fun l hl ↦ ?_)
    · have hq := le_colGcd_iff.mp (le_refl (colGcd (R := LaurentPoly k n) w₀ _)) l hl
      rwa [map_smul, smul_eq_mul, ← mk_mul_mk, mk_eq_one.mpr (coxeterTurn C k i).y_unit, one_mul]
    · have hq := le_colGcd_iff.mp (le_refl (colGcd (R := LaurentPoly k n) ((coxeterTurn C k i).y • w₀) _)) l hl
      rwa [map_smul, smul_eq_mul, ← mk_mul_mk, mk_eq_one.mpr (coxeterTurn C k i).y_unit, one_mul] at hq
  have ha0_ne : ∀ (w₀ : CoxeterSpace C k), C.HasRightScalarInv w₀ →
      colGcd (R := LaurentPoly k n) w₀ (A.map (vec C w₀)) ≠ 0 := fun w₀ ⟨v, d, hd, huv⟩ ↦ by
    have hle := colGcd_vec_le C huv h1_notA
    rw [show vec C w₀ 1 = w₀ by unfold vec; rw [C.lift_one, map_one, one_mul]] at hle
    exact ne_zero_of_dvd_ne_zero (mk_ne_zero.mpr (by rwa [C.lift_one, C.twist_one])) hle
  have ha1_ne : ∀ (w₀ : CoxeterSpace C k) (hw : C.HasRightScalarInv w₀),
      cutRadius C (startsWith i) w₀ ≤ N - 1 → cutRadius C P_comp w₀ ≤ N - 1 →
      colGcd (R := LaurentPoly k n) ((coxeterTurn C k i).a w₀) (w₀ :: A.map (vec C w₀)) ≠ 0 :=
    fun w₀ hw h1 h2 hz ↦ by
      have hmul := mul_ne_zero (cutBranch_ne_zero C i hw) (ha0_ne w₀ hw)
      rw [hbal w₀ hw h1 h2, hz, show (0 : Associates (LaurentPoly k n)) = Associates.mk 0 from rfl,
        act_mk, map_zero, Associates.mk_zero, mul_zero] at hmul
      exact hmul rfl
  have hann_A : AnnEquiv (LaurentPoly k n) (A.map (vec C z)) (A.map (vec C u)) :=
    annEquiv_paired_block C i hΔ u _ fun _ hw ↦ by
      simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hw; exact hw.2.2
  have hz_change : z = f • u + g • (coxeterTurn C k i).a u := by
    change (C.scalar k f + C.scalar k g * MonoidAlgebra.of k G (C.a i)) * u =
      C.scalar k f * u + C.scalar k g * (MonoidAlgebra.of k G (C.a i) * u)
    rw [add_mul, mul_assoc]
  have haz_eq : (coxeterTurn C k i).a z =
      (monomialY k (C.sqVec i) * C.twist (C.a i) g) • u + C.twist (C.a i) f • (coxeterTurn C k i).a u := by
    rw [hz_change, map_add, (coxeterTurn C k i).map_smul, (coxeterTurn C k i).map_smul,
      (coxeterTurn C k i).a_sq, smul_smul, mul_comm, add_comm]; rfl
  have hmargin1 : colGcd (R := LaurentPoly k n) z (A.map (vec C z)) ≤
      Associates.mk g * colGcd (R := LaurentPoly k n) ((coxeterTurn C k i).a u) (u :: A.map (vec C u)) := by
    rw [colGcd_congr fun l ↦ (hann_A l).symm]
    obtain ⟨q, hq⟩ := mk_surjective (colGcd (R := LaurentPoly k n) z (A.map (vec C u)))
    rw [← hq, mk_le_mul_colGcd_iff]; intro l hl
    obtain ⟨hlu, hlA⟩ := kills_cons.mp hl
    simpa [hz_change, hlu, mk_le_mk_iff_dvd] using le_colGcd_iff.mp hq.le l hlA
  have hmargin2 : Associates.mk (blockDelta (C.sigma (C.a i)) (C.sqVec i) f g) *
        colGcd (R := LaurentPoly k n) u (A.map (vec C u)) ≤
      Associates.mk g * colGcd (R := LaurentPoly k n) ((coxeterTurn C k i).a z) (z :: A.map (vec C z)) := by
    rw [← colGcd_congr (A := z :: A.map (vec C u)) (B := z :: A.map (vec C z))
      fun l ↦ by simp only [kills_cons, hann_A l]]
    obtain ⟨q, hq⟩ := mk_surjective (Associates.mk (blockDelta (C.sigma (C.a i)) (C.sqVec i) f g) *
        colGcd (R := LaurentPoly k n) u (A.map (vec C u)))
    rw [← hq, mk_le_mul_colGcd_iff]; intro l hl
    obtain ⟨hlz, hlA⟩ := kills_cons.mp hl
    rw [hz_change, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hlz
    have hdet : g * l ((coxeterTurn C k i).a z) = -(blockDelta (C.sigma (C.a i)) (C.sqVec i) f g * l u) := by
      rw [haz_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, blockDelta]
      change g * (monomialY k (C.sqVec i) * C.twist (C.a i) g * l u +
          C.twist (C.a i) f * l ((coxeterTurn C k i).a u)) =
        -((f * C.twist (C.a i) f - monomialY k (C.sqVec i) * C.twist (C.a i) g * g) * l u)
      linear_combination C.twist (C.a i) f * hlz
    rw [hdet, dvd_neg, ← mk_le_mk_iff_dvd, hq, ← mk_mul_mk]
    exact mul_dvd_mul (dvd_refl _) (le_colGcd_iff.mp le_rfl l hlA)
  have hbal_w : ∀ (w₀ : CoxeterSpace C k) (hw : C.HasRightScalarInv w₀),
      cutRadius C (startsWith i) w₀ ≤ N - 1 → cutRadius C P_comp w₀ ≤ N - 1 →
      assocWidth φ_i (cutBranch C i w₀) + assocWidth φ_i (colGcd (R := LaurentPoly k n) w₀ (A.map (vec C w₀))) =
        assocWidth φ_i (cutComp C i w₀) +
          assocWidth φ_i (colGcd (R := LaurentPoly k n) ((coxeterTurn C k i).a w₀) (w₀ :: A.map (vec C w₀))) := by
    intro w₀ hw h1 h2
    have ha1 := ha1_ne w₀ hw h1 h2
    have hact_ne : act (C.twist (C.a i))
        (colGcd (R := LaurentPoly k n) ((coxeterTurn C k i).a w₀) (w₀ :: A.map (vec C w₀))) ≠ 0 :=
      (coxeterTurn C k i).act_ne_zero ha1
    rw [← assocWidth_mul φ_i (cutBranch_ne_zero C i hw) (ha0_ne w₀ hw), hbal w₀ hw h1 h2,
      assocWidth_mul φ_i (cutComp_ne_zero C i hw) hact_ne]
    congr 1
    obtain ⟨b, hb⟩ := mk_surjective (colGcd (R := LaurentPoly k n) ((coxeterTurn C k i).a w₀) (w₀ :: A.map (vec C w₀)))
    rw [← hb] at ha1 ⊢; rw [mk_ne_zero] at ha1
    have hfb : C.twist (k := k) (C.a i) b ≠ 0 := fun h0 ↦ ha1 ((C.twist _).injective (h0.trans (map_zero _).symm))
    rw [act_mk, assocWidth_mk φ_i hfb, assocWidth_mk φ_i ha1]; exact width_flipPoly_of_inv hinv ha1
  have hwu := hbal_w u hright (by omega) (by dsimp only [P_comp, N]; omega)
  have hwz := hbal_w z hrightz (by omega) (by dsimp only [P_comp, N]; omega)
  rw [cutComp_block_mul C i hright hΔ] at hwz
  have ha1u_ne := ha1_ne u hright (by omega) (by dsimp only [P_comp, N]; omega)
  have ha1z_ne := ha1_ne z hrightz (by omega) (by dsimp only [P_comp, N]; omega)
  have hm1 := assocWidth_le_of_le φ_i hmargin1 (mul_ne_zero (mk_ne_zero.mpr hg) ha1u_ne)
  rw [assocWidth_mul φ_i (mk_ne_zero.mpr hg) ha1u_ne, assocWidth_mk φ_i hg] at hm1
  have hm2 := assocWidth_le_of_le φ_i hmargin2 (mul_ne_zero (mk_ne_zero.mpr hg) ha1z_ne)
  rw [assocWidth_mul φ_i (mk_ne_zero.mpr hg) ha1z_ne,
    assocWidth_mul φ_i (mk_ne_zero.mpr hΔ) (ha0_ne u hright),
    assocWidth_mk φ_i hΔ, assocWidth_mk φ_i hg] at hm2
  linarith

end TreeCuts

end UnitGen
