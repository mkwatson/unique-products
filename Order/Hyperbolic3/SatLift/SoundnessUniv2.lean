/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.SatLift.SoundnessBase
import Mathlib.Tactic.Linarith

/-!
# Soundness of `SatLift.Encode.encodeUniv2CNF` (Theorem 1)

Proves `encodeUniv2CNF_sound`: over any nontrivial semiring `R` without zero divisors, any group
homomorphism `φ : G →* Q` injective on `W`, and any nontrivial two-sided unit `u` with supports in
`W`, the peeled two-sided `univ2` CNF `encodeUniv2CNF (W.map φ)` is satisfiable.
-/

@[expose] public section

namespace SatLift.Soundness

open BVS LratBits SatLift.BvsCNF SatLift.Encode

/-- Inner loop of `peelPass`: counts alive pairs in `pairs` and records the last alive pair. -/
private lemma peelPass_inner_spec (n : Nat) (al : Array Bool) (pairs : Array (Nat × Nat)) :
    let res := Id.run do
      let mut cnt := 0
      let mut lastI := 0
      let mut lastJ := 0
      for (i, j) in pairs do
        if al[i * n + j]! then
          cnt := cnt + 1
          lastI := i
          lastJ := j
      return (cnt, lastI, lastJ)
    res.1 = 1 →
      (res.2.1, res.2.2) ∈ pairs.toList ∧
      al[res.2.1 * n + res.2.2]! = true ∧
      (∀ p ∈ pairs.toList, al[p.1 * n + p.2]! = true → p = (res.2.1, res.2.2)) := by
  let step : (Nat × Nat) → (Nat × Nat × Nat) → (Nat × Nat × Nat) := fun (i, j) (cnt, li, lj) =>
    if al[i * n + j]! then (cnt + 1, i, j) else (cnt, li, lj)
  have hlist : ∀ (xs : List (Nat × Nat)) (acc : Nat × Nat × Nat),
      let fin := xs.foldl (fun s p => step p s) acc
      (acc.1 = 0 ∧ fin.1 = 1 →
        (fin.2.1, fin.2.2) ∈ xs ∧
        al[fin.2.1 * n + fin.2.2]! = true ∧
        ∀ p ∈ xs, al[p.1 * n + p.2]! = true → p = (fin.2.1, fin.2.2)) ∧
      (acc.1 ≥ 1 → fin.1 ≥ acc.1) ∧
      (acc.1 = 1 ∧ fin.1 = 1 →
        fin.2 = acc.2 ∧ ∀ p ∈ xs, al[p.1 * n + p.2]! = false) := by
    intro xs
    induction xs with
    | nil =>
      intro acc
      simp only [List.foldl_nil]
      refine ⟨fun ⟨h0, h1⟩ => by omega, fun _ => le_rfl,
        fun _ => ⟨trivial, fun _ hp => by cases hp⟩⟩
    | cons p xs ih =>
      intro acc
      rcases p with ⟨i, j⟩
      rw [List.foldl_cons]
      by_cases hal : al[i * n + j]! = true
      · have hstep : step (i, j) acc = (acc.1 + 1, i, j) := by simp [step, hal]
        rw [hstep]
        obtain ⟨_, hge, h11⟩ := ih (acc.1 + 1, i, j)
        refine ⟨?_, ?_, ?_⟩
        · rintro ⟨h0, h1⟩
          have hacc1 : acc.1 + 1 = 1 := by omega
          obtain ⟨h2, hrest⟩ := h11 ⟨hacc1, h1⟩
          have heqi : (xs.foldl (fun s q => step q s) (acc.1 + 1, i, j)).2.1 = i :=
            congrArg Prod.fst h2
          have heqj : (xs.foldl (fun s q => step q s) (acc.1 + 1, i, j)).2.2 = j :=
            congrArg Prod.snd h2
          refine ⟨by rw [heqi, heqj]; exact List.mem_cons_self .., by rw [heqi, heqj]; exact hal, ?_⟩
          intro q hq hqal
          rcases List.mem_cons.mp hq with rfl | hq'
          · rw [heqi, heqj]
          · exact absurd hqal (by rw [hrest q hq']; decide)
        · intro hge1; have := hge (by omega); omega
        · rintro ⟨hacc1, hfin1⟩; have := hge (by omega); omega
      · have halF : al[i * n + j]! = false := Bool.eq_false_iff.mpr hal
        have hstep : step (i, j) acc = acc := by simp [step, halF]
        rw [hstep]
        obtain ⟨h01, hge, h11⟩ := ih acc
        refine ⟨?_, hge, ?_⟩
        · rintro ⟨h0, h1⟩
          obtain ⟨hmem, htrue, huniq⟩ := h01 ⟨h0, h1⟩
          refine ⟨List.mem_cons_of_mem _ hmem, htrue, ?_⟩
          intro q hq hqal
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact absurd hqal hal
          · exact huniq q hq' hqal
        · rintro ⟨hacc1, hfin1⟩
          obtain ⟨h2, hrest⟩ := h11 ⟨hacc1, hfin1⟩
          refine ⟨h2, fun q hq => ?_⟩
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact halF
          · exact hrest q hq'
  intro res h1
  have hfold : (Id.run do
      let mut cnt := 0
      let mut lastI := 0
      let mut lastJ := 0
      for (i, j) in pairs do
        if al[i * n + j]! then
          cnt := cnt + 1
          lastI := i
          lastJ := j
      return (cnt, lastI, lastJ)) =
      pairs.toList.foldl (fun s p => step p s) (0, 0, 0) := by
    have hgen : ∀ (xs : List (Nat × Nat)) (st : Nat × Nat × Nat),
        (Id.run (forIn xs st fun x __s =>
          match x with
          | (i, j) =>
            if al[i * n + j]! = true then pure (.yield (__s.1 + 1, i, j))
            else pure (.yield (__s.1, __s.2.1, __s.2.2)))) =
        xs.foldl (fun s p => step p s) st := by
      intro xs
      induction xs with
      | nil => intro ⟨c, li, lj⟩; rfl
      | cons p xs ih =>
        intro ⟨c, li, lj⟩
        rcases p with ⟨i, j⟩
        simp only [List.forIn_cons, pure, bind, Id.run]
        rw [List.foldl_cons]
        by_cases hal : al[i * n + j]! = true
        · have hst : step (i, j) (c, li, lj) = (c + 1, i, j) := by simp [step, hal]
          rw [if_pos hal, hst]; exact ih (c + 1, i, j)
        · have hst : step (i, j) (c, li, lj) = (c, li, lj) := by simp [step, hal]
          rw [if_neg hal, hst]; exact ih (c, li, lj)
    have hfor : (Id.run (forIn pairs (0, 0, 0) fun x __s =>
        match x with
        | (i, j) =>
          if al[i * n + j]! = true then pure (.yield (__s.1 + 1, i, j))
          else pure (.yield (__s.1, __s.2.1, __s.2.2)))) =
        Id.run (forIn pairs.toList (0, 0, 0) fun x __s =>
          match x with
          | (i, j) =>
            if al[i * n + j]! = true then pure (.yield (__s.1 + 1, i, j))
            else pure (.yield (__s.1, __s.2.1, __s.2.2))) := by
      rw [Array.forIn_toList]
    exact hfor.trans (hgen pairs.toList (0, 0, 0))
  have hres_eq : res = pairs.toList.foldl (fun s p => step p s) (0, 0, 0) := hfold
  rw [hres_eq] at h1 ⊢
  exact (hlist pairs.toList (0, 0, 0)).1 ⟨rfl, h1⟩

private lemma peelPass_inv {Q : Type*} [One Q] [DecidableEq Q]
    (n : Nat) (fibs : Array (Q × Array (Nat × Nat)))
    (P : Array Bool → Prop)
    (al : Array Bool) (hal : P al)
    (hstep : ∀ h pairs curAl, (h, pairs) ∈ fibs.toList → P curAl → h ≠ (1 : Q) →
      ∀ li lj, (li, lj) ∈ pairs.toList → curAl[li * n + lj]! = true →
        (∀ p ∈ pairs.toList, curAl[p.1 * n + p.2]! = true → p = (li, lj)) →
        P (curAl.set! (li * n + lj) false)) :
    P (peelPass n al fibs).1 := by
  unfold peelPass
  let f : Q × Array (Nat × Nat) → Array Bool × Bool → Id (ForInStep (Array Bool × Bool)) :=
    fun x __s =>
      let al' := __s.1
      let changed := __s.2
      match x with
      | (h, pairs) =>
        if h ≠ (1 : Q) then
          do
            let __s2 ← forIn pairs (0, 0, 0) fun y __s3 =>
              match y with
              | (i, j) =>
                if al'[i * n + j]! = true then pure (.yield (__s3.1 + 1, i, j))
                else pure (.yield (__s3.1, __s3.2.1, __s3.2.2))
            if (__s2.1 == 1) = true then
              pure (.yield (al'.set! (__s2.2.1 * n + __s2.2.2) false, true))
            else pure (.yield (al', changed))
        else pure (.yield (al', changed))
  have hgen : ∀ (xs : List (Q × Array (Nat × Nat))) (st : Array Bool × Bool),
      (∀ x ∈ xs, x ∈ fibs.toList) → P st.1 →
      P (Id.run (forIn xs st f)).1 := by
    intro xs
    induction xs with
    | nil => intro st _ hst; exact hst
    | cons x xs ih =>
      intro ⟨curAl, changed⟩ hmem hcur
      rcases x with ⟨h, pairs⟩
      have hxmem := hmem (h, pairs) (List.mem_cons_self ..)
      simp only [List.forIn_cons, f, pure, bind, Id.run]
      split_ifs with hne hcnt
      · have hcnt1 : (Id.run (forIn pairs (0, 0, 0) fun y __s3 =>
            match y with
            | (i, j) =>
              if curAl[i * n + j]! = true then pure (ForInStep.yield (__s3.1 + 1, i, j))
              else pure (ForInStep.yield (__s3.1, __s3.2.1, __s3.2.2)))).1 = 1 :=
          beq_iff_eq.mp hcnt
        obtain ⟨hp_mem, hp_true, hp_uniq⟩ := peelPass_inner_spec n curAl pairs hcnt1
        exact ih _ (fun y hy => hmem y (List.mem_cons_of_mem _ hy))
          (hstep h pairs curAl hxmem hcur hne _ _ hp_mem hp_true hp_uniq)
      · exact ih _ (fun y hy => hmem y (List.mem_cons_of_mem _ hy)) hcur
      · exact ih _ (fun y hy => hmem y (List.mem_cons_of_mem _ hy)) hcur
  change P (Id.run (forIn fibs (al, false) f)).1
  rw [← Array.forIn_toList]
  exact hgen fibs.toList (al, false) (fun _ h => h) hal

private lemma nat_fold_split3 {α β γ : Type*} (m : Nat) (a0 : α) (b0 : β) (c0 : γ)
    (f1 : (i : Nat) → i < m → α → α) (f2 : (i : Nat) → i < m → β → β)
    (f3 : (i : Nat) → i < m → γ → γ) :
    Nat.fold m (init := (a0, b0, c0)) (fun i hi x => (f1 i hi x.1, f2 i hi x.2.1, f3 i hi x.2.2)) =
    (Nat.fold m (init := a0) f1, Nat.fold m (init := b0) f2, Nat.fold m (init := c0) f3) := by
  induction m with
  | zero => simp [Nat.fold_zero]
  | succ k ih => simp only [Nat.fold_succ]; rw [ih]

/-- **Theorem 1 (Proved):** Soundness of the all-domain two-sided peeled unit CNF encoder
`SatLift.Encode.encodeUniv2CNF`. -/
theorem encodeUniv2CNF_sound
    {R G Q : Type*} [Semiring R] [Nontrivial R] [NoZeroDivisors R]
    [Group G] [Group Q] [DecidableEq Q] [Hashable Q]
    (φ : G →* Q) (W : List G) (hnodup : (W.map φ).Nodup)
    (u : (MonoidAlgebra R G)ˣ)
    (hA : ∀ g ∈ (u : MonoidAlgebra R G).coeff.support, g ∈ W)
    (hB : ∀ g ∈ ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G).coeff.support, g ∈ W)
    (hnontriv : ¬ ∃ (g : G) (r : Rˣ), (u : MonoidAlgebra R G) = MonoidAlgebra.single g (r : R)) :
    ∃ a : Nat → Bool, SatLift.BvsCNF.CnfSat a (SatLift.Encode.encodeUniv2CNF (W.map φ)).2 := by
  classical
  set elems := W.map φ
  set arr := elems.toArray
  set n := arr.size
  have hnW : n = W.length := by simp [n, arr, elems]
  have harr_get : ∀ (i : Nat) (hi : i < n), arr[i]'hi = φ (W[i]'(hnW ▸ hi)) := by
    intro i hi; simp [arr, elems]
  let cA : (i : Nat) → i < n → R := fun i hi => (u : MonoidAlgebra R G).coeff (W[i]'(hnW ▸ hi))
  let cB : (j : Nat) → j < n → R := fun j hj =>
    ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G).coeff (W[j]'(hnW ▸ hj))
  let xBit : Nat → Bool := fun i => if hi : i < n then decide (cA i hi ≠ 0) else false
  let yBit : Nat → Bool := fun j => if hj : j < n then decide (cB j hj ≠ 0) else false
  have hxy_zero : ∀ (i j : Nat) (hi : i < n) (hj : j < n),
      (xBit i && yBit j) = false ↔ cA i hi * cB j hj = 0 := by
    intro i j hi hj
    simp only [xBit, yBit, hi, hj, ↓reduceDIte, Bool.and_eq_false_iff, decide_eq_false_iff_not,
      not_not, mul_eq_zero]
  have hxy_true : ∀ (i j : Nat) (hi : i < n) (hj : j < n),
      (xBit i && yBit j) = true ↔ cA i hi * cB j hj ≠ 0 := by
    intro i j hi hj
    simp only [xBit, yBit, hi, hj, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq,
      mul_ne_zero_iff]
  obtain ⟨hsumLR_W, hsumRL_W⟩ := projected_fibre_sums φ W W hnodup hnodup u hA hB
  have hsumLR : ∀ h : Q,
      (∑ i : Fin n, ∑ j : Fin n,
        if arr[i.1]'i.isLt * arr[j.1]'j.isLt = h then cA i.1 i.isLt * cB j.1 j.isLt else 0) =
      if h = 1 then (1 : R) else 0 := by
    intro h
    rw [← hsumLR_W h]
    refine Fintype.sum_equiv (finCongr hnW) _ _ fun i => ?_
    refine Fintype.sum_equiv (finCongr hnW) _ _ fun j => ?_
    simp only [finCongr_apply, Fin.val_cast, harr_get, cA, cB]
  have hsumRL : ∀ h : Q,
      (∑ i : Fin n, ∑ j : Fin n,
        if arr[j.1]'j.isLt * arr[i.1]'i.isLt = h then cB j.1 j.isLt * cA i.1 i.isLt else 0) =
      if h = 1 then (1 : R) else 0 := by
    intro h
    rw [← hsumRL_W h]
    refine Fintype.sum_equiv (finCongr hnW) _ _ fun i => ?_
    refine Fintype.sum_equiv (finCongr hnW) _ _ fun j => ?_
    simp only [finCongr_apply, Fin.val_cast, harr_get, cA, cB]
  -- Step 1: Initial `(lr, rl)` table
  let lrRl := Nat.fold n (init := (OrderedGroups.empty, OrderedGroups.empty)) fun i hi st =>
    let gi := arr[i]'hi
    Nat.fold n (init := st) fun j hj (lrAcc, rlAcc) =>
      let gj := arr[j]'hj
      (lrAcc.push (gi * gj) (i, j), rlAcc.push (gj * gi) (i, j))
  have hlrRl_spec :
      OGWF lrRl.1 ∧ OGWF lrRl.2 ∧
      (∀ (i j : Nat) (hi : i < n) (hj : j < n),
        (i, j) ∈ ogVals lrRl.1 (arr[i]'hi * arr[j]'hj) ∧
        (i, j) ∈ ogVals lrRl.2 (arr[j]'hj * arr[i]'hi)) ∧
      (∀ h p, p ∈ ogVals lrRl.1 h →
        ∃ (hi : p.1 < n) (hj : p.2 < n), arr[p.1]'hi * arr[p.2]'hj = h) ∧
      (∀ h p, p ∈ ogVals lrRl.2 h →
        ∃ (hi : p.1 < n) (hj : p.2 < n), arr[p.2]'hj * arr[p.1]'hi = h) := by
    have houter := nat_fold_ind n (OrderedGroups.empty, OrderedGroups.empty)
      (fun i hi st =>
        let gi := arr[i]'hi
        Nat.fold n (init := st) fun j hj (lrAcc, rlAcc) =>
          let gj := arr[j]'hj
          (lrAcc.push (gi * gj) (i, j), rlAcc.push (gj * gi) (i, j)))
      (fun m st =>
        OGWF st.1 ∧ OGWF st.2 ∧
        (∀ i j (hi : i < m) (hin : i < n) (hj : j < n),
          (i, j) ∈ ogVals st.1 (arr[i]'hin * arr[j]'hj) ∧
          (i, j) ∈ ogVals st.2 (arr[j]'hj * arr[i]'hin)) ∧
        (∀ h p, p ∈ ogVals st.1 h →
          ∃ (hi : p.1 < n) (hj : p.2 < n), arr[p.1]'hi * arr[p.2]'hj = h) ∧
        (∀ h p, p ∈ ogVals st.2 h →
          ∃ (hi : p.1 < n) (hj : p.2 < n), arr[p.2]'hj * arr[p.1]'hi = h))
      ⟨ogwf_empty, ogwf_empty, fun _ _ hi => by omega,
       fun h p hp => by simp [ogVals_empty] at hp,
       fun h p hp => by simp [ogVals_empty] at hp⟩
      (fun i hi st hst => by
        have hinner := nat_fold_ind n st
          (fun j hj (acc : OrderedGroups Q (Nat × Nat) × OrderedGroups Q (Nat × Nat)) =>
            (acc.1.push (arr[i]'hi * arr[j]'hj) (i, j),
             acc.2.push (arr[j]'hj * arr[i]'hi) (i, j)))
          (fun m2 acc =>
            OGWF acc.1 ∧ OGWF acc.2 ∧
            (∀ i' j' (hi' : i' < i) (hin' : i' < n) (hj' : j' < n),
              (i', j') ∈ ogVals acc.1 (arr[i']'hin' * arr[j']'hj') ∧
              (i', j') ∈ ogVals acc.2 (arr[j']'hj' * arr[i']'hin')) ∧
            (∀ j' (hj' : j' < m2) (hjn' : j' < n),
              (i, j') ∈ ogVals acc.1 (arr[i]'hi * arr[j']'hjn') ∧
              (i, j') ∈ ogVals acc.2 (arr[j']'hjn' * arr[i]'hi)) ∧
            (∀ h p, p ∈ ogVals acc.1 h →
              ∃ (hp1 : p.1 < n) (hp2 : p.2 < n), arr[p.1]'hp1 * arr[p.2]'hp2 = h) ∧
            (∀ h p, p ∈ ogVals acc.2 h →
              ∃ (hp1 : p.1 < n) (hp2 : p.2 < n), arr[p.2]'hp2 * arr[p.1]'hp1 = h))
          ⟨hst.1, hst.2.1, hst.2.2.1, fun _ hj => by omega, hst.2.2.2.1, hst.2.2.2.2⟩
          (fun j hj acc hacc => by
            refine ⟨ogwf_push hacc.1 _ _, ogwf_push hacc.2.1 _ _, ?_, ?_, ?_, ?_⟩
            · intro i' j' hi' hin' hj'
              obtain ⟨h1, h2⟩ := hacc.2.2.1 i' j' hi' hin' hj'
              constructor
              · rw [ogVals_push hacc.1]; split_ifs <;> simp [h1]
              · rw [ogVals_push hacc.2.1]; split_ifs <;> simp [h2]
            · intro j' hj' hjn'
              by_cases hjeq : j' = j
              · subst hjeq
                constructor
                · rw [ogVals_push hacc.1]; simp
                · rw [ogVals_push hacc.2.1]; simp
              · obtain ⟨h1, h2⟩ := hacc.2.2.2.1 j' (by omega) hjn'
                constructor
                · rw [ogVals_push hacc.1]; split_ifs <;> simp [h1]
                · rw [ogVals_push hacc.2.1]; split_ifs <;> simp [h2]
            · intro h p hp
              rw [ogVals_push hacc.1] at hp
              split_ifs at hp with hEq
              · rcases List.mem_append.mp hp with hp' | hp'
                · exact hacc.2.2.2.2.1 h p hp'
                · simp only [List.mem_singleton] at hp'; subst hp'; exact ⟨hi, hj, hEq.symm⟩
              · exact hacc.2.2.2.2.1 h p hp
            · intro h p hp
              rw [ogVals_push hacc.2.1] at hp
              split_ifs at hp with hEq
              · rcases List.mem_append.mp hp with hp' | hp'
                · exact hacc.2.2.2.2.2 h p hp'
                · simp only [List.mem_singleton] at hp'; subst hp'; exact ⟨hi, hj, hEq.symm⟩
              · exact hacc.2.2.2.2.2 h p hp)
        refine ⟨hinner.1, hinner.2.1, ?_, hinner.2.2.2.2.1, hinner.2.2.2.2.2⟩
        intro i' j' hi' hin' hj'
        by_cases hieq : i' = i
        · subst hieq; exact hinner.2.2.2.1 j' hj' hj'
        · exact hinner.2.2.1 i' j' (by omega) hin' hj')
    exact ⟨houter.1, houter.2.1, fun i j hi hj => houter.2.2.1 i j hi hi hj,
      houter.2.2.2.1, houter.2.2.2.2⟩
  -- Step 2: Peeling soundness
  let AliveSound : Array Bool → Prop := fun al =>
    al.size = n * n ∧
    ∀ (i j : Nat) (hi : i < n) (hj : j < n), al[i * n + j]! = false → (xBit i && yBit j) = false
  have hpeelPass_lr : ∀ al, AliveSound al → AliveSound (peelPass n al lrRl.1.buckets).1 := by
    intro al hal
    refine peelPass_inv n lrRl.1.buckets AliveSound al hal ?_
    intro h pairs curAl hmem hcur hne li lj hp_mem _ hp_uniq
    have hpairs_eq : pairs.toList = ogVals lrRl.1 h :=
      ogwf_mem_buckets_eq_vals hlrRl_spec.1 hmem
    rw [hpairs_eq] at hp_mem hp_uniq
    obtain ⟨hli, hlj, hprod⟩ := hlrRl_spec.2.2.2.1 h (li, lj) hp_mem
    have hkill : (xBit li && yBit lj) = false := by
      rw [hxy_zero li lj hli hlj]
      have hsum := hsumLR h
      simp only [hne, ↓reduceIte] at hsum
      have hsingle : (∑ i : Fin n, ∑ j : Fin n,
          if arr[i.1]'i.isLt * arr[j.1]'j.isLt = h then
            cA i.1 i.isLt * cB j.1 j.isLt else 0) = cA li hli * cB lj hlj := by
        rw [Finset.sum_eq_single ⟨li, hli⟩]
        · rw [Finset.sum_eq_single ⟨lj, hlj⟩]
          · simp [hprod]
          · intro j _ hjne
            split_ifs with hjeq
            · have hmemj := (hlrRl_spec.2.2.1 li j.1 hli j.isLt).1
              rw [hjeq] at hmemj
              have hal_f : curAl[li * n + j.1]! = false := by
                cases hval : curAl[li * n + j.1]!
                · rfl
                · exact absurd (Fin.ext (congrArg Prod.snd (hp_uniq (li, j.1) hmemj hval))) hjne
              exact (hxy_zero li j.1 hli j.isLt).mp (hcur.2 li j.1 hli j.isLt hal_f)
            · rfl
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro i _ hine
          apply Finset.sum_eq_zero; intro j _
          split_ifs with hjeq
          · have hmemij := (hlrRl_spec.2.2.1 i.1 j.1 i.isLt j.isLt).1
            rw [hjeq] at hmemij
            have hal_f : curAl[i.1 * n + j.1]! = false := by
              cases hval : curAl[i.1 * n + j.1]!
              · rfl
              · exact absurd (Fin.ext (congrArg Prod.fst (hp_uniq (i.1, j.1) hmemij hval))) hine
            exact (hxy_zero i.1 j.1 i.isLt j.isLt).mp (hcur.2 i.1 j.1 i.isLt j.isLt hal_f)
          · rfl
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [← hsingle, hsum]
    refine ⟨by simp [hcur.1], fun i j hi hj hfalse => ?_⟩
    have hidx_lt : i * n + j < curAl.size := by rw [hcur.1]; nlinarith
    have hlast_lt : li * n + lj < curAl.size := by rw [hcur.1]; nlinarith
    by_cases heq : i * n + j = li * n + lj
    · have hij_eq : i = li ∧ j = lj := by
        constructor
        · have := congrArg (· / n) heq
          have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
          rw [Nat.mul_comm i n, Nat.mul_comm li n] at this
          rwa [Nat.mul_add_div hn_pos, Nat.mul_add_div hn_pos,
            Nat.div_eq_of_lt hj, Nat.div_eq_of_lt hlj, add_zero, add_zero] at this
        · have := congrArg (· % n) heq
          rwa [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
            Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hlj] at this
      rw [hij_eq.1, hij_eq.2]; exact hkill
    · have hprev : curAl[i * n + j]! = false := by
        simp only [Array.set!_eq_setIfInBounds] at hfalse
        have hlt_set : i * n + j < (curAl.setIfInBounds (li * n + lj) false).size := by
          simpa using hidx_lt
        rw [getElem!_pos (curAl.setIfInBounds (li * n + lj) false) (i * n + j) hlt_set,
          Array.getElem_setIfInBounds_ne hidx_lt (Ne.symm heq)] at hfalse
        rw [getElem!_pos curAl (i * n + j) hidx_lt]; exact hfalse
      exact hcur.2 i j hi hj hprev
  have hpeelPass_rl : ∀ al, AliveSound al → AliveSound (peelPass n al lrRl.2.buckets).1 := by
    intro al hal
    refine peelPass_inv n lrRl.2.buckets AliveSound al hal ?_
    intro h pairs curAl hmem hcur hne li lj hp_mem _ hp_uniq
    have hpairs_eq : pairs.toList = ogVals lrRl.2 h :=
      ogwf_mem_buckets_eq_vals hlrRl_spec.2.1 hmem
    rw [hpairs_eq] at hp_mem hp_uniq
    obtain ⟨hli, hlj, hprod⟩ := hlrRl_spec.2.2.2.2 h (li, lj) hp_mem
    have hkill : (xBit li && yBit lj) = false := by
      rw [hxy_zero li lj hli hlj]
      have hsum := hsumRL h
      simp only [hne, ↓reduceIte] at hsum
      have hsingle : (∑ i : Fin n, ∑ j : Fin n,
          if arr[j.1]'j.isLt * arr[i.1]'i.isLt = h then
            cB j.1 j.isLt * cA i.1 i.isLt else 0) = cB lj hlj * cA li hli := by
        rw [Finset.sum_eq_single ⟨li, hli⟩]
        · rw [Finset.sum_eq_single ⟨lj, hlj⟩]
          · simp [hprod]
          · intro j _ hjne
            split_ifs with hjeq
            · have hmemj := (hlrRl_spec.2.2.1 li j.1 hli j.isLt).2
              rw [hjeq] at hmemj
              have hal_f : curAl[li * n + j.1]! = false := by
                cases hval : curAl[li * n + j.1]!
                · rfl
                · exact absurd (Fin.ext (congrArg Prod.snd (hp_uniq (li, j.1) hmemj hval))) hjne
              have hz := (hxy_zero li j.1 hli j.isLt).mp (hcur.2 li j.1 hli j.isLt hal_f)
              rcases mul_eq_zero.mp hz with h0 | h0 <;> simp [h0]
            · rfl
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro i _ hine
          apply Finset.sum_eq_zero; intro j _
          split_ifs with hjeq
          · have hmemij := (hlrRl_spec.2.2.1 i.1 j.1 i.isLt j.isLt).2
            rw [hjeq] at hmemij
            have hal_f : curAl[i.1 * n + j.1]! = false := by
              cases hval : curAl[i.1 * n + j.1]!
              · rfl
              · exact absurd (Fin.ext (congrArg Prod.fst (hp_uniq (i.1, j.1) hmemij hval))) hine
            have hz := (hxy_zero i.1 j.1 i.isLt j.isLt).mp (hcur.2 i.1 j.1 i.isLt j.isLt hal_f)
            rcases mul_eq_zero.mp hz with h0 | h0 <;> simp [h0]
          · rfl
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsingle] at hsum
      rcases mul_eq_zero.mp hsum with h0 | h0 <;> simp [h0]
    refine ⟨by simp [hcur.1], fun i j hi hj hfalse => ?_⟩
    have hidx_lt : i * n + j < curAl.size := by rw [hcur.1]; nlinarith
    have hlast_lt : li * n + lj < curAl.size := by rw [hcur.1]; nlinarith
    by_cases heq : i * n + j = li * n + lj
    · have hij_eq : i = li ∧ j = lj := by
        constructor
        · have := congrArg (· / n) heq
          have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
          rw [Nat.mul_comm i n, Nat.mul_comm li n] at this
          rwa [Nat.mul_add_div hn_pos, Nat.mul_add_div hn_pos,
            Nat.div_eq_of_lt hj, Nat.div_eq_of_lt hlj, add_zero, add_zero] at this
        · have := congrArg (· % n) heq
          rwa [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
            Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hlj] at this
      rw [hij_eq.1, hij_eq.2]; exact hkill
    · have hprev : curAl[i * n + j]! = false := by
        simp only [Array.set!_eq_setIfInBounds] at hfalse
        have hlt_set : i * n + j < (curAl.setIfInBounds (li * n + lj) false).size := by
          simpa using hidx_lt
        rw [getElem!_pos (curAl.setIfInBounds (li * n + lj) false) (i * n + j) hlt_set,
          Array.getElem_setIfInBounds_ne hidx_lt (Ne.symm heq)] at hfalse
        rw [getElem!_pos curAl (i * n + j) hidx_lt]; exact hfalse
      exact hcur.2 i j hi hj hprev
  have hpeelLoop : ∀ fuel al, AliveSound al →
      AliveSound (peelLoop n lrRl.1.buckets lrRl.2.buckets fuel al) := by
    intro fuel
    induction fuel with
    | zero => intro al hal; exact hal
    | succ f ih =>
      intro al hal
      dsimp only [peelLoop]
      have h1 := hpeelPass_lr al hal
      have h2 := hpeelPass_rl _ h1
      split_ifs
      · exact ih _ h2
      · exact h2
  set alive := peelLoop n lrRl.1.buckets lrRl.2.buckets (n * n) (Array.replicate (n * n) true)
  have halive : AliveSound alive := hpeelLoop (n * n) _ ⟨by simp, fun i j hi hj h => by
    have hlt : i * n + j < (Array.replicate (n * n) true).size := by simp; nlinarith
    rw [getElem!_pos (Array.replicate (n * n) true) (i * n + j) hlt, Array.getElem_replicate] at h
    cases h⟩
  -- Step 3: Build surviving pair array and satisfying assignment `a`
  let survArr : Array (Nat × Nat) :=
    Nat.fold n (init := #[]) fun i _ st =>
      Nat.fold n (init := st) fun j _ acc =>
        if alive[i * n + j]! then acc.push (i, j) else acc
  let a : Nat → Bool := fun v =>
    if v < n then xBit v
    else if v < 2 * n then yBit (v - n)
    else
      match survArr[v - 2 * n]? with
      | some (i, j) => xBit i && yBit j
      | none => false
  have ha_x : ∀ i < n, a i = xBit i := fun i hi => by simp [a, hi]
  have ha_y : ∀ j < n, a (n + j) = yBit j := fun j hj => by
    have h1 : ¬ (n + j < n) := by omega
    have h2 : n + j < 2 * n := by omega
    simp [a, h1, h2]
  obtain ⟨⟨g₁, g₂, hgne, hg₁, hg₂⟩, ⟨h₁, h₂, hhne, hh₁, hh₂⟩⟩ :=
    nontrivial_unit_two_elems u hnontriv
  let xs := Array.ofFn (n := n) fun i => i.1
  let ys := Array.ofFn (n := n) fun j => n + j.1
  have hxs_spec := atLeastTwoClauses_sound a xs (by
    obtain ⟨i₁, hi₁⟩ := List.mem_iff_get.mp (hA g₁ hg₁)
    obtain ⟨i₂, hi₂⟩ := List.mem_iff_get.mp (hA g₂ hg₂)
    have hi₁n : i₁.1 < n := hnW.symm ▸ i₁.isLt
    have hi₂n : i₂.1 < n := hnW.symm ▸ i₂.isLt
    refine ⟨i₁.1, i₂.1, by simp [xs, hi₁n], by simp [xs, hi₂n], fun heq => hgne (by
      rw [← hi₁, ← hi₂]; congr 1; exact Fin.ext heq), ?_, ?_⟩
    · simp only [xs, Array.getElem_ofFn, ha_x i₁.1 hi₁n, xBit, hi₁n, ↓reduceDIte,
        decide_eq_true_eq, cA]
      have hW : W[i₁.1] = g₁ := hi₁
      rw [hW]; exact Finsupp.mem_support_iff.mp hg₁
    · simp only [xs, Array.getElem_ofFn, ha_x i₂.1 hi₂n, xBit, hi₂n, ↓reduceDIte,
        decide_eq_true_eq, cA]
      have hW : W[i₂.1] = g₂ := hi₂
      rw [hW]; exact Finsupp.mem_support_iff.mp hg₂)
  have hys_spec := atLeastTwoClauses_sound a ys (by
    obtain ⟨j₁, hj₁⟩ := List.mem_iff_get.mp (hB h₁ hh₁)
    obtain ⟨j₂, hj₂⟩ := List.mem_iff_get.mp (hB h₂ hh₂)
    have hj₁n : j₁.1 < n := hnW.symm ▸ j₁.isLt
    have hj₂n : j₂.1 < n := hnW.symm ▸ j₂.isLt
    refine ⟨j₁.1, j₂.1, by simp [ys, hj₁n], by simp [ys, hj₂n], fun heq => hhne (by
      rw [← hj₁, ← hj₂]; congr 1; exact Fin.ext heq), ?_, ?_⟩
    · simp only [ys, Array.getElem_ofFn, ha_y j₁.1 hj₁n, yBit, hj₁n, ↓reduceDIte,
        decide_eq_true_eq, cB]
      have hW : W[j₁.1] = h₁ := hj₁
      rw [hW]; exact Finsupp.mem_support_iff.mp hh₁
    · simp only [ys, Array.getElem_ofFn, ha_y j₂.1 hj₂n, yBit, hj₂n, ↓reduceDIte,
        decide_eq_true_eq, cB]
      have hW : W[j₂.1] = h₂ := hj₂
      rw [hW]; exact Finsupp.mem_support_iff.mp hh₂)
  let initCls := atLeastTwoClauses xs ++ atLeastTwoClauses ys
  have hinit_sat : ∀ c ∈ initCls.toList, ClauseTrue a c := by
    intro c hc
    simp only [initCls, Array.toList_append, List.mem_append] at hc
    rcases hc with hc | hc
    · exact hxs_spec.1 c hc
    · exact hys_spec.1 c hc
  -- Step 4: Coupled second `Nat.fold`
  let stepPair : (i : Nat) → i < n → (j : Nat) → j < n →
      (Array BVS.Clause × Nat × OrderedGroups Q Nat × OrderedGroups Q Nat × Array (Nat × Nat)) →
      (Array BVS.Clause × Nat × OrderedGroups Q Nat × OrderedGroups Q Nat × Array (Nat × Nat)) :=
    fun i hi j hj (clsAcc, nvAcc, lr2Acc, rl2Acc, sAcc) =>
      let gi := arr[i]'hi
      let gj := arr[j]'hj
      if !alive[i * n + j]! then
        (clsAcc.push [(i, false), (n + j, false)], nvAcc, lr2Acc, rl2Acc, sAcc)
      else
        let v := nvAcc
        let cls' := (((clsAcc.push [(i, false), (n + j, false), (v, true)]).push
          [(v, false), (i, true)]).push [(v, false), (n + j, true)])
        (cls', nvAcc + 1, lr2Acc.push (gi * gj) v, rl2Acc.push (gj * gi) v, sAcc.push (i, j))
  let coupled := Nat.fold n
    (init := (initCls, 2 * n, OrderedGroups.empty, OrderedGroups.empty, #[])) fun i hi st =>
      Nat.fold n (init := st) fun j hj acc => stepPair i hi j hj acc
  let main4 := Nat.fold n (init := (initCls, 2 * n, OrderedGroups.empty, OrderedGroups.empty))
    fun i hi st =>
      let gi := arr[i]'hi
      Nat.fold n (init := st) fun j hj (clsAcc, nvAcc, lr2Acc, rl2Acc) =>
        let gj := arr[j]'hj
        if !alive[i * n + j]! then
          (clsAcc.push [(i, false), (n + j, false)], nvAcc, lr2Acc, rl2Acc)
        else
          let v := nvAcc
          let cls' := (((clsAcc.push [(i, false), (n + j, false), (v, true)]).push
            [(v, false), (i, true)]).push [(v, false), (n + j, true)])
          (cls', nvAcc + 1, lr2Acc.push (gi * gj) v, rl2Acc.push (gj * gi) v)
  have hcoupled_eq :
      (coupled.1, coupled.2.1, coupled.2.2.1, coupled.2.2.2.1) = main4 ∧
      coupled.2.2.2.2 = survArr := by
    let f1 : (i : Nat) → i < n →
        (Array BVS.Clause × Nat × OrderedGroups Q Nat × OrderedGroups Q Nat × Array (Nat × Nat)) →
        (Array BVS.Clause × Nat × OrderedGroups Q Nat × OrderedGroups Q Nat × Array (Nat × Nat)) :=
      fun i hi s => Nat.fold n (init := s) (fun j hj acc => stepPair i hi j hj acc)
    let f2 : (i : Nat) → i < n →
        (Array BVS.Clause × Nat × OrderedGroups Q Nat × OrderedGroups Q Nat) →
        (Array BVS.Clause × Nat × OrderedGroups Q Nat × OrderedGroups Q Nat) :=
      fun i hi s =>
        Nat.fold n (init := s) (fun j hj (clsAcc, nvAcc, lr2Acc, rl2Acc) =>
          let gi := arr[i]'hi; let gj := arr[j]'hj
          if !alive[i * n + j]! then
            (clsAcc.push [(i, false), (n + j, false)], nvAcc, lr2Acc, rl2Acc)
          else
            let v := nvAcc
            let cls' := (((clsAcc.push [(i, false), (n + j, false), (v, true)]).push
              [(v, false), (i, true)]).push [(v, false), (n + j, true)])
            (cls', nvAcc + 1, lr2Acc.push (gi * gj) v, rl2Acc.push (gj * gi) v))
    let f3 : (i : Nat) → i < n → Array (Nat × Nat) → Array (Nat × Nat) :=
      fun i _ s => Nat.fold n (init := s) (fun j _ acc =>
        if alive[i * n + j]! then acc.push (i, j) else acc)
    have hproj := nat_fold_ind n
      ((initCls, 2 * n, OrderedGroups.empty, OrderedGroups.empty, #[]),
       (initCls, 2 * n, OrderedGroups.empty, OrderedGroups.empty), #[])
      (fun i hi st => (f1 i hi st.1, f2 i hi st.2.1, f3 i hi st.2.2))
      (fun _ st => (st.1.1, st.1.2.1, st.1.2.2.1, st.1.2.2.2.1) = st.2.1 ∧ st.1.2.2.2.2 = st.2.2)
      ⟨rfl, rfl⟩
      (fun i hi st hst => by
        let g1 : (j : Nat) → j < n →
            (Array BVS.Clause × Nat × OrderedGroups Q Nat × OrderedGroups Q Nat × Array (Nat × Nat)) →
            (Array BVS.Clause × Nat × OrderedGroups Q Nat × OrderedGroups Q Nat × Array (Nat × Nat)) :=
          fun j hj a => stepPair i hi j hj a
        let g2 : (j : Nat) → j < n →
            (Array BVS.Clause × Nat × OrderedGroups Q Nat × OrderedGroups Q Nat) →
            (Array BVS.Clause × Nat × OrderedGroups Q Nat × OrderedGroups Q Nat) :=
          fun j hj (clsAcc, nvAcc, lr2Acc, rl2Acc) =>
            let gi := arr[i]'hi; let gj := arr[j]'hj
            if !alive[i * n + j]! then
              (clsAcc.push [(i, false), (n + j, false)], nvAcc, lr2Acc, rl2Acc)
            else
              let v := nvAcc
              let cls' := (((clsAcc.push [(i, false), (n + j, false), (v, true)]).push
                [(v, false), (i, true)]).push [(v, false), (n + j, true)])
              (cls', nvAcc + 1, lr2Acc.push (gi * gj) v, rl2Acc.push (gj * gi) v)
        let g3 : (j : Nat) → j < n → Array (Nat × Nat) → Array (Nat × Nat) :=
          fun j _ acc => if alive[i * n + j]! then acc.push (i, j) else acc
        have hinner := nat_fold_ind n (st.1, st.2.1, st.2.2)
          (fun j hj acc => (g1 j hj acc.1, g2 j hj acc.2.1, g3 j hj acc.2.2))
          (fun _ acc => (acc.1.1, acc.1.2.1, acc.1.2.2.1, acc.1.2.2.2.1) = acc.2.1 ∧
            acc.1.2.2.2.2 = acc.2.2)
          hst
          (fun j hj acc hacc => by
            rcases acc with ⟨⟨c1, nv1, l1, r1, s1⟩, ⟨c2, nv2, l2, r2⟩, s2⟩
            rcases hacc with ⟨heq1, heq2⟩
            simp only [Prod.mk.injEq] at heq1
            rcases heq1 with ⟨rfl, rfl, rfl, rfl⟩
            dsimp only at heq2
            rw [heq2]
            dsimp only [g1, g2, g3, stepPair]
            cases alive[i * n + j]! <;> simp)
        have hsp := nat_fold_split3 n st.1 st.2.1 st.2.2 g1 g2 g3
        rw [hsp] at hinner
        exact hinner)
    have hsp := nat_fold_split3 n (initCls, 2 * n, OrderedGroups.empty, OrderedGroups.empty, #[])
      (initCls, 2 * n, OrderedGroups.empty, OrderedGroups.empty) #[] f1 f2 f3
    rw [hsp] at hproj
    exact hproj
  let Inv4 (m1 : Nat) (st : Array BVS.Clause × Nat × OrderedGroups Q Nat ×
      OrderedGroups Q Nat × Array (Nat × Nat)) : Prop :=
    let (cls, nv, lr2, rl2, sAcc) := st
    nv = 2 * n + sAcc.size ∧ OGWF lr2 ∧ OGWF rl2 ∧
    (∀ k (hk : k < sAcc.size), (sAcc[k]'hk).1 < n ∧ (sAcc[k]'hk).2 < n) ∧
    (∀ (S : Array (Nat × Nat)) (hSize : sAcc.size ≤ S.size),
      (∀ k (hk : k < sAcc.size), S[k]'(Nat.lt_of_lt_of_le hk hSize) = sAcc[k]'hk) →
      let aS : Nat → Bool := fun v =>
        if v < n then xBit v
        else if v < 2 * n then yBit (v - n)
        else match S[v - 2 * n]? with | some (i, j) => xBit i && yBit j | none => false
      (∀ c ∈ cls.toList, ClauseTrue aS c)) ∧
    (∀ i j (hi : i < m1) (hin : i < n) (hj : j < n),
      alive[i * n + j]! = true →
      ∃ k, ∃ (hk : k < sAcc.size),
        sAcc[k]'hk = (i, j) ∧
        (2 * n + k) ∈ ogVals lr2 (arr[i]'hin * arr[j]'hj) ∧
        (2 * n + k) ∈ ogVals rl2 (arr[j]'hj * arr[i]'hin)) ∧
    (∀ h v, v ∈ ogVals lr2 h →
      ∃ k, ∃ (hk : k < sAcc.size), v = 2 * n + k ∧
        let p := sAcc[k]'hk
        ∃ (hp1 : p.1 < n) (hp2 : p.2 < n), arr[p.1]'hp1 * arr[p.2]'hp2 = h) ∧
    (∀ h v, v ∈ ogVals rl2 h →
      ∃ k, ∃ (hk : k < sAcc.size), v = 2 * n + k ∧
        let p := sAcc[k]'hk
        ∃ (hp1 : p.1 < n) (hp2 : p.2 < n), arr[p.2]'hp2 * arr[p.1]'hp1 = h)
  have haS_x : ∀ (S : Array (Nat × Nat)) i, i < n →
      (if i < n then xBit i else if i < 2 * n then yBit (i - n)
       else match S[i - 2 * n]? with | some (p, q) => xBit p && yBit q | none => false) = xBit i :=
    fun _ i hi => by simp [hi]
  have haS_y : ∀ (S : Array (Nat × Nat)) j, j < n →
      (if n + j < n then xBit (n + j) else if n + j < 2 * n then yBit (n + j - n)
       else match S[n + j - 2 * n]? with | some (p, q) => xBit p && yBit q | none => false) =
      yBit j :=
    fun _ j hj => by
      have h1 : ¬ (n + j < n) := by omega
      have h2 : n + j < 2 * n := by omega
      simp [h1, h2]
  have hinit_sat_S : ∀ (S : Array (Nat × Nat)),
      let aS : Nat → Bool := fun v =>
        if v < n then xBit v
        else if v < 2 * n then yBit (v - n)
        else match S[v - 2 * n]? with | some (i, j) => xBit i && yBit j | none => false
      ∀ c ∈ initCls.toList, ClauseTrue aS c := by
    intro S aS c hc
    have hagree : ∀ v < 2 * n, aS v = a v := fun v hv => by dsimp only [aS, a]; split_ifs <;> rfl
    have hvars : ∀ l ∈ c, l.1 < 2 * n := by
      intro l hl
      simp only [initCls, Array.toList_append, List.mem_append] at hc
      rcases hc with hc | hc
      · obtain ⟨i, hi, hli⟩ := hxs_spec.2 c hc l hl
        have hi' : i < n := by simpa [xs] using hi
        rw [hli]; simp only [xs, Array.getElem_ofFn]; omega
      · obtain ⟨j, hj, hlj⟩ := hys_spec.2 c hc l hl
        have hj' : j < n := by simpa [ys] using hj
        rw [hlj]; simp only [ys, Array.getElem_ofFn]; omega
    exact clauseTrue_of_agree hagree hvars (hinit_sat c hc)
  have hcoupled_inv : Inv4 n coupled := by
    apply nat_fold_ind n
      (initCls, 2 * n, OrderedGroups.empty, OrderedGroups.empty, #[])
      (fun i hi st => Nat.fold n (init := st) fun j hj acc => stepPair i hi j hj acc)
      Inv4
    · refine ⟨by simp, ogwf_empty, ogwf_empty, fun k hk => by simp at hk,
        fun S _ _ => hinit_sat_S S, fun _ _ hi => by omega,
        fun _ _ hv => by simp [ogVals_empty] at hv,
        fun _ _ hv => by simp [ogVals_empty] at hv⟩
    · intro i hi st hst
      let InvInner (m2 : Nat) (acc : Array BVS.Clause × Nat × OrderedGroups Q Nat ×
          OrderedGroups Q Nat × Array (Nat × Nat)) : Prop :=
        let (cls, nv, lr2, rl2, sAcc) := acc
        nv = 2 * n + sAcc.size ∧ OGWF lr2 ∧ OGWF rl2 ∧
        (∀ k (hk : k < sAcc.size), (sAcc[k]'hk).1 < n ∧ (sAcc[k]'hk).2 < n) ∧
        (∀ (S : Array (Nat × Nat)) (hSize : sAcc.size ≤ S.size),
          (∀ k (hk : k < sAcc.size), S[k]'(Nat.lt_of_lt_of_le hk hSize) = sAcc[k]'hk) →
          let aS : Nat → Bool := fun v =>
            if v < n then xBit v
            else if v < 2 * n then yBit (v - n)
            else match S[v - 2 * n]? with | some (p, q) => xBit p && yBit q | none => false
          (∀ c ∈ cls.toList, ClauseTrue aS c)) ∧
        (∀ i' j' (hi' : i' < i) (hin' : i' < n) (hj' : j' < n),
          alive[i' * n + j']! = true →
          ∃ k, ∃ (hk : k < sAcc.size),
            sAcc[k]'hk = (i', j') ∧
            (2 * n + k) ∈ ogVals lr2 (arr[i']'hin' * arr[j']'hj') ∧
            (2 * n + k) ∈ ogVals rl2 (arr[j']'hj' * arr[i']'hin')) ∧
        (∀ j' (hj' : j' < m2) (hjn' : j' < n),
          alive[i * n + j']! = true →
          ∃ k, ∃ (hk : k < sAcc.size),
            sAcc[k]'hk = (i, j') ∧
            (2 * n + k) ∈ ogVals lr2 (arr[i]'hi * arr[j']'hjn') ∧
            (2 * n + k) ∈ ogVals rl2 (arr[j']'hjn' * arr[i]'hi)) ∧
        (∀ h v, v ∈ ogVals lr2 h →
          ∃ k, ∃ (hk : k < sAcc.size), v = 2 * n + k ∧
            let p := sAcc[k]'hk
            ∃ (hp1 : p.1 < n) (hp2 : p.2 < n), arr[p.1]'hp1 * arr[p.2]'hp2 = h) ∧
        (∀ h v, v ∈ ogVals rl2 h →
          ∃ k, ∃ (hk : k < sAcc.size), v = 2 * n + k ∧
            let p := sAcc[k]'hk
            ∃ (hp1 : p.1 < n) (hp2 : p.2 < n), arr[p.2]'hp2 * arr[p.1]'hp1 = h)
      have hinner : InvInner n (Nat.fold n (init := st) fun j hj acc => stepPair i hi j hj acc) := by
        apply nat_fold_ind n st (fun j hj acc => stepPair i hi j hj acc) InvInner
        · exact ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1,
            hst.2.2.2.2.2.1, fun _ hj => by omega,
            hst.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2⟩
        · intro j hj ⟨cls, nv, lr2, rl2, sAcc⟩ hacc
          obtain ⟨hnv, hlr2, hrl2, hbd, hsat, hprev, hcur, hlr_back, hrl_back⟩ := hacc
          dsimp only [stepPair]
          cases hal : alive[i * n + j]!
          · simp only [Bool.not_false, ↓reduceIte]
            refine ⟨hnv, hlr2, hrl2, hbd, ?_, hprev, ?_, hlr_back, hrl_back⟩
            · intro S hSize hS aS c hc
              simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hc
              rcases hc with hc | rfl
              · exact hsat S hSize hS c hc
              · have hfalse := halive.2 i j hi hj hal
                rcases Bool.and_eq_false_iff.mp hfalse with hx0 | hy0
                · exact clauseTrue_of_mem (v := i) (b := false) (by simp)
                    (by dsimp only [aS]; rw [haS_x S i hi, hx0])
                · exact clauseTrue_of_mem (v := n + j) (b := false) (by simp)
                    (by dsimp only [aS]; rw [haS_y S j hj, hy0])
            · intro j' hj' hjn' hal'
              by_cases hjeq : j' = j
              · subst hjeq; rw [hal] at hal'; cases hal'
              · exact hcur j' (by omega) hjn' hal'
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            let v := nv
            have hv_eq : v = 2 * n + sAcc.size := hnv
            refine ⟨by simp [hnv]; omega, ogwf_push hlr2 _ _, ogwf_push hrl2 _ _,
              fun k hk => by
                by_cases hlt : k < sAcc.size
                · rw [Array.getElem_push_lt hlt]; exact hbd k hlt
                · have heq : k = sAcc.size := by simp at hk; omega
                  subst heq; rw [Array.getElem_push_eq]; exact ⟨hi, hj⟩,
              ?_, ?_, ?_, ?_, ?_⟩
            · intro S hSize hS aS c hc
              have hSize_prev : sAcc.size ≤ S.size := by rw [Array.size_push] at hSize; omega
              have hS_prev : ∀ k (hk : k < sAcc.size),
                  S[k]'(Nat.lt_of_lt_of_le hk hSize_prev) = sAcc[k]'hk := fun k hk => by
                have h1 := hS k (by rw [Array.size_push]; omega)
                rwa [Array.getElem_push_lt hk] at h1
              have hltS : sAcc.size < S.size := by rw [Array.size_push] at hSize; omega
              have hSv : S[sAcc.size]'hltS = (i, j) := by
                have h1 := hS sAcc.size (by rw [Array.size_push]; omega)
                rwa [Array.getElem_push_eq] at h1
              have haSv : (if v < n then xBit v else if v < 2 * n then yBit (v - n)
                  else match S[v - 2 * n]? with | some (p, q) => xBit p && yBit q | none => false) =
                  (xBit i && yBit j) := by
                have h1 : ¬ (v < n) := by omega
                have h2 : ¬ (v < 2 * n) := by omega
                have h3 : v - 2 * n = sAcc.size := by omega
                simp [h1, h2, h3, Array.getElem?_eq_getElem hltS, hSv]
              simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hc
              rcases hc with ((hc | rfl) | rfl) | rfl
              · exact hsat S hSize_prev hS_prev c hc
              · cases hxi : xBit i
                · exact clauseTrue_of_mem (v := i) (b := false) (by simp)
                    (by dsimp only [aS]; rw [haS_x S i hi, hxi])
                · cases hyj : yBit j
                  · exact clauseTrue_of_mem (v := n + j) (b := false) (by simp)
                      (by dsimp only [aS]; rw [haS_y S j hj, hyj])
                  · exact clauseTrue_of_mem (v := v) (b := true) (by simp [v])
                      (by dsimp only [aS]; rw [haSv, hxi, hyj]; rfl)
              · cases hxi : xBit i
                · exact clauseTrue_of_mem (v := v) (b := false) (by simp [v])
                    (by dsimp only [aS]; rw [haSv, hxi]; rfl)
                · exact clauseTrue_of_mem (v := i) (b := true) (by simp)
                    (by dsimp only [aS]; rw [haS_x S i hi, hxi])
              · cases hyj : yBit j
                · exact clauseTrue_of_mem (v := v) (b := false) (by simp [v])
                    (by dsimp only [aS]; rw [haSv, hyj, Bool.and_false])
                · exact clauseTrue_of_mem (v := n + j) (b := true) (by simp)
                    (by dsimp only [aS]; rw [haS_y S j hj, hyj])
            · intro i' j' hi' hin' hj' hal'
              obtain ⟨k, hk, hget, hlr_mem, hrl_mem⟩ := hprev i' j' hi' hin' hj' hal'
              refine ⟨k, by simp; omega, by rw [Array.getElem_push_lt hk]; exact hget, ?_, ?_⟩
              · rw [ogVals_push hlr2]; split_ifs <;> simp [hlr_mem]
              · rw [ogVals_push hrl2]; split_ifs <;> simp [hrl_mem]
            · intro j' hj' hjn' hal'
              by_cases hjeq : j' = j
              · subst hjeq
                refine ⟨sAcc.size, by simp, by simp, ?_, ?_⟩
                · rw [ogVals_push hlr2, if_pos rfl]
                  simp [v, hv_eq]
                · rw [ogVals_push hrl2, if_pos rfl]
                  simp [v, hv_eq]
              · obtain ⟨k, hk, hget, hlr_mem, hrl_mem⟩ := hcur j' (by omega) hjn' hal'
                refine ⟨k, by simp; omega, by rw [Array.getElem_push_lt hk]; exact hget, ?_, ?_⟩
                · rw [ogVals_push hlr2]; split_ifs <;> simp [hlr_mem]
                · rw [ogVals_push hrl2]; split_ifs <;> simp [hrl_mem]
            · intro h w hw
              rw [ogVals_push hlr2] at hw
              split_ifs at hw with hEq
              · rcases List.mem_append.mp hw with hw' | hw'
                · obtain ⟨k, hk, hweq, hp1, hp2, hprod⟩ := hlr_back h w hw'
                  have hk' : k < (sAcc.push (i, j)).size := by simp; omega
                  have hpeq : (sAcc.push (i, j))[k]'hk' = sAcc[k]'hk := Array.getElem_push_lt hk
                  refine ⟨k, hk', hweq, hpeq ▸ hp1, hpeq ▸ hp2, ?_⟩
                  simpa only [hpeq] using hprod
                · simp only [List.mem_singleton] at hw'; subst hw'
                  have hk' : sAcc.size < (sAcc.push (i, j)).size := by simp
                  have hpeq : (sAcc.push (i, j))[sAcc.size]'hk' = (i, j) := Array.getElem_push_eq
                  refine ⟨sAcc.size, hk', hv_eq, by rw [hpeq]; exact hi, by rw [hpeq]; exact hj, ?_⟩
                  simpa only [hpeq] using hEq.symm
              · obtain ⟨k, hk, hweq, hp1, hp2, hprod⟩ := hlr_back h w hw
                have hk' : k < (sAcc.push (i, j)).size := by simp; omega
                have hpeq : (sAcc.push (i, j))[k]'hk' = sAcc[k]'hk := Array.getElem_push_lt hk
                refine ⟨k, hk', hweq, hpeq ▸ hp1, hpeq ▸ hp2, ?_⟩
                simpa only [hpeq] using hprod
            · intro h w hw
              rw [ogVals_push hrl2] at hw
              split_ifs at hw with hEq
              · rcases List.mem_append.mp hw with hw' | hw'
                · obtain ⟨k, hk, hweq, hp1, hp2, hprod⟩ := hrl_back h w hw'
                  have hk' : k < (sAcc.push (i, j)).size := by simp; omega
                  have hpeq : (sAcc.push (i, j))[k]'hk' = sAcc[k]'hk := Array.getElem_push_lt hk
                  refine ⟨k, hk', hweq, hpeq ▸ hp1, hpeq ▸ hp2, ?_⟩
                  simpa only [hpeq] using hprod
                · simp only [List.mem_singleton] at hw'; subst hw'
                  have hk' : sAcc.size < (sAcc.push (i, j)).size := by simp
                  have hpeq : (sAcc.push (i, j))[sAcc.size]'hk' = (i, j) := Array.getElem_push_eq
                  refine ⟨sAcc.size, hk', hv_eq, by rw [hpeq]; exact hi, by rw [hpeq]; exact hj, ?_⟩
                  simpa only [hpeq] using hEq.symm
              · obtain ⟨k, hk, hweq, hp1, hp2, hprod⟩ := hrl_back h w hw
                have hk' : k < (sAcc.push (i, j)).size := by simp; omega
                have hpeq : (sAcc.push (i, j))[k]'hk' = sAcc[k]'hk := Array.getElem_push_lt hk
                refine ⟨k, hk', hweq, hpeq ▸ hp1, hpeq ▸ hp2, ?_⟩
                simpa only [hpeq] using hprod
      refine ⟨hinner.1, hinner.2.1, hinner.2.2.1, hinner.2.2.2.1, hinner.2.2.2.2.1, ?_,
        hinner.2.2.2.2.2.2.2.1, hinner.2.2.2.2.2.2.2.2⟩
      intro i' j' hi' hin' hj' hal'
      by_cases hieq : i' = i
      · subst hieq; exact hinner.2.2.2.2.2.2.1 j' hj' hj' hal'
      · exact hinner.2.2.2.2.2.1 i' j' (by omega) hin' hj' hal'
  -- Step 5: Verify `emitUniv2Fibres`
  obtain ⟨_, hlr2_wf, hrl2_wf, _, hcls_sat_gen, hsurv_fwd, hlr2_back, hrl2_back⟩ := hcoupled_inv
  have hcls_sat : ∀ c ∈ coupled.1.toList, ClauseTrue a c := by
    have hsat' := hcls_sat_gen coupled.2.2.2.2 le_rfl (fun _ _ => rfl)
    intro c hc
    have hagree : (fun v => if v < n then xBit v else if v < 2 * n then yBit (v - n)
        else match coupled.2.2.2.2[v - 2 * n]? with
          | some (i, j) => xBit i && yBit j | none => false) = a := by
      funext v; simp only [a, hcoupled_eq.2]
    rw [← hagree]; exact hsat' c hc
  have ha_surv : ∀ k (hk : k < coupled.2.2.2.2.size),
      a (2 * n + k) = (xBit (coupled.2.2.2.2[k]'hk).1 && yBit (coupled.2.2.2.2[k]'hk).2) := by
    intro k hk
    have hk' : k < survArr.size := hcoupled_eq.2 ▸ hk
    have h1 : ¬ (2 * n + k < n) := by omega
    have h2 : ¬ (2 * n + k < 2 * n) := by omega
    simp [a, h1, h2, Array.getElem?_eq_getElem hk', hcoupled_eq.2]
  have hemit_sound : ∀ (fibs : OrderedGroups Q Nat) (acc : Array BVS.Clause),
      OGWF fibs →
      (∀ c ∈ acc.toList, ClauseTrue a c) →
      (∀ vs, fibs.get? (1 : Q) = some vs → ∃ v ∈ vs.toList, a v = true) →
      (∀ h vs, h ≠ (1 : Q) → (h, vs) ∈ fibs.buckets.toList →
        ∀ k (hk : k < vs.size), a (vs[k]'hk) = true →
          ∃ m, ∃ (hm : m < vs.size), m ≠ k ∧ a (vs[m]'hm) = true) →
      ∀ c ∈ (emitUniv2Fibres fibs acc).toList, ClauseTrue a c := by
    intro fibs acc _ hacc_sat hid_sat hnonid_sat
    unfold emitUniv2Fibres
    have hout0 : ∀ c ∈ (match fibs.get? (1 : Q) with
        | some vs => acc.push (vs.toList.map fun v => (v, true))
        | none => acc).toList, ClauseTrue a c := by
      cases hget : fibs.get? (1 : Q) with
      | none => exact hacc_sat
      | some vs =>
        intro c hc
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hc
        rcases hc with hc | rfl
        · exact hacc_sat c hc
        · obtain ⟨v, hv, hav⟩ := hid_sat vs hget
          exact clauseTrue_of_mem (List.mem_map.mpr ⟨v, hv, rfl⟩) hav
    rw [← Array.foldl_toList]
    have hfold : ∀ (bs : List (Q × Array Nat)) (out : Array BVS.Clause),
        (∀ b ∈ bs, b ∈ fibs.buckets.toList) →
        (∀ c ∈ out.toList, ClauseTrue a c) →
        ∀ c ∈ (bs.foldl (fun out (h, vs) =>
          if h ≠ (1 : Q) then
            if vs.size == 2 then
              let v0 := vs[0]!
              let v1 := vs[1]!
              (out.push [(v0, false), (v1, true)]).push [(v0, true), (v1, false)]
            else if vs.size > 2 then
              Nat.fold vs.size (init := out) fun k hk out' =>
                let cl := Nat.fold vs.size (init := #[(vs[k]'hk, false)]) fun m hm cl' =>
                  if m != k then cl'.push (vs[m]'hm, true) else cl'
                out'.push cl.toList
            else out
          else out) out).toList, ClauseTrue a c := by
      intro bs
      induction bs with
      | nil => intro out _ hout; exact hout
      | cons b bs ih =>
        intro out hbs hout
        rcases b with ⟨h, vs⟩
        apply ih _ (fun x hx => hbs x (List.mem_cons_of_mem _ hx))
        have hmem := hbs (h, vs) (List.mem_cons_self ..)
        dsimp only
        split_ifs with hne hsz2 hszgt2
        · have hsz : vs.size = 2 := beq_iff_eq.mp hsz2
          have h0 : 0 < vs.size := by omega
          have h1 : 1 < vs.size := by omega
          intro c hc
          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hc
          rcases hc with (hc | rfl) | rfl
          · exact hout c hc
          · cases hv0 : a (vs[0]'h0)
            · exact clauseTrue_of_mem (by simp [getElem!_pos vs 0 h0]) hv0
            · obtain ⟨m, hm, hm0, havm⟩ := hnonid_sat h vs hne hmem 0 h0 hv0
              have hm1 : m = 1 := by omega
              subst hm1; exact clauseTrue_of_mem (by simp [getElem!_pos vs 1 h1]) havm
          · cases hv1 : a (vs[1]'h1)
            · exact clauseTrue_of_mem (by simp [getElem!_pos vs 1 h1]) hv1
            · obtain ⟨m, hm, hm1, havm⟩ := hnonid_sat h vs hne hmem 1 h1 hv1
              have hm0 : m = 0 := by omega
              subst hm0; exact clauseTrue_of_mem (by simp [getElem!_pos vs 0 h0]) havm
        · apply nat_fold_ind vs.size out
            (fun k hk out' =>
              let cl := Nat.fold vs.size (init := #[(vs[k]'hk, false)]) fun m hm cl' =>
                if m != k then cl'.push (vs[m]'hm, true) else cl'
              out'.push cl.toList)
            (fun _ out' => ∀ c ∈ out'.toList, ClauseTrue a c)
            hout
            (fun k hk out' hout' c hc => by
              simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hc
              rcases hc with hc | rfl
              · exact hout' c hc
              · have hcl := nat_fold_ind vs.size #[(vs[k]'hk, false)]
                  (fun m hm cl' => if m != k then cl'.push (vs[m]'hm, true) else cl')
                  (fun t cl' => (vs[k]'hk, false) ∈ cl'.toList ∧
                    ∀ m (hm : m < t) (hmv : m < vs.size), m ≠ k → (vs[m]'hmv, true) ∈ cl'.toList)
                  ⟨by simp, fun _ hm => by omega⟩
                  (fun m hm cl' ⟨hneg, hpos⟩ => by
                    by_cases hmk : m = k
                    · subst hmk
                      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                      exact ⟨hneg, fun r hr hrv hrne => hpos r (by omega) hrv hrne⟩
                    · have hbne : (m != k) = true := bne_iff_ne.mpr hmk
                      simp only [hbne, ↓reduceIte]
                      refine ⟨by simp [hneg], fun r hr hrv hrne => ?_⟩
                      simp only [Array.toList_push, List.mem_append, List.mem_singleton]
                      by_cases hrm : r = m
                      · subst hrm; right; rfl
                      · left; exact hpos r (by omega) hrv hrne)
                cases hvk : a (vs[k]'hk)
                · exact clauseTrue_of_mem hcl.1 hvk
                · obtain ⟨m, hm, hmk, havm⟩ := hnonid_sat h vs hne hmem k hk hvk
                  exact clauseTrue_of_mem (hcl.2 m hm hm hmk) havm)
        · exact hout
        · exact hout
    exact hfold fibs.buckets.toList _ (fun _ h => h) hout0
  have hlr2_id : ∀ vs, coupled.2.2.1.get? (1 : Q) = some vs → ∃ v ∈ vs.toList, a v = true := by
    intro vs hget
    have hvals : vs.toList = ogVals coupled.2.2.1 1 := by simp [ogVals, hget]
    have hsum1 := hsumLR 1; simp only [↓reduceIte] at hsum1
    have hex : ∃ i j : Fin n, arr[i.1]'i.isLt * arr[j.1]'j.isLt = 1 ∧
        cA i.1 i.isLt * cB j.1 j.isLt ≠ 0 := by
      by_contra hnone; push Not at hnone
      have hz : (∑ i : Fin n, ∑ j : Fin n,
          if arr[i.1]'i.isLt * arr[j.1]'j.isLt = 1 then
            cA i.1 i.isLt * cB j.1 j.isLt else 0) = 0 := by
        apply Finset.sum_eq_zero; intro i _
        apply Finset.sum_eq_zero; intro j _
        split_ifs with heq
        · exact hnone i j heq
        · rfl
      rw [hz] at hsum1; exact zero_ne_one hsum1
    obtain ⟨i, j, hprod, hne0⟩ := hex
    have hxyT : (xBit i.1 && yBit j.1) = true := (hxy_true i.1 j.1 i.isLt j.isLt).mpr hne0
    have halT : alive[i.1 * n + j.1]! = true := by
      cases hval : alive[i.1 * n + j.1]!
      · exact absurd (halive.2 i.1 j.1 i.isLt j.isLt hval) (by rw [hxyT]; decide)
      · rfl
    obtain ⟨k, hk, hgetk, hmem_lr, _⟩ := hsurv_fwd i.1 j.1 i.isLt i.isLt j.isLt halT
    rw [hprod, ← hvals] at hmem_lr
    exact ⟨2 * n + k, hmem_lr, by rw [ha_surv k hk, hgetk]; exact hxyT⟩
  have hlr2_nonid : ∀ h vs, h ≠ (1 : Q) → (h, vs) ∈ coupled.2.2.1.buckets.toList →
      ∀ idx (hidx : idx < vs.size), a (vs[idx]'hidx) = true →
        ∃ m, ∃ (hm : m < vs.size), m ≠ idx ∧ a (vs[m]'hm) = true := by
    intro h vs hne hmem idx hidx hav
    have hvals : vs.toList = ogVals coupled.2.2.1 h := ogwf_mem_buckets_eq_vals hlr2_wf hmem
    have hv_mem : vs[idx]'hidx ∈ ogVals coupled.2.2.1 h := hvals ▸ Array.getElem_mem_toList hidx
    obtain ⟨k, hk, hveq, hp1, hp2, hprod⟩ := hlr2_back h (vs[idx]'hidx) hv_mem
    set p := coupled.2.2.2.2[k]'hk
    have hxyT : (xBit p.1 && yBit p.2) = true := by rw [hveq, ha_surv k hk] at hav; exact hav
    have hne0 : cA p.1 hp1 * cB p.2 hp2 ≠ 0 := (hxy_true p.1 p.2 hp1 hp2).mp hxyT
    have hsum0 := hsumLR h; simp only [hne, ↓reduceIte] at hsum0
    have hex_other : ∃ i' j' : Fin n, (i'.1, j'.1) ≠ p ∧
        arr[i'.1]'i'.isLt * arr[j'.1]'j'.isLt = h ∧ cA i'.1 i'.isLt * cB j'.1 j'.isLt ≠ 0 := by
      by_contra hnone; push Not at hnone
      have hsingle : (∑ i : Fin n, ∑ j : Fin n,
          if arr[i.1]'i.isLt * arr[j.1]'j.isLt = h then
            cA i.1 i.isLt * cB j.1 j.isLt else 0) = cA p.1 hp1 * cB p.2 hp2 := by
        rw [Finset.sum_eq_single ⟨p.1, hp1⟩]
        · rw [Finset.sum_eq_single ⟨p.2, hp2⟩]
          · have hprod' : arr[p.1]'hp1 * arr[p.2]'hp2 = h := hprod
            rw [if_pos hprod']
          · intro j _ hjne
            split_ifs with heq
            · exact hnone ⟨p.1, hp1⟩ j (fun hp => hjne (Fin.ext (congrArg Prod.snd hp))) heq
            · rfl
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro i _ hine
          apply Finset.sum_eq_zero; intro j _
          split_ifs with heq
          · exact hnone i j (fun hp => hine (Fin.ext (congrArg Prod.fst hp))) heq
          · rfl
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hsingle] at hsum0; exact hne0 hsum0
    obtain ⟨i', j', hne_p, hprod', hne0'⟩ := hex_other
    have hxyT' : (xBit i'.1 && yBit j'.1) = true := (hxy_true i'.1 j'.1 i'.isLt j'.isLt).mpr hne0'
    have halT' : alive[i'.1 * n + j'.1]! = true := by
      cases hval : alive[i'.1 * n + j'.1]!
      · exact absurd (halive.2 i'.1 j'.1 i'.isLt j'.isLt hval) (by rw [hxyT']; decide)
      · rfl
    obtain ⟨k', hk', hgetk', hmem_lr', _⟩ := hsurv_fwd i'.1 j'.1 i'.isLt i'.isLt j'.isLt halT'
    rw [hprod', ← hvals] at hmem_lr'
    obtain ⟨m, hm, hvm⟩ := Array.mem_iff_getElem.mp (by simpa using hmem_lr')
    have hmne : m ≠ idx := by
      intro heqm; subst heqm
      have hkeq : k' = k := by have := hvm.symm.trans hveq; omega
      subst hkeq; exact hne_p hgetk'.symm
    exact ⟨m, hm, hmne, by rw [hvm, ha_surv k' hk', hgetk']; exact hxyT'⟩
  have hrl2_id : ∀ vs, coupled.2.2.2.1.get? (1 : Q) = some vs → ∃ v ∈ vs.toList, a v = true := by
    intro vs hget
    have hvals : vs.toList = ogVals coupled.2.2.2.1 1 := by simp [ogVals, hget]
    have hsum1 := hsumRL 1; simp only [↓reduceIte] at hsum1
    have hex : ∃ i j : Fin n, arr[j.1]'j.isLt * arr[i.1]'i.isLt = 1 ∧
        cB j.1 j.isLt * cA i.1 i.isLt ≠ 0 := by
      by_contra hnone; push Not at hnone
      have hz : (∑ i : Fin n, ∑ j : Fin n,
          if arr[j.1]'j.isLt * arr[i.1]'i.isLt = 1 then
            cB j.1 j.isLt * cA i.1 i.isLt else 0) = 0 := by
        apply Finset.sum_eq_zero; intro i _
        apply Finset.sum_eq_zero; intro j _
        split_ifs with heq
        · exact hnone i j heq
        · rfl
      rw [hz] at hsum1; exact zero_ne_one hsum1
    obtain ⟨i, j, hprod, hne0⟩ := hex
    have hne0_comm : cA i.1 i.isLt * cB j.1 j.isLt ≠ 0 :=
      mul_ne_zero (right_ne_zero_of_mul hne0) (left_ne_zero_of_mul hne0)
    have hxyT : (xBit i.1 && yBit j.1) = true := (hxy_true i.1 j.1 i.isLt j.isLt).mpr hne0_comm
    have halT : alive[i.1 * n + j.1]! = true := by
      cases hval : alive[i.1 * n + j.1]!
      · exact absurd (halive.2 i.1 j.1 i.isLt j.isLt hval) (by rw [hxyT]; decide)
      · rfl
    obtain ⟨k, hk, hgetk, _, hmem_rl⟩ := hsurv_fwd i.1 j.1 i.isLt i.isLt j.isLt halT
    rw [hprod, ← hvals] at hmem_rl
    exact ⟨2 * n + k, hmem_rl, by rw [ha_surv k hk, hgetk]; exact hxyT⟩
  have hrl2_nonid : ∀ h vs, h ≠ (1 : Q) → (h, vs) ∈ coupled.2.2.2.1.buckets.toList →
      ∀ idx (hidx : idx < vs.size), a (vs[idx]'hidx) = true →
        ∃ m, ∃ (hm : m < vs.size), m ≠ idx ∧ a (vs[m]'hm) = true := by
    intro h vs hne hmem idx hidx hav
    have hvals : vs.toList = ogVals coupled.2.2.2.1 h := ogwf_mem_buckets_eq_vals hrl2_wf hmem
    have hv_mem : vs[idx]'hidx ∈ ogVals coupled.2.2.2.1 h := hvals ▸ Array.getElem_mem_toList hidx
    obtain ⟨k, hk, hveq, hp1, hp2, hprod⟩ := hrl2_back h (vs[idx]'hidx) hv_mem
    set p := coupled.2.2.2.2[k]'hk
    have hxyT : (xBit p.1 && yBit p.2) = true := by rw [hveq, ha_surv k hk] at hav; exact hav
    have hne0_ab : cA p.1 hp1 * cB p.2 hp2 ≠ 0 := (hxy_true p.1 p.2 hp1 hp2).mp hxyT
    have hne0 : cB p.2 hp2 * cA p.1 hp1 ≠ 0 :=
      mul_ne_zero (right_ne_zero_of_mul hne0_ab) (left_ne_zero_of_mul hne0_ab)
    have hsum0 := hsumRL h; simp only [hne, ↓reduceIte] at hsum0
    have hex_other : ∃ i' j' : Fin n, (i'.1, j'.1) ≠ p ∧
        arr[j'.1]'j'.isLt * arr[i'.1]'i'.isLt = h ∧ cB j'.1 j'.isLt * cA i'.1 i'.isLt ≠ 0 := by
      by_contra hnone; push Not at hnone
      have hsingle : (∑ i : Fin n, ∑ j : Fin n,
          if arr[j.1]'j.isLt * arr[i.1]'i.isLt = h then
            cB j.1 j.isLt * cA i.1 i.isLt else 0) = cB p.2 hp2 * cA p.1 hp1 := by
        rw [Finset.sum_eq_single ⟨p.1, hp1⟩]
        · rw [Finset.sum_eq_single ⟨p.2, hp2⟩]
          · have hprod' : arr[p.2]'hp2 * arr[p.1]'hp1 = h := hprod
            rw [if_pos hprod']
          · intro j _ hjne
            split_ifs with heq
            · exact hnone ⟨p.1, hp1⟩ j (fun hp => hjne (Fin.ext (congrArg Prod.snd hp))) heq
            · rfl
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro i _ hine
          apply Finset.sum_eq_zero; intro j _
          split_ifs with heq
          · exact hnone i j (fun hp => hine (Fin.ext (congrArg Prod.fst hp))) heq
          · rfl
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hsingle] at hsum0; exact hne0 hsum0
    obtain ⟨i', j', hne_p, hprod', hne0'⟩ := hex_other
    have hne0_comm : cA i'.1 i'.isLt * cB j'.1 j'.isLt ≠ 0 :=
      mul_ne_zero (right_ne_zero_of_mul hne0') (left_ne_zero_of_mul hne0')
    have hxyT' : (xBit i'.1 && yBit j'.1) = true := (hxy_true i'.1 j'.1 i'.isLt j'.isLt).mpr hne0_comm
    have halT' : alive[i'.1 * n + j'.1]! = true := by
      cases hval : alive[i'.1 * n + j'.1]!
      · exact absurd (halive.2 i'.1 j'.1 i'.isLt j'.isLt hval) (by rw [hxyT']; decide)
      · rfl
    obtain ⟨k', hk', hgetk', _, hmem_rl'⟩ := hsurv_fwd i'.1 j'.1 i'.isLt i'.isLt j'.isLt halT'
    rw [hprod', ← hvals] at hmem_rl'
    obtain ⟨m, hm, hvm⟩ := Array.mem_iff_getElem.mp (by simpa using hmem_rl')
    have hmne : m ≠ idx := by
      intro heqm; subst heqm
      have hkeq : k' = k := by have := hvm.symm.trans hveq; omega
      subst hkeq; exact hne_p hgetk'.symm
    exact ⟨m, hm, hmne, by rw [hvm, ha_surv k' hk', hgetk']; exact hxyT'⟩
  refine ⟨a, ?_⟩
  unfold encodeUniv2CNF CnfSat
  have heq_main4 : main4 = (coupled.1, coupled.2.1, coupled.2.2.1, coupled.2.2.2.1) :=
    hcoupled_eq.1.symm
  change ∀ c ∈ (emitUniv2Fibres main4.2.2.2 (emitUniv2Fibres main4.2.2.1 main4.1)).toList,
    ClauseTrue a c
  rw [heq_main4]
  exact hemit_sound coupled.2.2.2.1 _ hrl2_wf
    (hemit_sound coupled.2.2.1 _ hlr2_wf hcls_sat hlr2_id hlr2_nonid)
    hrl2_id hrl2_nonid

end SatLift.Soundness
