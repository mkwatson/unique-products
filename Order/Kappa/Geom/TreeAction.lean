module

public import Collision
public import Order.Kappa.Extensions
public import Order.Kappa.Modular
public import Order.Kappa.Geom.Statement

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Group

/-!
# Tree-action stabilizer theorem and exact virtually free capacity law

This file proves the general tree-action theorems on the definitions of `Order.Kappa.Geom.Statement`:

* `KappaGeom.Proved.exists_mul_inv_mem_stabilizer_of_treeAction`: for any group `G` acting without
  edge inversions on a nonempty simplicial tree `T` and any finite nonempty `A, B ⊆ G`, there exist
  `g₀ ∈ A * B`, `a₀ ∈ A`, and a vertex `z` such that all representations `a * b = g₀` satisfy
  `a * a₀⁻¹ ∈ stabilizer G z`.
* `KappaGeom.Proved.collisionCapacity_eq_iSup_card_stabilizer_of_treeAction` and
  `KappaGeom.Proved.collisionCapacity_eq_iSup_finite_subgroup_of_treeAction`: when every vertex
  stabilizer is finite, `collisionCapacity G` equals the supremum of vertex stabilizer orders and
  equally the supremum of all finite subgroup orders.

The proof of the stabilizer theorem avoids infinite axes and general Helly theory: fixing a base
vertex `p`, choosing `w₀ ∈ (A * B) • p` at maximal distance from `p`, and reflecting along the
finite geodesic `[w₀, p]` shows that every ratio `a₁ * a₂⁻¹` fixes a nonempty subinterval of
`[w₀, p]`. Serre's pairwise intersection property then reduces common-fixed-vertex existence to
one-dimensional Helly's theorem on the finite segment `[w₀, p]`.
-/

@[expose] public section

namespace KappaGeom.Proved

open Collision Finset SimpleGraph
open scoped Pointwise

/-! ### Unique geodesics, distance, and medians in a simplicial tree -/

section TreeGeometry

variable {V : Type*} {T : SimpleGraph V}

/-- The unique simple path between two vertices in a tree `T`. -/
noncomputable def treePath (hT : T.IsTree) (u v : V) : T.Walk u v :=
  (hT.existsUnique_path u v).choose

/-- `treePath hT u v` is a path. -/
lemma treePath_isPath (hT : T.IsTree) (u v : V) : (treePath hT u v).IsPath :=
  (hT.existsUnique_path u v).choose_spec.1

/-- Any path in a tree equals `treePath`. -/
lemma eq_treePath_of_isPath (hT : T.IsTree) {u v : V} {p : T.Walk u v} (hp : p.IsPath) :
    p = treePath hT u v :=
  (hT.existsUnique_path u v).choose_spec.2 p hp

/-- The graph distance between two vertices in a tree (length of their unique path). -/
noncomputable def treeDist (hT : T.IsTree) (u v : V) : ℕ :=
  (treePath hT u v).length

@[simp]
lemma treePath_self (hT : T.IsTree) (u : V) : treePath hT u u = .nil :=
  (eq_treePath_of_isPath hT Walk.IsPath.nil).symm

@[simp]
lemma treeDist_self (hT : T.IsTree) (u : V) : treeDist hT u u = 0 := by
  simp [treeDist]

lemma treePath_reverse (hT : T.IsTree) (u v : V) :
    (treePath hT u v).reverse = treePath hT v u :=
  eq_treePath_of_isPath hT (treePath_isPath hT u v).reverse

lemma treeDist_symm (hT : T.IsTree) (u v : V) : treeDist hT u v = treeDist hT v u := by
  unfold treeDist
  rw [← treePath_reverse hT u v, Walk.length_reverse]

lemma treeDist_eq_zero_iff (hT : T.IsTree) {u v : V} : treeDist hT u v = 0 ↔ u = v := by
  constructor
  · intro h
    exact Walk.eq_of_length_eq_zero h
  · rintro rfl
    exact treeDist_self hT u

lemma treeDist_le_length (hT : T.IsTree) {u v : V} (w : T.Walk u v) :
    treeDist hT u v ≤ w.length := by
  classical
  unfold treeDist
  rw [← eq_treePath_of_isPath hT w.bypass_isPath]
  exact Walk.length_bypass_le_length w

lemma treeDist_triangle (hT : T.IsTree) (u v w : V) :
    treeDist hT u w ≤ treeDist hT u v + treeDist hT v w := by
  have h := treeDist_le_length hT ((treePath hT u v).append (treePath hT v w))
  rwa [Walk.length_append] at h

/-- Split a walk at `getVert i`: the prefix `takeUntil` of a path at `getVert i` has length `i`. -/
lemma length_takeUntil_getVert [DecidableEq V] {u v : V} (p : T.Walk u v) (hp : p.IsPath)
    {i : ℕ} (hi : i ≤ p.length) :
    (p.takeUntil (p.getVert i) (p.getVert_mem_support i)).length = i := by
  induction p generalizing i with
  | nil =>
    simp only [Walk.length_nil, Nat.le_zero] at hi
    subst hi
    simp
  | @cons a b c hadj p ih =>
    cases i with
    | zero =>
      simp
    | succ i =>
      have hi' : i ≤ p.length := Nat.le_of_succ_le_succ hi
      have hne : a ≠ p.getVert i := by
        intro heq
        have hmem : a ∈ p.support := heq ▸ p.getVert_mem_support i
        have hnd : (a :: p.support).Nodup := hp.support_nodup
        exact (List.nodup_cons.mp hnd).1 hmem
      simp only [Walk.getVert_cons_succ, Walk.takeUntil_cons (p.getVert_mem_support i) hne,
        Walk.length_cons]
      rw [ih hp.of_cons hi']

/-- If `x` lies on `treePath hT u v`, then `treeDist hT u x + treeDist hT x v = treeDist hT u v`. -/
lemma treeDist_add_of_mem_treePath (hT : T.IsTree) {u v x : V}
    (hx : x ∈ (treePath hT u v).support) :
    treeDist hT u x + treeDist hT x v = treeDist hT u v := by
  classical
  set p := treePath hT u v
  have hp : p.IsPath := treePath_isPath hT u v
  have h1 : p.takeUntil x hx = treePath hT u x :=
    eq_treePath_of_isPath hT (hp.takeUntil hx)
  have h2 : p.dropUntil x hx = treePath hT x v :=
    eq_treePath_of_isPath hT (hp.dropUntil hx)
  have hspec := p.take_spec hx
  have hlen := congrArg Walk.length hspec
  rw [Walk.length_append, h1, h2] at hlen
  exact hlen

/-- Characterization of vertices on `treePath hT u v` via distance additivity. -/
lemma mem_treePath_iff (hT : T.IsTree) {u v x : V} :
    x ∈ (treePath hT u v).support ↔ treeDist hT u x + treeDist hT x v = treeDist hT u v := by
  classical
  constructor
  · exact treeDist_add_of_mem_treePath hT
  · intro hsum
    set w := (treePath hT u x).append (treePath hT x v)
    have hw_len : w.length = treeDist hT u v := by
      rw [Walk.length_append]
      exact hsum
    have hbp : w.bypass = treePath hT u v := eq_treePath_of_isPath hT w.bypass_isPath
    have hle : w.length ≤ w.bypass.length := by
      rw [hw_len, hbp]
      exact le_rfl
    have hpath : w.IsPath :=
      Walk.bypass_eq_self_iff_isPath.mp ((Walk.length_le_bypass_length_iff w).mp hle)
    have hweq : w = treePath hT u v := eq_treePath_of_isPath hT hpath
    rw [← hweq, Walk.support_append]
    exact List.mem_append_left _ (Walk.end_mem_support _)

/-- Distance from `u` to the `i`-th vertex of `treePath hT u v` is `i`. -/
lemma treeDist_getVert (hT : T.IsTree) (u v : V) {i : ℕ} (hi : i ≤ treeDist hT u v) :
    treeDist hT u ((treePath hT u v).getVert i) = i := by
  classical
  set p := treePath hT u v
  have hp : p.IsPath := treePath_isPath hT u v
  have h1 : p.takeUntil (p.getVert i) (p.getVert_mem_support i) = treePath hT u (p.getVert i) :=
    eq_treePath_of_isPath hT (hp.takeUntil (p.getVert_mem_support i))
  unfold treeDist
  rw [← h1]
  exact length_takeUntil_getVert p hp hi

/-- Any vertex `x` on `treePath hT u v` equals `(treePath hT u v).getVert (treeDist hT u x)`. -/
lemma getVert_treeDist_eq (hT : T.IsTree) {u v x : V} (hx : x ∈ (treePath hT u v).support) :
    (treePath hT u v).getVert (treeDist hT u x) = x := by
  classical
  set p := treePath hT u v
  have hp : p.IsPath := treePath_isPath hT u v
  have h1 : p.takeUntil x hx = treePath hT u x := eq_treePath_of_isPath hT (hp.takeUntil hx)
  have hlen : (p.takeUntil x hx).length = treeDist hT u x := congrArg Walk.length h1
  have hspec := p.take_spec hx
  have hgv := congrArg (fun q : T.Walk u v ↦ q.getVert (treeDist hT u x)) hspec
  rw [Walk.getVert_append, hlen] at hgv
  simpa using hgv.symm

/-- Prefix of a tree path: if `x` lies on `treePath hT u v` and `i ≤ treeDist hT u x`, then
`(treePath hT u x).getVert i = (treePath hT u v).getVert i`. -/
lemma getVert_treePath_of_mem (hT : T.IsTree) {u v x : V}
    (hx : x ∈ (treePath hT u v).support) {i : ℕ} (hi : i ≤ treeDist hT u x) :
    (treePath hT u x).getVert i = (treePath hT u v).getVert i := by
  classical
  set p := treePath hT u v
  have hp : p.IsPath := treePath_isPath hT u v
  have h1 : p.takeUntil x hx = treePath hT u x := eq_treePath_of_isPath hT (hp.takeUntil hx)
  have hspec := p.take_spec hx
  have hgv := congrArg (fun q : T.Walk u v ↦ q.getVert i) hspec
  rw [Walk.getVert_append, h1] at hgv
  have hi' : i ≤ (treePath hT u x).length := hi
  rcases lt_or_eq_of_le hi' with hlt | heq
  · simpa [hlt] using hgv
  · rw [heq, Walk.getVert_length]
    simpa [heq] using hgv

/-- Reversing `treePath hT u v` reverses `getVert` indices. -/
lemma getVert_treePath_symm (hT : T.IsTree) (u v : V) {i : ℕ} :
    (treePath hT v u).getVert i = (treePath hT u v).getVert (treeDist hT u v - i) := by
  rw [← treePath_reverse hT u v]
  exact Walk.getVert_reverse (treePath hT u v) i

/-- Subsegment indexing: for `a ≤ b ≤ treeDist hT u v` and `t ≤ b - a`, the `t`-th vertex of the
path from `getVert a` to `getVert b` is `getVert (a + t)`. -/
lemma getVert_treePath_subsegment (hT : T.IsTree) (u v : V) {a b t : ℕ}
    (hab : a ≤ b) (hb : b ≤ treeDist hT u v) (ht : t ≤ b - a) :
    (treePath hT ((treePath hT u v).getVert a) ((treePath hT u v).getVert b)).getVert t =
      (treePath hT u v).getVert (a + t) := by
  classical
  set p := treePath hT u v
  set xa := p.getVert a
  set xb := p.getVert b
  have hxb_mem : xb ∈ p.support := p.getVert_mem_support b
  have hdb : treeDist hT u xb = b := treeDist_getVert hT u v hb
  have hxa_on_ub : xa ∈ (treePath hT u xb).support := by
    have h := getVert_treePath_of_mem hT hxb_mem (i := a) (hdb ▸ hab)
    have hm : (treePath hT u xb).getVert a ∈ (treePath hT u xb).support :=
      Walk.getVert_mem_support _ a
    rwa [h] at hm
  have hda_ub : treeDist hT u xa = a := treeDist_getVert hT u v (hab.trans hb)
  have hd_ab : treeDist hT xa xb = b - a := by
    have hsum := treeDist_add_of_mem_treePath hT hxa_on_ub
    omega
  -- Split `treePath hT u xb` at `xa`.
  set q := treePath hT u xb
  have hq : q.IsPath := treePath_isPath hT u xb
  have hq1 : q.takeUntil xa hxa_on_ub = treePath hT u xa :=
    eq_treePath_of_isPath hT (hq.takeUntil hxa_on_ub)
  have hq2 : q.dropUntil xa hxa_on_ub = treePath hT xa xb :=
    eq_treePath_of_isPath hT (hq.dropUntil hxa_on_ub)
  have hspec := q.take_spec hxa_on_ub
  rw [hq1, hq2] at hspec
  have hgv := congrArg (fun w : T.Walk u xb ↦ w.getVert (a + t)) hspec
  rw [Walk.getVert_append] at hgv
  have hq1_len : (treePath hT u xa).length = a := hda_ub
  have hq_gv : q.getVert (a + t) = p.getVert (a + t) :=
    getVert_treePath_of_mem hT hxb_mem (by omega)
  rw [hq_gv] at hgv
  have hnotlt : ¬ (a + t < (treePath hT u xa).length) := by omega
  simpa [hnotlt, hq1_len] using hgv

/-- Two paths meeting at `b` with distinct first edges away from `b` concatenate to a path. -/
lemma isPath_append_of_ne_getVert_one (hT : T.IsTree) {a b c : V}
    (hne : a ≠ b → c ≠ b →
      (treePath hT b a).getVert 1 ≠ (treePath hT b c).getVert 1) :
    ((treePath hT a b).append (treePath hT b c)).IsPath := by
  by_cases hab : a = b
  · subst hab
    simpa [treePath_self] using treePath_isPath hT a c
  by_cases hcb : c = b
  · subst hcb
    simpa [treePath_self] using treePath_isPath hT a c
  have h1 : (treePath hT b a).getVert 1 ≠ (treePath hT b c).getVert 1 := hne hab hcb
  set p := treePath hT a b
  set q := treePath hT b c
  have hp : p.IsPath := treePath_isPath hT a b
  have hq : q.IsPath := treePath_isPath hT b c
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
  refine ⟨hp.support_nodup, hq.support_nodup.tail, fun x hx1 y hy2 hxy ↦ ?_⟩
  subst hxy
  have hx_q : x ∈ q.support := List.mem_of_mem_tail hy2
  have hx_ne_b : x ≠ b := by
    intro hxb
    subst hxb
    have hhead : q.support = x :: q.support.tail := by
      cases hq' : q with
      | nil => exact (hcb rfl).elim
      | cons _ _ => rfl
    have hnd := hq.support_nodup
    rw [hhead, List.nodup_cons] at hnd
    exact hnd.1 hy2
  have hx_pr : x ∈ (treePath hT b a).support := by
    rw [← treePath_reverse hT a b, Walk.support_reverse]
    exact List.mem_reverse.mpr hx1
  have hpos : 1 ≤ treeDist hT b x := by
    have hne0 : treeDist hT b x ≠ 0 := mt (treeDist_eq_zero_iff hT).mp (Ne.symm hx_ne_b)
    omega
  have hg1 : (treePath hT b x).getVert 1 = (treePath hT b a).getVert 1 :=
    getVert_treePath_of_mem hT hx_pr hpos
  have hg2 : (treePath hT b x).getVert 1 = (treePath hT b c).getVert 1 :=
    getVert_treePath_of_mem hT hx_q hpos
  exact h1 (hg1.symm.trans hg2)

/-- Existence of the tree median of three vertices `a, b, c`: a vertex lying simultaneously on
`treePath hT a b`, `treePath hT a c`, and `treePath hT b c`. -/
lemma exists_treeMed (hT : T.IsTree) (a b c : V) :
    ∃ m : V,
      m ∈ (treePath hT a b).support ∧
      m ∈ (treePath hT a c).support ∧
      m ∈ (treePath hT b c).support := by
  classical
  set p := treePath hT a b
  set q := treePath hT a c
  let S : Finset ℕ :=
    (Finset.range (min p.length q.length + 1)).filter fun i ↦ p.getVert i = q.getVert i
  have h0 : 0 ∈ S := by
    simp [S, p, q]
  let k : ℕ := S.max' ⟨0, h0⟩
  have hk_mem : k ∈ S := Finset.max'_mem S ⟨0, h0⟩
  have hk_le : k ≤ min p.length q.length := by
    have := (Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1)
    omega
  have hk_eq : p.getVert k = q.getVert k := (Finset.mem_filter.mp hk_mem).2
  set m := p.getVert k
  have hm_p : m ∈ p.support := p.getVert_mem_support k
  have hm_q : m ∈ q.support := hk_eq ▸ q.getVert_mem_support k
  refine ⟨m, hm_p, hm_q, ?_⟩
  have hpath : ((treePath hT b m).append (treePath hT m c)).IsPath := by
    apply isPath_append_of_ne_getVert_one hT
    intro hbm hcm heq
    have hdp : treeDist hT a m = k := treeDist_getVert hT a b (hk_le.trans (min_le_left _ _))
    have hdq : treeDist hT a m = k := hdp
    have hmb_pos : 1 ≤ treeDist hT m b := by
      have hne0 : treeDist hT m b ≠ 0 := mt (treeDist_eq_zero_iff hT).mp (Ne.symm hbm)
      omega
    have hmc_pos : 1 ≤ treeDist hT m c := by
      have hne0 : treeDist hT m c ≠ 0 := mt (treeDist_eq_zero_iff hT).mp (Ne.symm hcm)
      omega
    have hsum_p := treeDist_add_of_mem_treePath hT hm_p
    have hsum_q := treeDist_add_of_mem_treePath hT hm_q
    have hkp1_p : k + 1 ≤ p.length := by
      change k + 1 ≤ treeDist hT a b
      omega
    have hkp1_q : k + 1 ≤ q.length := by
      change k + 1 ≤ treeDist hT a c
      omega
    have hv1 : (treePath hT m b).getVert 1 = p.getVert (k + 1) := by
      have hsub := getVert_treePath_subsegment hT a b (a := k) (b := treeDist hT a b) (t := 1)
        (by change k ≤ p.length; omega) le_rfl (by change 1 ≤ p.length - k; omega)
      change (treePath hT (p.getVert k) (p.getVert p.length)).getVert 1 = p.getVert (k + 1) at hsub
      rw [Walk.getVert_length] at hsub
      exact hsub
    have hv2 : (treePath hT m c).getVert 1 = q.getVert (k + 1) := by
      have hsub := getVert_treePath_subsegment hT a c (a := k) (b := treeDist hT a c) (t := 1)
        (by change k ≤ q.length; omega) le_rfl (by change 1 ≤ q.length - k; omega)
      change (treePath hT (q.getVert k) (q.getVert q.length)).getVert 1 = q.getVert (k + 1) at hsub
      rw [Walk.getVert_length, ← hk_eq] at hsub
      exact hsub
    have hkp1_mem : k + 1 ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
      · exact Nat.lt_succ_of_le (le_min hkp1_p hkp1_q)
      · exact hv1.symm.trans (heq.trans hv2)
    have hle_k : k + 1 ≤ k := Finset.le_max' S (k + 1) hkp1_mem
    omega
  have heq : (treePath hT b m).append (treePath hT m c) = treePath hT b c :=
    eq_treePath_of_isPath hT hpath
  rw [← heq, Walk.support_append]
  exact List.mem_append_left _ (Walk.end_mem_support _)

end TreeGeometry

/-! ### Group actions on trees without edge inversions -/

section TreeAction

variable {G V : Type*} [Group G] [MulAction G V] {T : SimpleGraph V}

/-- The graph homomorphism induced by `g : G` in a tree action. -/
def actionHom (hact : IsTreeActionWithoutInversions (G := G) T) (g : G) : T →g T where
  toFun v := g • v
  map_rel' h := hact.2.1 g h

lemma actionHom_injective (hact : IsTreeActionWithoutInversions (G := G) T) (g : G) :
    Function.Injective (actionHom hact g) :=
  MulAction.injective g

lemma treePath_smul (hact : IsTreeActionWithoutInversions (G := G) T) (g : G) (u v : V) :
    (treePath hact.1 u v).map (actionHom hact g) = treePath hact.1 (g • u) (g • v) :=
  eq_treePath_of_isPath hact.1
    ((Walk.isPath_map_iff_of_injective (actionHom_injective hact g)).mpr
      (treePath_isPath hact.1 u v))

lemma treeDist_smul (hact : IsTreeActionWithoutInversions (G := G) T) (g : G) (u v : V) :
    treeDist hact.1 (g • u) (g • v) = treeDist hact.1 u v := by
  unfold treeDist
  rw [← treePath_smul hact g u v]
  exact Walk.length_map (actionHom hact g) (treePath hact.1 u v)

lemma smul_getVert_treePath (hact : IsTreeActionWithoutInversions (G := G) T)
    (g : G) (u v : V) (i : ℕ) :
    g • (treePath hact.1 u v).getVert i = (treePath hact.1 (g • u) (g • v)).getVert i := by
  rw [← treePath_smul hact g u v]
  exact (Walk.getVert_map (actionHom hact g) (treePath hact.1 u v) i).symm

/-- Fixed sets of tree automorphisms are geodesically convex. -/
lemma smul_eq_self_of_mem_treePath (hact : IsTreeActionWithoutInversions (G := G) T)
    {g : G} {u v x : V} (hu : g • u = u) (hv : g • v = v)
    (hx : x ∈ (treePath hact.1 u v).support) :
    g • x = x := by
  have hx_eq := getVert_treeDist_eq hact.1 hx
  rw [← hx_eq, smul_getVert_treePath hact g u v, hu, hv]

/-- **Core reflection lemma**: if `h` moves `w` no further from `p` in either direction
(`d(p, h • w) ≤ d(p, w)` and `d(p, h⁻¹ • w) ≤ d(p, w)`), then `h` fixes a vertex on the
geodesic `treePath hT w p`. -/
lemma exists_fixed_on_treePath_of_dist_le (hact : IsTreeActionWithoutInversions (G := G) T)
    {p w : V} {h : G}
    (h1 : treeDist hact.1 p (h • w) ≤ treeDist hact.1 p w)
    (h2 : treeDist hact.1 p (h⁻¹ • w) ≤ treeDist hact.1 p w) :
    ∃ z ∈ (treePath hact.1 w p).support, h • z = z := by
  set hT := hact.1
  set γ := treePath hT w p
  set L := treeDist hT w (h • w)
  have hL_inv : treeDist hT w (h⁻¹ • w) = L := by
    calc
      treeDist hT w (h⁻¹ • w) = treeDist hT (h • w) (h • (h⁻¹ • w)) :=
        (treeDist_smul hact h w (h⁻¹ • w)).symm
      _ = treeDist hT (h • w) w := by rw [smul_inv_smul]
      _ = L := treeDist_symm hT (h • w) w
  obtain ⟨q, hq_pw, hq_phw, hq_whw⟩ := exists_treeMed hT p w (h • w)
  obtain ⟨q', hq'_pw, hq'_phw, hq'_whw⟩ := exists_treeMed hT p w (h⁻¹ • w)
  have hq_wp : q ∈ γ.support := by
    change q ∈ (treePath hT w p).support
    rw [← treePath_reverse hT p w, Walk.support_reverse]
    exact List.mem_reverse.mpr hq_pw
  have hq'_wp : q' ∈ γ.support := by
    change q' ∈ (treePath hT w p).support
    rw [← treePath_reverse hT p w, Walk.support_reverse]
    exact List.mem_reverse.mpr hq'_pw
  -- Distance bounds on `q` and `q'`.
  have hq_sum_pw := treeDist_add_of_mem_treePath hT hq_pw
  have hq_sum_phw := treeDist_add_of_mem_treePath hT hq_phw
  have hq_sum_whw := treeDist_add_of_mem_treePath hT hq_whw
  have hq'_sum_pw := treeDist_add_of_mem_treePath hT hq'_pw
  have hq'_sum_phw := treeDist_add_of_mem_treePath hT hq'_phw
  have hq'_sum_whw := treeDist_add_of_mem_treePath hT hq'_whw
  have hd_qw : treeDist hT q w = treeDist hT w q := treeDist_symm hT q w
  have hd_q'w : treeDist hT q' w = treeDist hT w q' := treeDist_symm hT q' w
  have hL_le_2q : L ≤ 2 * treeDist hT w q := by omega
  have hL_le_2q' : L ≤ 2 * treeDist hT w q' := by omega
  have hq_le_wp : treeDist hT w q ≤ treeDist hT w p := by
    have := treeDist_add_of_mem_treePath hT hq_wp; omega
  have hq'_le_wp : treeDist hT w q' ≤ treeDist hT w p := by
    have := treeDist_add_of_mem_treePath hT hq'_wp; omega
  -- Locate `h • q'` and `h⁻¹ • q` on `γ`.
  have hq_eq : γ.getVert (treeDist hT w q) = q := getVert_treeDist_eq hT hq_wp
  have hq'_eq : γ.getVert (treeDist hT w q') = q' := getVert_treeDist_eq hT hq'_wp
  have hhq'_on_whw : h • q' ∈ (treePath hT w (h • w)).support := by
    rw [mem_treePath_iff hT]
    have ha : treeDist hT w (h • q') = treeDist hT (h⁻¹ • w) q' := by
      calc
        treeDist hT w (h • q') = treeDist hT (h⁻¹ • w) (h⁻¹ • (h • q')) :=
          (treeDist_smul hact h⁻¹ w (h • q')).symm
        _ = treeDist hT (h⁻¹ • w) q' := by rw [inv_smul_smul]
    have hb : treeDist hT (h • q') (h • w) = treeDist hT q' w :=
      treeDist_smul hact h q' w
    rw [ha, hb, treeDist_symm hT (h⁻¹ • w) q', hd_q'w]
    omega
  have hhq'_dist : treeDist hT w (h • q') = L - treeDist hT w q' := by
    have ha : treeDist hT w (h • q') = treeDist hT q' (h⁻¹ • w) := by
      calc
        treeDist hT w (h • q') = treeDist hT (h⁻¹ • w) (h⁻¹ • (h • q')) :=
          (treeDist_smul hact h⁻¹ w (h • q')).symm
        _ = treeDist hT (h⁻¹ • w) q' := by rw [inv_smul_smul]
        _ = treeDist hT q' (h⁻¹ • w) := treeDist_symm hT _ _
    omega
  have hhq'_eq : h • q' = γ.getVert (L - treeDist hT w q') := by
    have h1' := getVert_treeDist_eq hT hhq'_on_whw
    rw [hhq'_dist] at h1'
    have h2' := getVert_treePath_of_mem hT hq_whw (i := L - treeDist hT w q') (by omega)
    have h3' := getVert_treePath_of_mem hT hq_wp (i := L - treeDist hT w q') (by omega)
    exact h1'.symm.trans (h2'.symm.trans h3')
  have hhiq_on_whiw : h⁻¹ • q ∈ (treePath hT w (h⁻¹ • w)).support := by
    rw [mem_treePath_iff hT]
    have ha : treeDist hT w (h⁻¹ • q) = treeDist hT (h • w) q := by
      calc
        treeDist hT w (h⁻¹ • q) = treeDist hT (h • w) (h • (h⁻¹ • q)) :=
          (treeDist_smul hact h w (h⁻¹ • q)).symm
        _ = treeDist hT (h • w) q := by rw [smul_inv_smul]
    have hb : treeDist hT (h⁻¹ • q) (h⁻¹ • w) = treeDist hT q w :=
      treeDist_smul hact h⁻¹ q w
    rw [ha, hb, treeDist_symm hT (h • w) q, hd_qw]
    omega
  have hhiq_dist : treeDist hT w (h⁻¹ • q) = L - treeDist hT w q := by
    have ha : treeDist hT w (h⁻¹ • q) = treeDist hT q (h • w) := by
      calc
        treeDist hT w (h⁻¹ • q) = treeDist hT (h • w) (h • (h⁻¹ • q)) :=
          (treeDist_smul hact h w (h⁻¹ • q)).symm
        _ = treeDist hT (h • w) q := by rw [smul_inv_smul]
        _ = treeDist hT q (h • w) := treeDist_symm hT _ _
    omega
  have hhiq_eq : h⁻¹ • q = γ.getVert (L - treeDist hT w q) := by
    have h1' := getVert_treeDist_eq hT hhiq_on_whiw
    rw [hhiq_dist] at h1'
    have h2' := getVert_treePath_of_mem hT hq'_whw (i := L - treeDist hT w q) (by omega)
    have h3' := getVert_treePath_of_mem hT hq'_wp (i := L - treeDist hT w q) (by omega)
    exact h1'.symm.trans (h2'.symm.trans h3')
  -- `h` reflects `[L - d(w,q), d(w,q')]` onto `[L - d(w,q'), d(w,q)]` via `k ↦ L - k`.
  have hreflect : ∀ k : ℕ, L - treeDist hT w q ≤ k → k ≤ treeDist hT w q' →
      h • γ.getVert k = γ.getVert (L - k) := by
    intro k hk1 hk2
    set a := L - treeDist hT w q
    set b := treeDist hT w q'
    set t := k - a
    have hab : a ≤ b := by omega
    have ht : t ≤ b - a := by omega
    have hsub1 : (treePath hT (h⁻¹ • q) q').getVert t = γ.getVert k := by
      have h := getVert_treePath_subsegment hT w p hab hq'_le_wp ht
      rw [← hhiq_eq, hq'_eq] at h
      have hkt : a + t = k := by omega
      rwa [hkt] at h
    have hdist_sub : treeDist hT (h • q') q = b - a := by
      have h1' : treeDist hT (h • q') q = treeDist hT (h⁻¹ • (h • q')) (h⁻¹ • q) :=
        (treeDist_smul hact h⁻¹ (h • q') q).symm
      rw [inv_smul_smul, treeDist_symm hT q' (h⁻¹ • q)] at h1'
      have hlen : treeDist hT (h⁻¹ • q) q' = b - a := by
        have hhiq_on_wq' : h⁻¹ • q ∈ (treePath hT w q').support := by
          have h := getVert_treePath_of_mem hT hq'_wp (i := a) (by omega)
          have hm : (treePath hT w q').getVert a ∈ (treePath hT w q').support :=
            Walk.getVert_mem_support _ a
          rwa [h, ← hhiq_eq] at hm
        have hsum := treeDist_add_of_mem_treePath hT hhiq_on_wq'
        omega
      exact h1'.trans hlen
    have hsub2 : (treePath hT q (h • q')).getVert t = γ.getVert (L - k) := by
      rw [getVert_treePath_symm hT (h • q') q]
      have hsub := getVert_treePath_subsegment hT w p (a := L - b) (b := treeDist hT w q)
        (t := b - a - t) (by omega) hq_le_wp (by omega)
      rw [← hhq'_eq, hq_eq] at hsub
      rw [hdist_sub, hsub]
      congr 1
      omega
    calc
      h • γ.getVert k = h • (treePath hT (h⁻¹ • q) q').getVert t := by rw [hsub1]
      _ = (treePath hT (h • (h⁻¹ • q)) (h • q')).getVert t := smul_getVert_treePath hact h _ _ t
      _ = (treePath hT q (h • q')).getVert t := by rw [smul_inv_smul]
      _ = γ.getVert (L - k) := hsub2
  -- Split on parity of `L`: even yields a fixed vertex, odd yields an inverted edge.
  set m := L / 2
  by_cases heven : L % 2 = 0
  · refine ⟨γ.getVert m, γ.getVert_mem_support m, ?_⟩
    have hm1 : L - treeDist hT w q ≤ m := by omega
    have hm2 : m ≤ treeDist hT w q' := by omega
    have hfix := hreflect m hm1 hm2
    have hLm : L - m = m := by omega
    rwa [hLm] at hfix
  · exfalso
    have hm1 : L - treeDist hT w q ≤ m := by omega
    have hm2 : m + 1 ≤ treeDist hT w q' := by omega
    have hm_lt : m < γ.length := by
      change m < treeDist hT w p
      omega
    have hadj : T.Adj (γ.getVert m) (γ.getVert (m + 1)) := γ.adj_getVert_succ hm_lt
    have hs1 : h • γ.getVert m = γ.getVert (m + 1) := by
      have hfix := hreflect m hm1 (by omega)
      have hLm : L - m = m + 1 := by omega
      rwa [hLm] at hfix
    have hs2 : h • γ.getVert (m + 1) = γ.getVert m := by
      have hfix := hreflect (m + 1) (by omega) hm2
      have hLm : L - (m + 1) = m := by omega
      rwa [hLm] at hfix
    exact hact.2.2 h hadj ⟨hs1, hs2⟩

/-- **Serre's pairwise intersection lemma on a geodesic segment**: if `h₁` fixes `u`, `h₂` fixes
`v` with `u ≠ v`, and no vertex strictly between `u` and `v` is fixed by `h₁` or `h₂` (more
precisely, `h₁` moves the first vertex after `u` toward `v`, and `h₂` moves the first vertex after
`v` toward `u`), then `h₁ * h₂⁻¹` fixes no vertex of `T`. -/
lemma not_exists_fixed_mul_inv_of_disjoint_bridge
    (hact : IsTreeActionWithoutInversions (G := G) T)
    {h₁ h₂ : G} {u v : V} (huv : u ≠ v)
    (hu : h₁ • u = u) (hv : h₂ • v = v)
    (hu' : h₁ • (treePath hact.1 u v).getVert 1 ≠ (treePath hact.1 u v).getVert 1)
    (hv' : h₂ • (treePath hact.1 v u).getVert 1 ≠ (treePath hact.1 v u).getVert 1) :
    ∀ z : V, (h₁ * h₂⁻¹) • z ≠ z := by
  set hT := hact.1
  set h := h₁ * h₂⁻¹
  set k := treeDist hT u v
  have hk_pos : 0 < k := by
    have hne0 : k ≠ 0 := mt (treeDist_eq_zero_iff hT).mp huv
    omega
  -- `h₂⁻¹` also moves the first vertex of `treePath v u`.
  have hv'_inv : h₂⁻¹ • (treePath hT v u).getVert 1 ≠ (treePath hT v u).getVert 1 := by
    intro heq
    apply hv'
    calc
      h₂ • (treePath hT v u).getVert 1 = h₂ • (h₂⁻¹ • (treePath hT v u).getVert 1) := by
        rw [heq]
      _ = (treePath hT v u).getVert 1 := smul_inv_smul h₂ _
  -- Step 1: `treePath u v ++ treePath v (h₂⁻¹ • u)` is a path of length `2k`.
  have hp_inv : ((treePath hT u v).append (treePath hT v (h₂⁻¹ • u))).IsPath := by
    apply isPath_append_of_ne_getVert_one hT
    intro _ _ heq
    apply hv'_inv
    have hgv := smul_getVert_treePath hact h₂⁻¹ v u 1
    rw [show h₂⁻¹ • v = v from by rw [inv_smul_eq_iff, hv]] at hgv
    exact hgv.trans heq.symm
  have heq_inv : (treePath hT u v).append (treePath hT v (h₂⁻¹ • u)) =
      treePath hT u (h₂⁻¹ • u) := eq_treePath_of_isPath hT hp_inv
  have hd_u_hiu : treeDist hT u (h₂⁻¹ • u) = 2 * k := by
    unfold treeDist
    rw [← heq_inv, Walk.length_append]
    have : (treePath hT v (h₂⁻¹ • u)).length = k := by
      change treeDist hT v (h₂⁻¹ • u) = k
      calc
        treeDist hT v (h₂⁻¹ • u) = treeDist hT (h₂ • v) (h₂ • (h₂⁻¹ • u)) :=
          (treeDist_smul hact h₂ v (h₂⁻¹ • u)).symm
        _ = treeDist hT v u := by rw [hv, smul_inv_smul]
        _ = k := treeDist_symm hT v u
    change k + (treePath hT v (h₂⁻¹ • u)).length = 2 * k
    omega
  have hgv1_hiu : (treePath hT u (h₂⁻¹ • u)).getVert 1 = (treePath hT u v).getVert 1 := by
    rw [← heq_inv, Walk.getVert_append]
    split_ifs with hlt
    · rfl
    · have hpos_len : 0 < (treePath hT u v).length := hk_pos
      have hlen1 : (treePath hT u v).length = 1 := by omega
      rw [← hlen1, Nat.sub_self, Walk.getVert_zero, Walk.getVert_length]
  -- Step 2: similarly `treePath u v ++ treePath v (h₂ • u)` is a path of length `2k`.
  have hp_pos : ((treePath hT u v).append (treePath hT v (h₂ • u))).IsPath := by
    apply isPath_append_of_ne_getVert_one hT
    intro _ _ heq
    apply hv'
    have hgv := smul_getVert_treePath hact h₂ v u 1
    rw [hv] at hgv
    exact hgv.trans heq.symm
  have heq_pos : (treePath hT u v).append (treePath hT v (h₂ • u)) =
      treePath hT u (h₂ • u) := eq_treePath_of_isPath hT hp_pos
  have hd_u_h2u : treeDist hT u (h₂ • u) = 2 * k := by
    unfold treeDist
    rw [← heq_pos, Walk.length_append]
    have : (treePath hT v (h₂ • u)).length = k := by
      change treeDist hT v (h₂ • u) = k
      calc
        treeDist hT v (h₂ • u) = treeDist hT (h₂ • v) (h₂ • u) := by rw [hv]
        _ = treeDist hT v u := treeDist_smul hact h₂ v u
        _ = k := treeDist_symm hT v u
    change k + (treePath hT v (h₂ • u)).length = 2 * k
    omega
  have hgv1_h2u : (treePath hT u (h₂ • u)).getVert 1 = (treePath hT u v).getVert 1 := by
    rw [← heq_pos, Walk.getVert_append]
    split_ifs with hlt
    · rfl
    · have hpos_len : 0 < (treePath hT u v).length := hk_pos
      have hlen1 : (treePath hT u v).length = 1 := by omega
      rw [← hlen1, Nat.sub_self, Walk.getVert_zero, Walk.getVert_length]
  -- Step 3: `h⁻¹ • u = h₂ • u` and `h • u = h₁ • (h₂⁻¹ • u)`.
  have h_inv_u : h⁻¹ • u = h₂ • u := by
    have h1_inv : h₁⁻¹ • u = u := by rw [inv_smul_eq_iff, hu]
    change (h₁ * h₂⁻¹)⁻¹ • u = h₂ • u
    rw [mul_inv_rev, inv_inv, mul_smul, h1_inv]
  have h_pos_u : h • u = h₁ • (h₂⁻¹ • u) := mul_smul h₁ h₂⁻¹ u
  -- Step 4: `u` lies on `treePath (h⁻¹ • u) (h • u)` with distances `2k` to each endpoint.
  have hp_bridge : ((treePath hT (h⁻¹ • u) u).append (treePath hT u (h • u))).IsPath := by
    apply isPath_append_of_ne_getVert_one hT
    intro _ _ heq
    apply hu'
    have hgv_lhs : (treePath hT u (h⁻¹ • u)).getVert 1 = (treePath hT u v).getVert 1 := by
      rw [h_inv_u, hgv1_h2u]
    have hgv_rhs : (treePath hT u (h • u)).getVert 1 = h₁ • (treePath hT u v).getVert 1 := by
      calc
        (treePath hT u (h • u)).getVert 1
            = (treePath hT (h₁ • u) (h₁ • (h₂⁻¹ • u))).getVert 1 := by rw [hu, h_pos_u]
        _ = h₁ • (treePath hT u (h₂⁻¹ • u)).getVert 1 :=
            (smul_getVert_treePath hact h₁ u (h₂⁻¹ • u) 1).symm
        _ = h₁ • (treePath hT u v).getVert 1 := by rw [hgv1_hiu]
    rw [hgv_lhs, hgv_rhs] at heq
    exact heq.symm
  have hu_on_bridge : u ∈ (treePath hT (h⁻¹ • u) (h • u)).support := by
    rw [← eq_treePath_of_isPath hT hp_bridge, Walk.support_append]
    exact List.mem_append_left _ (Walk.end_mem_support _)
  have hd_u_hu : treeDist hT u (h • u) = 2 * k := by
    rw [h_pos_u, ← hu, treeDist_smul hact h₁, hu, hd_u_hiu]
  have hd_u_hiu' : treeDist hT u (h⁻¹ • u) = 2 * k := by
    rw [h_inv_u, hd_u_h2u]
  -- Step 5: no vertex `z` can be fixed by `h`, using the median `m` of `z, h⁻¹ • u, h • u`.
  intro z hz
  have hdz1 : treeDist hT z (h • u) = treeDist hT z u := by
    calc
      treeDist hT z (h • u) = treeDist hT (h • z) (h • u) := by rw [hz]
      _ = treeDist hT z u := treeDist_smul hact h z u
  have hdz2 : treeDist hT z (h⁻¹ • u) = treeDist hT z u := by
    have hz' : h⁻¹ • z = z := by rw [inv_smul_eq_iff, hz]
    calc
      treeDist hT z (h⁻¹ • u) = treeDist hT (h⁻¹ • z) (h⁻¹ • u) := by rw [hz']
      _ = treeDist hT z u := treeDist_smul hact h⁻¹ z u
  obtain ⟨m, hm_1, hm_2, hm_3⟩ := exists_treeMed hT z (h⁻¹ • u) (h • u)
  have hsum_1 := treeDist_add_of_mem_treePath hT hm_1
  have hsum_2 := treeDist_add_of_mem_treePath hT hm_2
  have hsum_3 := treeDist_add_of_mem_treePath hT hm_3
  have hsum_b := treeDist_add_of_mem_treePath hT hu_on_bridge
  have htri_u := treeDist_triangle hT z m u
  -- On the geodesic `[h⁻¹ • u, h • u]`, either `d(h⁻¹ • u, m) ≤ 2k` or `d(h⁻¹ • u, m) ≥ 2k`.
  have hd_hiu_u : treeDist hT (h⁻¹ • u) u = 2 * k := (treeDist_symm hT _ _).trans hd_u_hiu'
  have htri_m1 : treeDist hT (h⁻¹ • u) u ≤ treeDist hT (h⁻¹ • u) m + treeDist hT m u :=
    treeDist_triangle hT _ _ _
  have htri_m2 : treeDist hT u (h • u) ≤ treeDist hT u m + treeDist hT m (h • u) :=
    treeDist_triangle hT _ _ _
  -- Even simpler: `d(m, h⁻¹ • u) + d(m, h • u) = 4k`, while `d(z, m) + d(m, h⁻¹ • u) = d(z, u)`
  -- and `d(z, m) + d(m, h • u) = d(z, u)`. Wait: `d(m, u) ≥ |2k - d(h⁻¹ • u, m)|`?
  -- No: since `u` and `m` both lie on `treePath (h⁻¹ • u) (h • u)`, compare their indices!
  have hu_idx := getVert_treeDist_eq hT hu_on_bridge
  have hm_idx := getVert_treeDist_eq hT hm_3
  have hdu_m : treeDist hT (h⁻¹ • u) u + treeDist hT u (h • u) =
      treeDist hT (h⁻¹ • u) (h • u) := hsum_b
  by_cases hcmp : treeDist hT (h⁻¹ • u) m ≤ treeDist hT (h⁻¹ • u) u
  · -- `m` lies on `[h⁻¹ • u, u]`, so `u` lies on `[m, h • u]`.
    have hm_on_left : m ∈ (treePath hT (h⁻¹ • u) u).support := by
      have hgv := getVert_treePath_of_mem hT hu_on_bridge (i := treeDist hT (h⁻¹ • u) m) hcmp
      have hm : (treePath hT (h⁻¹ • u) u).getVert (treeDist hT (h⁻¹ • u) m) ∈
          (treePath hT (h⁻¹ • u) u).support := Walk.getVert_mem_support _ _
      rwa [hgv, hm_idx] at hm
    have hsum_left := treeDist_add_of_mem_treePath hT hm_on_left
    have hsym : treeDist hT (h⁻¹ • u) m = treeDist hT m (h⁻¹ • u) := treeDist_symm hT _ _
    omega
  · -- `m` lies on `[u, h • u]`, so `d(u, m) + d(m, h • u) = 2k` and `d(h⁻¹ • u, m) = 2k + d(u, m)`.
    have hu_on_left : u ∈ (treePath hT (h⁻¹ • u) m).support := by
      have hgv := getVert_treePath_of_mem hT hm_3 (i := treeDist hT (h⁻¹ • u) u) (by omega)
      have hm : (treePath hT (h⁻¹ • u) m).getVert (treeDist hT (h⁻¹ • u) u) ∈
          (treePath hT (h⁻¹ • u) m).support := Walk.getVert_mem_support _ _
      rwa [hgv, hu_idx] at hm
    have hsum_left := treeDist_add_of_mem_treePath hT hu_on_left
    have hsym1 : treeDist hT (h⁻¹ • u) m = treeDist hT m (h⁻¹ • u) := treeDist_symm hT _ _
    have hsym2 : treeDist hT u m = treeDist hT m u := treeDist_symm hT _ _
    omega

open scoped Classical in
/-- **Tree-action stabilizer theorem**: if `G` acts without edge inversions on a nonempty tree `T`,
then for any finite nonempty subsets `A, B ⊆ G`, there exist a product `g₀ ∈ A * B`, a base factor
`a₀ ∈ A`, and a vertex `z` such that all representations `a * b = g₀` satisfy
`a * a₀⁻¹ ∈ stabilizer G z`. -/
theorem exists_mul_inv_mem_stabilizer_of_treeAction
    {G V : Type*} [Group G] [MulAction G V] [Nonempty V]
    (T : SimpleGraph V) (hact : IsTreeActionWithoutInversions (G := G) T)
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ g₀ ∈ A * B, ∃ a₀ ∈ A, ∃ z : V,
      ∀ a ∈ A, ∀ b ∈ B, a * b = g₀ → a * a₀⁻¹ ∈ MulAction.stabilizer G z := by
  classical
  set hT := hact.1
  obtain ⟨p⟩ := ‹Nonempty V›
  have hAB : (A * B).Nonempty := hA.mul hB
  -- Choose `g₀ ∈ A * B` maximizing `treeDist hT p (g • p)`.
  obtain ⟨g₀, hg₀_mem, hg₀_max⟩ :=
    Finset.exists_max_image (A * B) (fun g ↦ treeDist hT p (g • p)) hAB
  obtain ⟨a₀, ha₀, b₀, hb₀, hab₀⟩ := Finset.mem_mul.mp hg₀_mem
  set w₀ := g₀ • p
  set γ := treePath hT w₀ p
  set D := treeDist hT w₀ p
  -- Every ratio `a₁ * a₂⁻¹` of representations of `g₀` fixes a vertex on `γ`.
  have hratio_fix : ∀ a₁ ∈ A, ∀ b₁ ∈ B, ∀ a₂ ∈ A, ∀ b₂ ∈ B,
      a₁ * b₁ = g₀ → a₂ * b₂ = g₀ →
      ∃ z ∈ γ.support, (a₁ * a₂⁻¹) • z = z := by
    intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ h1 h2
    apply exists_fixed_on_treePath_of_dist_le hact
    · have hmem : a₁ * b₂ ∈ A * B := Finset.mul_mem_mul ha₁ hb₂
      have heq : (a₁ * a₂⁻¹) • w₀ = (a₁ * b₂) • p := by
        change (a₁ * a₂⁻¹) • (g₀ • p) = (a₁ * b₂) • p
        rw [← h2, ← mul_smul]
        congr 1
        group
      rw [heq]
      exact hg₀_max (a₁ * b₂) hmem
    · have hmem : a₂ * b₁ ∈ A * B := Finset.mul_mem_mul ha₂ hb₁
      have heq : (a₁ * a₂⁻¹)⁻¹ • w₀ = (a₂ * b₁) • p := by
        change (a₁ * a₂⁻¹)⁻¹ • (g₀ • p) = (a₂ * b₁) • p
        rw [← h1, ← mul_smul]
        congr 1
        group
      rw [heq]
      exact hg₀_max (a₂ * b₁) hmem
  -- Collect all left factors `a ∈ A` appearing in representations of `g₀`.
  let R : Finset G := A.filter fun a ↦ ∃ b ∈ B, a * b = g₀
  have ha₀_R : a₀ ∈ R := Finset.mem_filter.mpr ⟨ha₀, b₀, hb₀, hab₀⟩
  -- For each `a ∈ R`, the fixed indices along `γ` form a nonempty finite subinterval `[l a, r a]`.
  let fixIdx (a : G) : Finset ℕ :=
    (Finset.range (D + 1)).filter fun i ↦ (a * a₀⁻¹) • γ.getVert i = γ.getVert i
  have hfixIdx_ne : ∀ a ∈ R, (fixIdx a).Nonempty := by
    intro a ha
    have ⟨haA, b, hbB, hab⟩ := Finset.mem_filter.mp ha
    obtain ⟨z, hz_mem, hz_fix⟩ := hratio_fix a haA b hbB a₀ ha₀ b₀ hb₀ hab hab₀
    refine ⟨treeDist hT w₀ z, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩⟩
    · have hsum := treeDist_add_of_mem_treePath hT hz_mem
      omega
    · rwa [getVert_treeDist_eq hT hz_mem]
  let l (a : G) : ℕ := if h : (fixIdx a).Nonempty then (fixIdx a).min' h else 0
  let r (a : G) : ℕ := if h : (fixIdx a).Nonempty then (fixIdx a).max' h else 0
  have hl_mem : ∀ a ∈ R, l a ∈ fixIdx a := fun a ha ↦ by
    simp only [l, dite_eq_left (hfixIdx_ne a ha)]
    exact Finset.min'_mem _ _
  have hr_mem : ∀ a ∈ R, r a ∈ fixIdx a := fun a ha ↦ by
    simp only [r, dite_eq_left (hfixIdx_ne a ha)]
    exact Finset.max'_mem _ _
  -- Every pair of intervals `[l a₁, r a₁]` and `[l a₂, r a₂]` overlaps, i.e. `l a₁ ≤ r a₂`.
  have hpair : ∀ a₁ ∈ R, ∀ a₂ ∈ R, l a₁ ≤ r a₂ := by
    intro a₁ ha₁ a₂ ha₂
    by_contra hgt
    push Not at hgt
    -- So `r a₂ < l a₁ ≤ D`. Let `u = γ.getVert (r a₂)` and `v = γ.getVert (l a₁)`.
    have h₁A := (Finset.mem_filter.mp ha₁)
    have h₂A := (Finset.mem_filter.mp ha₂)
    obtain ⟨b₁, hb₁B, hab₁⟩ := h₁A.2
    obtain ⟨b₂, hb₂B, hab₂⟩ := h₂A.2
    set i := r a₂
    set j := l a₁
    have hi_mem : i ∈ fixIdx a₂ := hr_mem a₂ ha₂
    have hj_mem : j ∈ fixIdx a₁ := hl_mem a₁ ha₁
    have hj_le : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1)
    have hi_lt_j : i < j := hgt
    set u := γ.getVert i
    set v := γ.getVert j
    have huv : u ≠ v := by
      intro heq
      have hd1 : treeDist hT w₀ u = i := treeDist_getVert hT w₀ p (by omega)
      have hd2 : treeDist hT w₀ v = j := treeDist_getVert hT w₀ p hj_le
      rw [heq] at hd1
      omega
    have hu_fix : (a₂ * a₀⁻¹) • u = u := (Finset.mem_filter.mp hi_mem).2
    have hv_fix : (a₁ * a₀⁻¹) • v = v := (Finset.mem_filter.mp hj_mem).2
    -- First step from `u` toward `v` is `γ.getVert (i + 1)`, not fixed by `a₂ * a₀⁻¹`.
    have hgv_uv : (treePath hT u v).getVert 1 = γ.getVert (i + 1) :=
      getVert_treePath_subsegment hT w₀ p (by omega) hj_le (by omega)
    have hu'_not : (a₂ * a₀⁻¹) • (treePath hT u v).getVert 1 ≠ (treePath hT u v).getVert 1 := by
      rw [hgv_uv]
      intro hfix
      have hip1_mem : i + 1 ∈ fixIdx a₂ :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hfix⟩
      have hle : i + 1 ≤ i := by
        simpa only [i, r, dite_eq_left (hfixIdx_ne a₂ ha₂)] using
          Finset.le_max' (fixIdx a₂) (i + 1) hip1_mem
      omega
    -- First step from `v` toward `u` is `γ.getVert (j - 1)`, not fixed by `a₁ * a₀⁻¹`.
    have hduv : treeDist hT u v = j - i := by
      have hv_mem : v ∈ γ.support := γ.getVert_mem_support j
      have hdj : treeDist hT w₀ v = j := treeDist_getVert hT w₀ p hj_le
      have hdi : treeDist hT w₀ u = i := treeDist_getVert hT w₀ p (show i ≤ D by omega)
      have hu_on_w0v : u ∈ (treePath hT w₀ v).support := by
        have h := getVert_treePath_of_mem hT hv_mem (i := i) (by omega)
        have hm : (treePath hT w₀ v).getVert i ∈ (treePath hT w₀ v).support :=
          Walk.getVert_mem_support _ i
        rwa [h] at hm
      have hsum := treeDist_add_of_mem_treePath hT hu_on_w0v
      omega
    have hgv_vu : (treePath hT v u).getVert 1 = γ.getVert (j - 1) := by
      rw [getVert_treePath_symm hT u v]
      have hsub := getVert_treePath_subsegment hT w₀ p (a := i) (b := j) (t := j - i - 1)
        (by omega) hj_le (by omega)
      rw [hduv, hsub]
      congr 1
      omega
    have hv'_not : (a₁ * a₀⁻¹) • (treePath hT v u).getVert 1 ≠ (treePath hT v u).getVert 1 := by
      rw [hgv_vu]
      intro hfix
      have hjm1_mem : j - 1 ∈ fixIdx a₁ :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hfix⟩
      have hge : j ≤ j - 1 := by
        simpa only [j, l, dite_eq_left (hfixIdx_ne a₁ ha₁)] using
          Finset.min'_le (fixIdx a₁) (j - 1) hjm1_mem
      omega
    -- By Serre's lemma, `(a₂ * a₀⁻¹) * (a₁ * a₀⁻¹)⁻¹ = a₂ * a₁⁻¹` fixes no vertex of `T`.
    have hnofix :=
      not_exists_fixed_mul_inv_of_disjoint_bridge hact huv hu_fix hv_fix hu'_not hv'_not
    obtain ⟨z, _, hz⟩ := hratio_fix a₂ h₂A.1 b₂ hb₂B a₁ h₁A.1 b₁ hb₁B hab₂ hab₁
    have heq : (a₂ * a₀⁻¹) * (a₁ * a₀⁻¹)⁻¹ = a₂ * a₁⁻¹ := by group
    exact hnofix z (by rwa [heq])
  -- 1D Helly on `{0, ..., D}`: `i₀ = max_{a ∈ R} l a` lies in every `[l a, r a]`.
  let i₀ : ℕ := R.sup' ⟨a₀, ha₀_R⟩ l
  refine ⟨g₀, hg₀_mem, a₀, ha₀, γ.getVert i₀, ?_⟩
  intro a ha b hb hab
  have haR : a ∈ R := Finset.mem_filter.mpr ⟨ha, b, hb, hab⟩
  have hl_le : l a ≤ i₀ := Finset.le_sup' l haR
  have hi₀_le : i₀ ≤ r a := Finset.sup'_le ⟨a₀, ha₀_R⟩ l (fun a₁ ha₁ ↦ hpair a₁ ha₁ a haR)
  have hr_le : r a ≤ D :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (hr_mem a haR)).1)
  have hfix_l : (a * a₀⁻¹) • γ.getVert (l a) = γ.getVert (l a) :=
    (Finset.mem_filter.mp (hl_mem a haR)).2
  have hfix_r : (a * a₀⁻¹) • γ.getVert (r a) = γ.getVert (r a) :=
    (Finset.mem_filter.mp (hr_mem a haR)).2
  -- By geodesic convexity of fixed sets, `γ.getVert i₀` is fixed by `a * a₀⁻¹`.
  have hi₀_on : γ.getVert i₀ ∈ (treePath hT (γ.getVert (l a)) (γ.getVert (r a))).support := by
    have hsub := getVert_treePath_subsegment hT w₀ p (a := l a) (b := r a) (t := i₀ - l a)
      (hl_le.trans hi₀_le) hr_le (by omega)
    have heq : l a + (i₀ - l a) = i₀ := by omega
    rw [heq] at hsub
    rw [← hsub]
    exact Walk.getVert_mem_support _ _
  exact smul_eq_self_of_mem_treePath hact hfix_l hfix_r hi₀_on

/-! ### Exact capacity laws for tree actions with finite vertex stabilizers -/

/-- Upper bound: for a tree action without edge inversions and finite vertex stabilizers,
`collisionCapacity G ≤ ⨆ v, Nat.card (stabilizer G v)`. -/
lemma collisionCapacity_le_iSup_card_stabilizer_of_treeAction
    {G V : Type*} [Group G] [MulAction G V] [Nonempty V]
    (T : SimpleGraph V) (hact : IsTreeActionWithoutInversions (G := G) T)
    (hfin : ∀ v : V, Finite (MulAction.stabilizer G v)) :
    Collision.collisionCapacity G ≤
      ⨆ v : V, (Nat.card (MulAction.stabilizer G v) : ℕ∞) := by
  classical
  refine sSup_le ?_
  rintro _ ⟨k, rfl, hk⟩
  obtain ⟨A, B, hA, hB, hmult⟩ := m2_ne_top_iff.mp hk
  obtain ⟨g₀, hg₀, a₀, _, z, hz⟩ := exists_mul_inv_mem_stabilizer_of_treeAction T hact hA hB
  have hle_rep : k ≤ repCount A B g₀ := hmult g₀ (by convert hg₀)
  have : Finite (MulAction.stabilizer G z) := hfin z
  let _ : Fintype (MulAction.stabilizer G z) := Fintype.ofFinite (MulAction.stabilizer G z)
  have hrep_le : repCount A B g₀ ≤ Nat.card (MulAction.stabilizer G z) := by
    rw [repCount_eq_card_filter, Nat.card_eq_fintype_card, ← Finset.card_univ]
    let f : G × G → MulAction.stabilizer G z := fun p ↦
      if hp : p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 * p.2 = g₀ then
        ⟨p.1 * a₀⁻¹, hz p.1 hp.1 p.2 hp.2.1 hp.2.2⟩
      else 1
    refine Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _) ?_
    intro p₁ hp₁ p₂ hp₂ hfeq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    have hcond1 : p₁.1 ∈ A ∧ p₁.2 ∈ B ∧ p₁.1 * p₁.2 = g₀ := ⟨hp₁.1.1, hp₁.1.2, hp₁.2⟩
    have hcond2 : p₂.1 ∈ A ∧ p₂.2 ∈ B ∧ p₂.1 * p₂.2 = g₀ := ⟨hp₂.1.1, hp₂.1.2, hp₂.2⟩
    simp only [f, dite_eq_left hcond1, dite_eq_left hcond2, Subtype.mk.injEq] at hfeq
    have ha_eq : p₁.1 = p₂.1 := mul_right_cancel hfeq
    have hb_eq : p₁.2 = p₂.2 := mul_left_cancel (ha_eq ▸ hp₁.2.trans hp₂.2.symm)
    exact Prod.ext ha_eq hb_eq
  exact (Nat.cast_le.mpr (hle_rep.trans hrep_le)).trans
    (le_iSup (fun v : V ↦ (Nat.card (MulAction.stabilizer G v) : ℕ∞)) z)

/-- Lower bound: the order of every finite subgroup of `G` is at most `collisionCapacity G`. -/
lemma natCard_le_collisionCapacity_of_finite_subgroup {G : Type*} [Group G]
    (H : Subgroup G) [Finite H] :
    (Nat.card H : ℕ∞) ≤ Collision.collisionCapacity G := by
  let _ : Fintype H := Fintype.ofFinite H
  calc
    (Nat.card H : ℕ∞) = (Fintype.card H : ℕ∞) := by rw [Nat.card_eq_fintype_card]
    _ = Collision.collisionCapacity H := (Kappa.collisionCapacity_of_fintype H).symm
    _ ≤ Collision.collisionCapacity G :=
      Collision.collisionCapacity_le_of_injective H.subtype.toMulHom Subtype.val_injective

/-- **Exact capacity law for tree actions with finite vertex stabilizers**: if `G` acts without
edge inversions on a nonempty tree `T` and every vertex stabilizer is finite, then
`collisionCapacity G` equals the supremum of vertex stabilizer cardinalities. -/
theorem collisionCapacity_eq_iSup_card_stabilizer_of_treeAction
    {G V : Type*} [Group G] [MulAction G V] [Nonempty V]
    (T : SimpleGraph V) (hact : IsTreeActionWithoutInversions (G := G) T)
    (hfin : ∀ v : V, Finite (MulAction.stabilizer G v)) :
    Collision.collisionCapacity G =
      ⨆ v : V, (Nat.card (MulAction.stabilizer G v) : ℕ∞) := by
  refine le_antisymm (collisionCapacity_le_iSup_card_stabilizer_of_treeAction T hact hfin) ?_
  refine iSup_le fun v ↦ ?_
  have : Finite (MulAction.stabilizer G v) := hfin v
  exact natCard_le_collisionCapacity_of_finite_subgroup (MulAction.stabilizer G v)

/-- **Virtually free exact capacity law**: if `G` acts without edge inversions on a nonempty tree
`T` with finite vertex stabilizers, then `collisionCapacity G` equals the supremum of cardinalities
of all finite subgroups of `G`. -/
theorem collisionCapacity_eq_iSup_finite_subgroup_of_treeAction
    {G V : Type*} [Group G] [MulAction G V] [Nonempty V]
    (T : SimpleGraph V) (hact : IsTreeActionWithoutInversions (G := G) T)
    (hfin : ∀ v : V, Finite (MulAction.stabilizer G v)) :
    Collision.collisionCapacity G =
      ⨆ (H : Subgroup G) (_ : Finite H), (Nat.card H : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · rw [collisionCapacity_eq_iSup_card_stabilizer_of_treeAction T hact hfin]
    refine iSup_le fun v ↦ ?_
    exact le_iSup₂_of_le (MulAction.stabilizer G v) (hfin v) le_rfl
  · refine iSup₂_le fun H hH ↦ ?_
    have : Finite H := hH
    exact natCard_le_collisionCapacity_of_finite_subgroup H

end TreeAction

end KappaGeom.Proved
