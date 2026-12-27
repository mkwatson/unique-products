module
public import Order.Hyperbolic3.M036.CoverVerifier
public import Order.Hyperbolic3.M036.MovePoolFilter0
public import Order.Hyperbolic3.M036.MovePoolFilter1
public import Order.Hyperbolic3.M036.MovePoolFilter2
public import Order.Hyperbolic3.M036.MovePoolFilter3
public import Order.Hyperbolic3.M036.MovePoolFilter4
public import Order.Hyperbolic3.M036.MovePoolFilter5
public import Order.Hyperbolic3.M036.MovePoolFilter6
public import Order.Hyperbolic3.M036.MovePoolFilter7
public import Order.Hyperbolic3.M036.MovePoolFilter8
public import Order.Hyperbolic3.M036.MovePoolFilter9
public import Order.Hyperbolic3.M036.MovePoolFilter10
public import Order.Hyperbolic3.M036.MovePoolFilter11
public import Order.Hyperbolic3.M036.MovePoolFilter12
public import Order.Hyperbolic3.M036.MovePoolFilter13
public import Order.Hyperbolic3.M036.MovePoolFilter14
public import Order.Hyperbolic3.M036.MovePoolFilter15
public import Order.Hyperbolic3.M036.MovePoolCert0
public import Order.Hyperbolic3.M036.MovePoolCert1
public import Order.Hyperbolic3.M036.MovePoolCert2
public import Order.Hyperbolic3.M036.MovePoolCert3

/-!
# Certified discrete-scaling move pools (`MovePoolAll`)

Combines the 16 `MovePoolFilter` shards and the 4 `MovePoolCert` scaling tables
(`α² ∈ {5/6, 1, 5/4, 4/3}`) into `M036.MovePoolAll.certifiedPools`, certifying
that every move in `M036.FullPool.pool` with scaled Frobenius norm `≤ 112`
appears in the corresponding trace-ring and F-bucket `ClusterTree` with sound
Bloch-anchor and leaf-matrix bounds.
-/

@[expose] public section
namespace M036.MovePoolAll
open Proof Proof.L Witness.M44 Boundary Complex M036.Rep M036.Sym M036.Faithful M036.FullBase M036.FullReps M036.FullPool
open M036.SharpBounds M036.MovePoolBase M036.MovePoolEngine M036.MovePoolBaseData M036.CoverVerifier

def pools : Fin 4 → Fin 6 → Fin 8 → ClusterTree
  | ⟨0, _⟩ => M036.MovePoolCert0.pool
  | ⟨1, _⟩ => M036.MovePoolCert1.pool
  | ⟨2, _⟩ => M036.MovePoolCert2.pool
  | ⟨3, _⟩ => M036.MovePoolCert3.pool

private lemma getRep8_node {P : Prop} {c0 c1 c2 c3 c4 c5 c6 c7 : RepTree8} {idx : Nat} {u : Five.Four ℤ}
    (hget : getRep8 idx (.node c0 c1 c2 c3 c4 c5 c6 c7) = some u)
    (h0 : getRep8 (idx / 8) c0 = some u → P) (h1 : getRep8 (idx / 8) c1 = some u → P)
    (h2 : getRep8 (idx / 8) c2 = some u → P) (h3 : getRep8 (idx / 8) c3 = some u → P)
    (h4 : getRep8 (idx / 8) c4 = some u → P) (h5 : getRep8 (idx / 8) c5 = some u → P)
    (h6 : getRep8 (idx / 8) c6 = some u → P) (h7 : getRep8 (idx / 8) c7 = some u → P) : P := by
  have hm : idx % 8 < 8 := Nat.mod_lt idx (by decide)
  change (match idx % 8 with
    | 0 => getRep8 (idx / 8) c0
    | 1 => getRep8 (idx / 8) c1
    | 2 => getRep8 (idx / 8) c2
    | 3 => getRep8 (idx / 8) c3
    | 4 => getRep8 (idx / 8) c4
    | 5 => getRep8 (idx / 8) c5
    | 6 => getRep8 (idx / 8) c6
    | _ => getRep8 (idx / 8) c7) = some u at hget
  match hrem : idx % 8 with
  | 0 => rw [hrem] at hget; exact h0 hget
  | 1 => rw [hrem] at hget; exact h1 hget
  | 2 => rw [hrem] at hget; exact h2 hget
  | 3 => rw [hrem] at hget; exact h3 hget
  | 4 => rw [hrem] at hget; exact h4 hget
  | 5 => rw [hrem] at hget; exact h5 hget
  | 6 => rw [hrem] at hget; exact h6 hget
  | 7 => rw [hrem] at hget; exact h7 hget
  | _ + 8 => omega

lemma fullRoot_filtered {idx : Nat} {u : Five.Four ℤ} (hget : getRep8 idx fullRoot = some u) (k : Fin 4) :
    vSym k u = idFour ∨ 200 < F (evalDiag (vSym k u)) ∨ ∃ idx', getRep8 idx' baseRoot = some (vSym k u) :=
  getRep8_node hget
    (fun h => getRep8_node h
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter0.ok_0_0 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter0.ok_0_1 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter0.ok_0_2 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter0.ok_0_3 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter1.ok_0_4 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter1.ok_0_5 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter1.ok_0_6 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter1.ok_0_7 h' k)
    )
    (fun h => getRep8_node h
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter2.ok_1_0 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter2.ok_1_1 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter2.ok_1_2 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter2.ok_1_3 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter3.ok_1_4 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter3.ok_1_5 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter3.ok_1_6 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter3.ok_1_7 h' k)
    )
    (fun h => getRep8_node h
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter4.ok_2_0 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter4.ok_2_1 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter4.ok_2_2 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter4.ok_2_3 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter5.ok_2_4 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter5.ok_2_5 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter5.ok_2_6 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter5.ok_2_7 h' k)
    )
    (fun h => getRep8_node h
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter6.ok_3_0 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter6.ok_3_1 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter6.ok_3_2 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter6.ok_3_3 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter7.ok_3_4 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter7.ok_3_5 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter7.ok_3_6 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter7.ok_3_7 h' k)
    )
    (fun h => getRep8_node h
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter8.ok_4_0 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter8.ok_4_1 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter8.ok_4_2 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter8.ok_4_3 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter9.ok_4_4 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter9.ok_4_5 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter9.ok_4_6 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter9.ok_4_7 h' k)
    )
    (fun h => getRep8_node h
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter10.ok_5_0 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter10.ok_5_1 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter10.ok_5_2 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter10.ok_5_3 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter11.ok_5_4 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter11.ok_5_5 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter11.ok_5_6 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter11.ok_5_7 h' k)
    )
    (fun h => getRep8_node h
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter12.ok_6_0 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter12.ok_6_1 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter12.ok_6_2 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter12.ok_6_3 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter13.ok_6_4 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter13.ok_6_5 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter13.ok_6_6 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter13.ok_6_7 h' k)
    )
    (fun h => getRep8_node h
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter14.ok_7_0 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter14.ok_7_1 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter14.ok_7_2 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter14.ok_7_3 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter15.ok_7_4 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter15.ok_7_5 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter15.ok_7_6 h' k)
      (fun h' => checkFilterSubTreeOk_sound M036.MovePoolFilter15.ok_7_7 h' k)
    )

lemma baseRoot_alpha_0 {idx : Nat} {u : Five.Four ℤ} (hget : getRep8 idx baseRoot = some u) :
    112 < F (scaleMat (alphaVal ⟨0, by decide⟩) (evalDiag u)) ∨
    ∃ rg fb e, InClusterTree (pools ⟨0, by decide⟩ rg fb) e ∧ unpackV e.packedV = u :=
  getRep8_node hget
    (fun h => getRep8_node h
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_0_0 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_0_1 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_0_2 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_0_3 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_0_4 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_0_5 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_0_6 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_0_7 h')
    )
    (fun h => getRep8_node h
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_1_0 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_1_1 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_1_2 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_1_3 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_1_4 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_1_5 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_1_6 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_1_7 h')
    )
    (fun h => getRep8_node h
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_2_0 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_2_1 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_2_2 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_2_3 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_2_4 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_2_5 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_2_6 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_2_7 h')
    )
    (fun h => getRep8_node h
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_3_0 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_3_1 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_3_2 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_3_3 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_3_4 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_3_5 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_3_6 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_3_7 h')
    )
    (fun h => getRep8_node h
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_4_0 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_4_1 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_4_2 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_4_3 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_4_4 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_4_5 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_4_6 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_4_7 h')
    )
    (fun h => getRep8_node h
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_5_0 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_5_1 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_5_2 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_5_3 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_5_4 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_5_5 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_5_6 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_5_7 h')
    )
    (fun h => getRep8_node h
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_6_0 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_6_1 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_6_2 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_6_3 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_6_4 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_6_5 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_6_6 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_6_7 h')
    )
    (fun h => getRep8_node h
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_7_0 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_7_1 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_7_2 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_7_3 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_7_4 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_7_5 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_7_6 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert0.cov_7_7 h')
    )

lemma baseRoot_alpha_1 {idx : Nat} {u : Five.Four ℤ} (hget : getRep8 idx baseRoot = some u) :
    112 < F (scaleMat (alphaVal ⟨1, by decide⟩) (evalDiag u)) ∨
    ∃ rg fb e, InClusterTree (pools ⟨1, by decide⟩ rg fb) e ∧ unpackV e.packedV = u :=
  getRep8_node hget
    (fun h => getRep8_node h
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_0_0 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_0_1 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_0_2 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_0_3 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_0_4 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_0_5 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_0_6 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_0_7 h')
    )
    (fun h => getRep8_node h
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_1_0 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_1_1 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_1_2 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_1_3 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_1_4 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_1_5 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_1_6 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_1_7 h')
    )
    (fun h => getRep8_node h
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_2_0 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_2_1 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_2_2 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_2_3 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_2_4 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_2_5 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_2_6 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_2_7 h')
    )
    (fun h => getRep8_node h
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_3_0 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_3_1 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_3_2 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_3_3 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_3_4 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_3_5 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_3_6 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_3_7 h')
    )
    (fun h => getRep8_node h
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_4_0 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_4_1 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_4_2 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_4_3 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_4_4 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_4_5 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_4_6 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_4_7 h')
    )
    (fun h => getRep8_node h
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_5_0 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_5_1 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_5_2 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_5_3 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_5_4 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_5_5 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_5_6 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_5_7 h')
    )
    (fun h => getRep8_node h
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_6_0 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_6_1 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_6_2 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_6_3 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_6_4 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_6_5 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_6_6 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_6_7 h')
    )
    (fun h => getRep8_node h
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_7_0 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_7_1 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_7_2 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_7_3 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_7_4 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_7_5 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_7_6 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert1.cov_7_7 h')
    )

lemma baseRoot_alpha_2 {idx : Nat} {u : Five.Four ℤ} (hget : getRep8 idx baseRoot = some u) :
    112 < F (scaleMat (alphaVal ⟨2, by decide⟩) (evalDiag u)) ∨
    ∃ rg fb e, InClusterTree (pools ⟨2, by decide⟩ rg fb) e ∧ unpackV e.packedV = u :=
  getRep8_node hget
    (fun h => getRep8_node h
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_0_0 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_0_1 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_0_2 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_0_3 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_0_4 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_0_5 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_0_6 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_0_7 h')
    )
    (fun h => getRep8_node h
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_1_0 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_1_1 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_1_2 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_1_3 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_1_4 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_1_5 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_1_6 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_1_7 h')
    )
    (fun h => getRep8_node h
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_2_0 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_2_1 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_2_2 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_2_3 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_2_4 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_2_5 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_2_6 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_2_7 h')
    )
    (fun h => getRep8_node h
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_3_0 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_3_1 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_3_2 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_3_3 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_3_4 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_3_5 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_3_6 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_3_7 h')
    )
    (fun h => getRep8_node h
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_4_0 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_4_1 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_4_2 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_4_3 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_4_4 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_4_5 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_4_6 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_4_7 h')
    )
    (fun h => getRep8_node h
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_5_0 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_5_1 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_5_2 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_5_3 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_5_4 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_5_5 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_5_6 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_5_7 h')
    )
    (fun h => getRep8_node h
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_6_0 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_6_1 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_6_2 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_6_3 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_6_4 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_6_5 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_6_6 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_6_7 h')
    )
    (fun h => getRep8_node h
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_7_0 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_7_1 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_7_2 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_7_3 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_7_4 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_7_5 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_7_6 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert2.cov_7_7 h')
    )

lemma baseRoot_alpha_3 {idx : Nat} {u : Five.Four ℤ} (hget : getRep8 idx baseRoot = some u) :
    112 < F (scaleMat (alphaVal ⟨3, by decide⟩) (evalDiag u)) ∨
    ∃ rg fb e, InClusterTree (pools ⟨3, by decide⟩ rg fb) e ∧ unpackV e.packedV = u :=
  getRep8_node hget
    (fun h => getRep8_node h
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_0_0 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_0_1 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_0_2 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_0_3 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_0_4 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_0_5 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_0_6 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_0_7 h')
    )
    (fun h => getRep8_node h
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_1_0 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_1_1 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_1_2 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_1_3 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_1_4 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_1_5 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_1_6 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_1_7 h')
    )
    (fun h => getRep8_node h
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_2_0 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_2_1 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_2_2 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_2_3 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_2_4 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_2_5 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_2_6 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_2_7 h')
    )
    (fun h => getRep8_node h
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_3_0 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_3_1 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_3_2 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_3_3 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_3_4 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_3_5 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_3_6 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_3_7 h')
    )
    (fun h => getRep8_node h
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_4_0 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_4_1 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_4_2 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_4_3 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_4_4 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_4_5 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_4_6 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_4_7 h')
    )
    (fun h => getRep8_node h
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_5_0 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_5_1 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_5_2 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_5_3 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_5_4 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_5_5 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_5_6 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_5_7 h')
    )
    (fun h => getRep8_node h
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_6_0 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_6_1 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_6_2 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_6_3 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_6_4 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_6_5 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_6_6 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_6_7 h')
    )
    (fun h => getRep8_node h
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_7_0 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_7_1 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_7_2 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_7_3 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_7_4 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_7_5 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_7_6 h')
      (fun h' => checkAlphaSubTreeOk_sound M036.MovePoolCert3.cov_7_7 h')
    )

open Classical in
theorem certifiedPools : CertifiedPools pools := by
  constructor
  · intro αIdx rg fb
    fin_cases αIdx
    · have h := M036.MovePoolCert0.valid_all; simp only [List.all_eq_true] at h
      exact checkClusterNode_sound (h rg (List.mem_finRange rg) fb (List.mem_finRange fb))
    · have h := M036.MovePoolCert1.valid_all; simp only [List.all_eq_true] at h
      exact checkClusterNode_sound (h rg (List.mem_finRange rg) fb (List.mem_finRange fb))
    · have h := M036.MovePoolCert2.valid_all; simp only [List.all_eq_true] at h
      exact checkClusterNode_sound (h rg (List.mem_finRange rg) fb (List.mem_finRange fb))
    · have h := M036.MovePoolCert3.valid_all; simp only [List.all_eq_true] at h
      exact checkClusterNode_sound (h rg (List.mem_finRange rg) fb (List.mem_finRange fb))
  · intro αIdx g hgpool hgne hF112
    -- Unpack g ∈ M036.FullPool.pool → ∃ v, InOrbit fullRoot v ∧ ρSym g = evalSym v
    unfold M036.FullPool.pool at hgpool
    rw [Finset.mem_erase, Finset.mem_biUnion] at hgpool
    obtain ⟨_, v, hv_mem, hg_in⟩ := hgpool
    have hvin : InOrbit fullRoot v := (M036.FullPool.finite_inOrbit fullRoot).mem_toFinset.mp hv_mem
    have heq_sym : ρSym g = evalSym v := by
      split_ifs at hg_in with hex
      · rw [Finset.mem_singleton] at hg_in; subst hg_in; exact Classical.choose_spec hex
      · simp at hg_in
    have hρg : Rep.ρ g = evalDiag v := ρ_eq_evalDiag_of_ρSym_eq_evalSym heq_sym
    have htr_g : normSq (tr (Rep.ρ g)) = (trSq v : ℝ) := normSq_tr_of_ρSym_eq_evalSym heq_sym
    have hv_ne : v ≠ idFour := by
      intro hv1; subst hv1
      have : ρSym g = ρSym 1 := by
        rw [heq_sym, ρSym_one]
        apply Character.same <;> simp [evalSym, idFour, Character.eval, Character.combine, Five.eval, Character.idM]
      exact hgne (ρSym_inj this)
    have hmax : max (alphaVal αIdx ^ 4) (alphaVal αIdx ^ 4)⁻¹ ≤ 16 / 9 := by
      have ha4 : alphaVal αIdx ^ 4 = ((alphaNum αIdx : ℝ) / (alphaDen αIdx : ℝ)) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, alphaVal_sq]
      rw [ha4]
      fin_cases αIdx <;> simp only [alphaNum, alphaDen] <;> norm_num
    have hF200 : F (evalDiag v) ≤ 200 := by
      rw [← hρg]
      have h1 := F_le_of_scaleMat_F (alphaVal αIdx) (alphaVal_pos αIdx) (Rep.ρ g)
      have hFnn : 0 ≤ F (scaleMat (alphaVal αIdx) (Rep.ρ g)) := by
        unfold F Boundary.sq
        exact add_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
          (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
      nlinarith
    rcases hvin with ⟨idx, u, hget, k, rfl⟩
    rcases fullRoot_filtered hget k with hid | hgt200 | ⟨idx', hget'⟩
    · exact absurd hid hv_ne
    · linarith
    · have hcov : 112 < F (scaleMat (alphaVal αIdx) (evalDiag (vSym k u))) ∨
          ∃ rg fb e, InClusterTree (pools αIdx rg fb) e ∧ unpackV e.packedV = vSym k u := by
        fin_cases αIdx
        · exact baseRoot_alpha_0 hget'
        · exact baseRoot_alpha_1 hget'
        · exact baseRoot_alpha_2 hget'
        · exact baseRoot_alpha_3 hget'
      rcases hcov with hgt112 | ⟨rg, fb, e, hin, hup⟩
      · rw [← hρg] at hgt112; linarith
      · refine ⟨rg, fb, e, hin, by rw [hup, hρg], ?_⟩
        -- Extract e.trSq = trSq (unpackV e.packedV) from ValidClusterTree!
        have hve : ValidEntry αIdx (ringTrSq rg) e := by
          have hv : ValidClusterTree αIdx (ringTrSq rg) (pools αIdx rg fb) := by
            fin_cases αIdx
            · have h := M036.MovePoolCert0.valid_all; simp only [List.all_eq_true] at h
              exact checkClusterNode_sound (h rg (List.mem_finRange rg) fb (List.mem_finRange fb))
            · have h := M036.MovePoolCert1.valid_all; simp only [List.all_eq_true] at h
              exact checkClusterNode_sound (h rg (List.mem_finRange rg) fb (List.mem_finRange fb))
            · have h := M036.MovePoolCert2.valid_all; simp only [List.all_eq_true] at h
              exact checkClusterNode_sound (h rg (List.mem_finRange rg) fb (List.mem_finRange fb))
            · have h := M036.MovePoolCert3.valid_all; simp only [List.all_eq_true] at h
              exact checkClusterNode_sound (h rg (List.mem_finRange rg) fb (List.mem_finRange fb))
          clear hget' hget
          generalize ht : pools αIdx rg fb = t at hv hin
          clear ht
          induction t with
          | empty => exact False.elim hin
          | leaf e' => simp only [InClusterTree] at hin; subst hin; exact hv
          | node2 _ _ _ _ _ _ _ _ c0 c1 ih0 ih1 => rcases hin with h0 | h1; exact ih0 hv.2.2.1 h0; exact ih1 hv.2.2.2 h1
          | node4 _ _ _ _ _ _ _ _ c0 c1 c2 c3 ih0 ih1 ih2 ih3 =>
            rcases hin with h0 | h1 | h2 | h3
            · exact ih0 hv.2.2.1 h0
            · exact ih1 hv.2.2.2.1 h1
            · exact ih2 hv.2.2.2.2.1 h2
            · exact ih3 hv.2.2.2.2.2 h3
        rw [htr_g, ← hup, ← hve.tr_eq]; norm_cast

theorem boxCovered_split {bx : M036.CoverGeom.Box4} {ax : Fin 4}
    (hcan : M036.CoverGeom.canSplit bx ax = true)
    (hl : M036.CoverPrune.BoxCovered (M036.CoverGeom.splitBox bx ax).1)
    (hr : M036.CoverPrune.BoxCovered (M036.CoverGeom.splitBox bx ax).2) :
    M036.CoverPrune.BoxCovered bx := by
  intro t u hin hhalf
  rcases M036.CoverGeom.splitBox_sound hcan hin with h1 | h2
  · exact hl t u h1 hhalf
  · exact hr t u h2 hhalf

theorem boxCovered_split_eq {bx bl br : M036.CoverGeom.Box4} {ax : Fin 4}
    (h : M036.CoverGeom.canSplit bx ax &&
         ((M036.CoverGeom.splitBox bx ax).1 == bl) &&
         ((M036.CoverGeom.splitBox bx ax).2 == br) = true)
    (hl : M036.CoverPrune.BoxCovered bl)
    (hr : M036.CoverPrune.BoxCovered br) :
    M036.CoverPrune.BoxCovered bx := by
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨hcan, h1⟩, h2⟩ := h
  rw [← h1] at hl
  rw [← h2] at hr
  exact boxCovered_split hcan hl hr

end M036.MovePoolAll
end
