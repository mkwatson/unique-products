module
public import Order.Hyperbolic3.M036.MovePoolValidUtil
public import Order.Hyperbolic3.M036.MovePoolDef3
public import Order.Hyperbolic3.M036.MovePoolValid3A
public import Order.Hyperbolic3.M036.MovePoolValid3B
public import Order.Hyperbolic3.M036.MovePoolCert3_0
public import Order.Hyperbolic3.M036.MovePoolCert3_1
public import Order.Hyperbolic3.M036.MovePoolCert3_2
public import Order.Hyperbolic3.M036.MovePoolCert3_3

/-!
# Generated data: combined scaling-pool certificate `MovePoolCert3` (scaling `α_3`)

Generated data module combining `MovePoolValid3A/B` and
`MovePoolCert3_0..3` into `certifiedPool` for scaling index `3`.
-/

@[expose] public section
namespace M036.MovePoolCert3
open M036.FullBase M036.MovePoolEngine M036.MovePoolBaseData M036.MovePoolValidUtil
open M036.MovePoolDef3 M036.MovePoolValid3A M036.MovePoolValid3B

abbrev pool := M036.MovePoolDef3.pool

theorem valid_all : (List.finRange 6).all (fun rg => (List.finRange 8).all fun fb =>
    checkClusterNode (alphaNum ⟨3, by decide⟩) (alphaDen ⟨3, by decide⟩) (ringTrSq rg) [] (pool rg fb)) = true := by
  apply valid_all_of_entries
  intro rg fb
  fin_cases rg <;> fin_cases fb
  · exact valid_0_0
  · exact valid_0_1
  · exact valid_0_2
  · exact valid_0_3
  · exact valid_0_4
  · exact valid_0_5
  · exact valid_0_6
  · exact valid_0_7
  · exact valid_1_0
  · exact valid_1_1
  · exact valid_1_2
  · exact valid_1_3
  · exact valid_1_4
  · exact valid_1_5
  · exact valid_1_6
  · exact valid_1_7
  · exact valid_2_0
  · exact valid_2_1
  · exact valid_2_2
  · exact valid_2_3
  · exact valid_2_4
  · exact valid_2_5
  · exact valid_2_6
  · exact valid_2_7
  · exact valid_3_0
  · exact valid_3_1
  · exact valid_3_2
  · exact valid_3_3
  · exact valid_3_4
  · exact valid_3_5
  · exact valid_3_6
  · exact valid_3_7
  · exact valid_4_0
  · exact valid_4_1
  · exact valid_4_2
  · exact valid_4_3
  · exact valid_4_4
  · exact valid_4_5
  · exact valid_4_6
  · exact valid_4_7
  · exact valid_5_0
  · exact valid_5_1
  · exact valid_5_2
  · exact valid_5_3
  · exact valid_5_4
  · exact valid_5_5
  · exact valid_5_6
  · exact valid_5_7

abbrev cov_0_0 := M036.MovePoolCert3_0.cov_0_0
abbrev cov_0_1 := M036.MovePoolCert3_0.cov_0_1
abbrev cov_0_2 := M036.MovePoolCert3_0.cov_0_2
abbrev cov_0_3 := M036.MovePoolCert3_0.cov_0_3
abbrev cov_0_4 := M036.MovePoolCert3_0.cov_0_4
abbrev cov_0_5 := M036.MovePoolCert3_0.cov_0_5
abbrev cov_0_6 := M036.MovePoolCert3_0.cov_0_6
abbrev cov_0_7 := M036.MovePoolCert3_0.cov_0_7
abbrev cov_1_0 := M036.MovePoolCert3_0.cov_1_0
abbrev cov_1_1 := M036.MovePoolCert3_0.cov_1_1
abbrev cov_1_2 := M036.MovePoolCert3_0.cov_1_2
abbrev cov_1_3 := M036.MovePoolCert3_0.cov_1_3
abbrev cov_1_4 := M036.MovePoolCert3_0.cov_1_4
abbrev cov_1_5 := M036.MovePoolCert3_0.cov_1_5
abbrev cov_1_6 := M036.MovePoolCert3_0.cov_1_6
abbrev cov_1_7 := M036.MovePoolCert3_0.cov_1_7
abbrev cov_2_0 := M036.MovePoolCert3_1.cov_2_0
abbrev cov_2_1 := M036.MovePoolCert3_1.cov_2_1
abbrev cov_2_2 := M036.MovePoolCert3_1.cov_2_2
abbrev cov_2_3 := M036.MovePoolCert3_1.cov_2_3
abbrev cov_2_4 := M036.MovePoolCert3_1.cov_2_4
abbrev cov_2_5 := M036.MovePoolCert3_1.cov_2_5
abbrev cov_2_6 := M036.MovePoolCert3_1.cov_2_6
abbrev cov_2_7 := M036.MovePoolCert3_1.cov_2_7
abbrev cov_3_0 := M036.MovePoolCert3_1.cov_3_0
abbrev cov_3_1 := M036.MovePoolCert3_1.cov_3_1
abbrev cov_3_2 := M036.MovePoolCert3_1.cov_3_2
abbrev cov_3_3 := M036.MovePoolCert3_1.cov_3_3
abbrev cov_3_4 := M036.MovePoolCert3_1.cov_3_4
abbrev cov_3_5 := M036.MovePoolCert3_1.cov_3_5
abbrev cov_3_6 := M036.MovePoolCert3_1.cov_3_6
abbrev cov_3_7 := M036.MovePoolCert3_1.cov_3_7
abbrev cov_4_0 := M036.MovePoolCert3_2.cov_4_0
abbrev cov_4_1 := M036.MovePoolCert3_2.cov_4_1
abbrev cov_4_2 := M036.MovePoolCert3_2.cov_4_2
abbrev cov_4_3 := M036.MovePoolCert3_2.cov_4_3
abbrev cov_4_4 := M036.MovePoolCert3_2.cov_4_4
abbrev cov_4_5 := M036.MovePoolCert3_2.cov_4_5
abbrev cov_4_6 := M036.MovePoolCert3_2.cov_4_6
abbrev cov_4_7 := M036.MovePoolCert3_2.cov_4_7
abbrev cov_5_0 := M036.MovePoolCert3_2.cov_5_0
abbrev cov_5_1 := M036.MovePoolCert3_2.cov_5_1
abbrev cov_5_2 := M036.MovePoolCert3_2.cov_5_2
abbrev cov_5_3 := M036.MovePoolCert3_2.cov_5_3
abbrev cov_5_4 := M036.MovePoolCert3_2.cov_5_4
abbrev cov_5_5 := M036.MovePoolCert3_2.cov_5_5
abbrev cov_5_6 := M036.MovePoolCert3_2.cov_5_6
abbrev cov_5_7 := M036.MovePoolCert3_2.cov_5_7
abbrev cov_6_0 := M036.MovePoolCert3_3.cov_6_0
abbrev cov_6_1 := M036.MovePoolCert3_3.cov_6_1
abbrev cov_6_2 := M036.MovePoolCert3_3.cov_6_2
abbrev cov_6_3 := M036.MovePoolCert3_3.cov_6_3
abbrev cov_6_4 := M036.MovePoolCert3_3.cov_6_4
abbrev cov_6_5 := M036.MovePoolCert3_3.cov_6_5
abbrev cov_6_6 := M036.MovePoolCert3_3.cov_6_6
abbrev cov_6_7 := M036.MovePoolCert3_3.cov_6_7
abbrev cov_7_0 := M036.MovePoolCert3_3.cov_7_0
abbrev cov_7_1 := M036.MovePoolCert3_3.cov_7_1
abbrev cov_7_2 := M036.MovePoolCert3_3.cov_7_2
abbrev cov_7_3 := M036.MovePoolCert3_3.cov_7_3
abbrev cov_7_4 := M036.MovePoolCert3_3.cov_7_4
abbrev cov_7_5 := M036.MovePoolCert3_3.cov_7_5
abbrev cov_7_6 := M036.MovePoolCert3_3.cov_7_6
abbrev cov_7_7 := M036.MovePoolCert3_3.cov_7_7

end M036.MovePoolCert3
end
