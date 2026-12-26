module
public import Order.HigherRank.Congruence
public import Order.HigherRank.RavelData
public import Order.HigherRank.Gamma3Props

/-!
# Proof that `Γ(3) ≤ SL₃(ℤ)` is not diffuse

Combines the kernel-checked 352-matrix ravel in `RavelData` with the soundness
theorem in `RavelCore` to prove `HigherRank.Proved.gamma3_not_diffuse`,
alongside `HigherRank.Proved.gamma3_finiteIndex` and
`HigherRank.Proved.gamma3_torsionFree` from `Gamma3Props`.
-/

@[expose] public section
namespace HigherRank.Proved

/-- `Γ(3) ≤ SL₃(ℤ)` is not diffuse (explicit 352-element ravel). -/
theorem gamma3_not_diffuse : ¬ HigherRank.Diffuse HigherRank.Gamma3 :=
  HigherRank.Ravel.not_diffuse_of_checkTree
    HigherRank.Ravel.ravelTree
    HigherRank.Ravel.ravelTree_check
    HigherRank.Ravel.ravelTree_nonempty

end HigherRank.Proved
end
