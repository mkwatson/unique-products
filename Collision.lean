module

public import Collision.Diffuse
public import Collision.Capacity
public import Collision.Units

/-!
# Quantitative collision theory core library

Root module re-exporting the core definitions and theorems for diffuse groups, collision spectra
and capacity, and group-ring trivial units:

* `Collision.Diffuse`: extremal points, ravels, diffuse groups, left-orderable groups, and the
  implications `IsLeftOrderable → Diffuse → UniqueProds` and `Diffuse → IsMulTorsionFree`.
* `Collision.Capacity`: ordered representation counts `repCount`, the `k`-fold collision spectra
  `m1` and `m2`, collision capacity `collisionCapacity`, `uniqueProds_iff_capacity_eq_one`, and
  the diffuse coset ceiling `collisionCapacity_le_index_of_diffuse`.
* `Collision.Units`: trivial units `HasTrivialUnits`, the unit-defect collision number `mUnit`,
  nontrivial unit support `unitSupport`, `uniqueProds_iff_mUnit_eq_top`, and
  `mUnit_le_unitSupport`.
-/
