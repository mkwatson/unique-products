module

public import Order.Amen.Gamma3Base
public import Order.Amen.Gamma3Structure
public import Order.Amen.Main

/-!
# Complete `Γ₃` separation witness

Combines `Amen.Gamma3Base`, `Amen.Gamma3Structure`, and `Amen.Main` to conclude
`gamma3_not_uniqueProds : ¬ UniqueProds Gamma3`.
-/

@[expose] public section

namespace AmenUP.Gamma3Proof

/-- `Γ₃` is nontrivial (`gR ≠ 1`). -/
instance gamma3_nontrivial : Nontrivial Gamma3 :=
  ⟨⟨gR, 1, fun h => by
    have h02 : gR.1.1 0 2 = (1 : Matrix (Fin 3) (Fin 3) ℚ) 0 2 :=
      congrArg (fun x : Gamma3 => x.1.1 0 2) h
    norm_num [gR, gamma3R, gamma3RMat] at h02⟩⟩

/-- `Γ₃` fails the unique product property, as a direct corollary of the main equivalence
together with `gamma3_virtuallySolvableFiniteHirsch` and `gamma3_finite_abelianization`. -/
theorem gamma3_not_uniqueProds : ¬ UniqueProds Gamma3 := by
  intro up
  have hli : IsLocallyIndicable Gamma3 :=
    AmenUP.Main.up_implies_locallyIndicable_of_virtuallySolvableFiniteHirsch
      gamma3_virtuallySolvableFiniteHirsch up
  have : Group.FG (⊤ : Subgroup Gamma3) :=
    Group.fg_of_surjective (f := (Subgroup.topEquiv (G := Gamma3)).symm.toMonoidHom)
      (Subgroup.topEquiv (G := Gamma3)).symm.surjective
  have : Nontrivial (⊤ : Subgroup Gamma3) :=
    (Subgroup.topEquiv (G := Gamma3)).symm.injective.nontrivial
  obtain ⟨f, hf⟩ := hli ⊤
  let g : Gamma3 →* Multiplicative ℤ := f.comp (Subgroup.topEquiv (G := Gamma3)).symm.toMonoidHom
  have hg_surj : Function.Surjective g := hf.comp (Subgroup.topEquiv (G := Gamma3)).symm.surjective
  have hAb_surj : Function.Surjective (Abelianization.lift g) := fun z => by
    obtain ⟨x, rfl⟩ := hg_surj z
    exact ⟨Abelianization.of x, by simp⟩
  have : Infinite (Abelianization Gamma3) := Infinite.of_surjective _ hAb_surj
  have : Finite (Abelianization Gamma3) := gamma3_finite_abelianization
  exact not_finite (Abelianization Gamma3)

end AmenUP.Gamma3Proof
