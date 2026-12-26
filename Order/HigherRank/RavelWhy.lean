module
public import Order.HigherRank.SLn

/-!
# The Heisenberg hexagon criterion and its consequences for `SLₙ(ℤ)`

The seven headline theorems, collected in `namespace HigherRank.Proved`. The proofs are in
`Order.HigherRank.Bending` (Heisenberg bending), `Order.HigherRank.Ladder` (the dyadic ladder),
`Order.HigherRank.Hexagon` (the hexagon ravel) and `Order.HigherRank.SLn` (root subgroups of
`Γ(N)` and finite-index subgroups).
-/

@[expose] public section
namespace HigherRank.Proved

/-- Quantitative Heisenberg hexagon criterion: if `s : ZMod 6 → H` is a Heisenberg hexagon with
nonzero exponents `m` whose six elements have infinite order, then `H` contains an explicit ravel
of cardinality at most `920 * Nat.log 2 M + 1610`, where `M = max_i |m i|`. -/
theorem heisenbergHexagon_exists_ravel {H : Type*} [Group H]
    {s : ZMod 6 → H} {m : ZMod 6 → ℤ} (h : IsHeisenbergHexagon s m)
    (hinf : ∀ i : ZMod 6, ∀ n : ℤ, n ≠ 0 → s i ^ n ≠ 1) :
    ∃ A : Finset H, IsRavel A ∧
      A.card ≤ 920 * Nat.log 2 (Finset.univ.sup fun i : ZMod 6 => (m i).natAbs) + 1610 :=
  HigherRank.Proof.heisenbergHexagon_exists_ravel h hinf

/-- Any group containing a nontrivial Heisenberg hexagon is not diffuse. -/
theorem heisenbergHexagon_not_diffuse {H : Type*} [Group H]
    {s : ZMod 6 → H} {m : ZMod 6 → ℤ} (h : IsHeisenbergHexagon s m) :
    ¬ Diffuse H :=
  HigherRank.Proof.heisenbergHexagon_not_diffuse h

/-- Any group receiving a homomorphism from `HexagonGroup m` (with all `m i ≠ 0`) that is
nontrivial on at least one generator is not diffuse. -/
theorem hexagonGroup_hom_not_diffuse {H : Type*} [Group H]
    {m : ZMod 6 → ℤ} (hm : ∀ i : ZMod 6, m i ≠ 0)
    (φ : HexagonGroup m →* H) (hφ : ∃ i : ZMod 6, φ (PresentedGroup.of i) ≠ 1) :
    ¬ Diffuse H :=
  HigherRank.Proof.hexagonGroup_hom_not_diffuse hm φ hφ

/-- Any group containing a copy of the finitely presented group `HexagonGroup (fun _ => N)`
(for any nonzero integer `N`) is not diffuse. -/
theorem hexagonGroup_embed_not_diffuse {H : Type*} [Group H]
    {N : ℤ} (hN : N ≠ 0) (φ : HexagonGroup (fun _ => N) →* H)
    (hφ : Function.Injective φ) :
    ¬ Diffuse H :=
  HigherRank.Proof.hexagonGroup_embed_not_diffuse hN φ hφ

/-- For every `n ≥ 3` and `N ≥ 1`, the principal congruence subgroup `Γ(N) ≤ SLₙ(ℤ)` contains
a ravel of cardinality at most `920 * Nat.log 2 N + 1610`. -/
theorem gamma_exists_ravel {n N : ℕ} (hn : 3 ≤ n) (hN : 1 ≤ N) :
    ∃ A : Finset (Gamma n N), IsRavel A ∧ A.card ≤ 920 * Nat.log 2 N + 1610 :=
  HigherRank.Proof.gamma_exists_ravel hn hN

/-- For every `n ≥ 3`, every finite-index subgroup `H ≤ SLₙ(ℤ)` contains a ravel of cardinality at
most `920 * Nat.log 2 (H.index ^ 6) + 1610`. -/
theorem sl_finiteIndex_exists_ravel {n : ℕ} (hn : 3 ≤ n)
    (H : Subgroup (Matrix.SpecialLinearGroup (Fin n) ℤ)) [H.FiniteIndex] :
    ∃ A : Finset H, IsRavel A ∧ A.card ≤ 920 * Nat.log 2 (H.index ^ 6) + 1610 :=
  HigherRank.Proof.sl_finiteIndex_exists_ravel hn H

/-- For every `n ≥ 3`, no finite-index subgroup of `SLₙ(ℤ)` is diffuse; in particular, `SLₙ(ℤ)`
is not virtually diffuse. -/
theorem sl_finiteIndex_not_diffuse {n : ℕ} (hn : 3 ≤ n)
    (H : Subgroup (Matrix.SpecialLinearGroup (Fin n) ℤ)) [H.FiniteIndex] :
    ¬ Diffuse H :=
  HigherRank.Proof.sl_finiteIndex_not_diffuse hn H

end HigherRank.Proved
end
