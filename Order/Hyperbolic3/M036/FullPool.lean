module
public import Order.Hyperbolic3.M036.FullShard0
public import Order.Hyperbolic3.M036.FullShard1
public import Order.Hyperbolic3.M036.FullShard2
public import Order.Hyperbolic3.M036.FullShard3
public import Order.Hyperbolic3.M036.FullShard4
public import Order.Hyperbolic3.M036.FullShard5
public import Order.Hyperbolic3.M036.FullShard6
public import Order.Hyperbolic3.M036.FullShard7
public import Order.Hyperbolic3.M036.FullShard8
public import Order.Hyperbolic3.M036.FullShard9
public import Order.Hyperbolic3.M036.FullShard10
public import Order.Hyperbolic3.M036.FullShard11
public import Order.Hyperbolic3.M036.FullShard12
public import Order.Hyperbolic3.M036.FullShard13
public import Order.Hyperbolic3.M036.FullShard14
public import Order.Hyperbolic3.M036.FullShard15

/-!
# Certified Item 10: `Boundary.Full M036.Faithful.model M036.FullPool.pool`

Assembles the 16 `decide +kernel` shards covering all 23,796 `V₄`-orbits of `B₃₅₀`
(95,173 elements) into an unconditional proof of `Boundary.Full`.
-/

@[expose] public section
namespace M036.FullPool

open Proof Proof.L Witness.M44 Boundary
open M036.Sym M036.DirichletData M036.Dirichlet M036.Faithful M036.Condition M036.FullBase M036.FullReps

lemma fullRoot_0 : getRep8 0 fullRoot = some (Five.coeff []) := by decide +kernel
lemma fullRoot_1 : getRep8 1 fullRoot = some (Five.coeff [a]) := by decide +kernel

private lemma getRep8_node {P : Prop} {c0 c1 c2 c3 c4 c5 c6 c7 : RepTree8} {idx : Nat}
    {u : Five.Four ℤ}
    (hget : getRep8 idx (.node c0 c1 c2 c3 c4 c5 c6 c7) = some u)
    (h0 : getRep8 (idx / 8) c0 = some u → P)
    (h1 : getRep8 (idx / 8) c1 = some u → P)
    (h2 : getRep8 (idx / 8) c2 = some u → P)
    (h3 : getRep8 (idx / 8) c3 = some u → P)
    (h4 : getRep8 (idx / 8) c4 = some u → P)
    (h5 : getRep8 (idx / 8) c5 = some u → P)
    (h6 : getRep8 (idx / 8) c6 = some u → P)
    (h7 : getRep8 (idx / 8) c7 = some u → P) : P := by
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

lemma fullRoot_closed (idx : Nat) (u : Five.Four ℤ) (hget : getRep8 idx fullRoot = some u) :
    ∀ w ∈ W22, F (evalSym (stepWord u w)) ≤ 350 → InOrbit fullRoot (stepWord u w) := by
  exact getRep8_node hget
    (fun h => getRep8_node h
      (fun h' => M036.FullShard0.closed_0_0 h')
      (fun h' => M036.FullShard0.closed_0_1 h')
      (fun h' => M036.FullShard0.closed_0_2 h')
      (fun h' => M036.FullShard0.closed_0_3 h')
      (fun h' => M036.FullShard1.closed_0_4 h')
      (fun h' => M036.FullShard1.closed_0_5 h')
      (fun h' => M036.FullShard1.closed_0_6 h')
      (fun h' => M036.FullShard1.closed_0_7 h'))
    (fun h => getRep8_node h
      (fun h' => M036.FullShard2.closed_1_0 h')
      (fun h' => M036.FullShard2.closed_1_1 h')
      (fun h' => M036.FullShard2.closed_1_2 h')
      (fun h' => M036.FullShard2.closed_1_3 h')
      (fun h' => M036.FullShard3.closed_1_4 h')
      (fun h' => M036.FullShard3.closed_1_5 h')
      (fun h' => M036.FullShard3.closed_1_6 h')
      (fun h' => M036.FullShard3.closed_1_7 h'))
    (fun h => getRep8_node h
      (fun h' => M036.FullShard4.closed_2_0 h')
      (fun h' => M036.FullShard4.closed_2_1 h')
      (fun h' => M036.FullShard4.closed_2_2 h')
      (fun h' => M036.FullShard4.closed_2_3 h')
      (fun h' => M036.FullShard5.closed_2_4 h')
      (fun h' => M036.FullShard5.closed_2_5 h')
      (fun h' => M036.FullShard5.closed_2_6 h')
      (fun h' => M036.FullShard5.closed_2_7 h'))
    (fun h => getRep8_node h
      (fun h' => M036.FullShard6.closed_3_0 h')
      (fun h' => M036.FullShard6.closed_3_1 h')
      (fun h' => M036.FullShard6.closed_3_2 h')
      (fun h' => M036.FullShard6.closed_3_3 h')
      (fun h' => M036.FullShard7.closed_3_4 h')
      (fun h' => M036.FullShard7.closed_3_5 h')
      (fun h' => M036.FullShard7.closed_3_6 h')
      (fun h' => M036.FullShard7.closed_3_7 h'))
    (fun h => getRep8_node h
      (fun h' => M036.FullShard8.closed_4_0 h')
      (fun h' => M036.FullShard8.closed_4_1 h')
      (fun h' => M036.FullShard8.closed_4_2 h')
      (fun h' => M036.FullShard8.closed_4_3 h')
      (fun h' => M036.FullShard9.closed_4_4 h')
      (fun h' => M036.FullShard9.closed_4_5 h')
      (fun h' => M036.FullShard9.closed_4_6 h')
      (fun h' => M036.FullShard9.closed_4_7 h'))
    (fun h => getRep8_node h
      (fun h' => M036.FullShard10.closed_5_0 h')
      (fun h' => M036.FullShard10.closed_5_1 h')
      (fun h' => M036.FullShard10.closed_5_2 h')
      (fun h' => M036.FullShard10.closed_5_3 h')
      (fun h' => M036.FullShard11.closed_5_4 h')
      (fun h' => M036.FullShard11.closed_5_5 h')
      (fun h' => M036.FullShard11.closed_5_6 h')
      (fun h' => M036.FullShard11.closed_5_7 h'))
    (fun h => getRep8_node h
      (fun h' => M036.FullShard12.closed_6_0 h')
      (fun h' => M036.FullShard12.closed_6_1 h')
      (fun h' => M036.FullShard12.closed_6_2 h')
      (fun h' => M036.FullShard12.closed_6_3 h')
      (fun h' => M036.FullShard13.closed_6_4 h')
      (fun h' => M036.FullShard13.closed_6_5 h')
      (fun h' => M036.FullShard13.closed_6_6 h')
      (fun h' => M036.FullShard13.closed_6_7 h'))
    (fun h => getRep8_node h
      (fun h' => M036.FullShard14.closed_7_0 h')
      (fun h' => M036.FullShard14.closed_7_1 h')
      (fun h' => M036.FullShard14.closed_7_2 h')
      (fun h' => M036.FullShard14.closed_7_3 h')
      (fun h' => M036.FullShard15.closed_7_4 h')
      (fun h' => M036.FullShard15.closed_7_5 h')
      (fun h' => M036.FullShard15.closed_7_6 h')
      (fun h' => M036.FullShard15.closed_7_7 h'))

theorem ball350_complete (g : Γ) (hF : F (ρSym g) ≤ 350) :
    ∃ v : Five.Four ℤ, InOrbit fullRoot v ∧ ρSym g = evalSym v :=
  ball350_complete_of_closed fullRoot_0 fullRoot_1 fullRoot_closed g hF

noncomputable section Pool
open Classical

lemma finite_inOrbit (t : RepTree8) : {v : Five.Four ℤ | InOrbit t v}.Finite := by
  have hsub : {v : Five.Four ℤ | InOrbit t v} ⊆
      ↑(t.toList.toFinset.biUnion fun p =>
        Finset.univ.image (fun k : Fin 4 => vSym k (unpackV p))) := by
    rintro v ⟨idx, u, hget, k, rfl⟩
    obtain ⟨p, hp, hu⟩ := mem_toList_of_getRep8 hget
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨p, List.mem_toFinset.mpr hp, Finset.mem_image.mpr ⟨k, Finset.mem_univ k, by rw [hu]⟩⟩
  exact (Finset.finite_toSet _).subset hsub

/-- The explicit finite move pool consisting of all nonidentity elements of `Γ` whose symmetric
coordinates lie in the `V₄`-orbit of the certified 23,796-orbit tree `fullRoot`. -/
def pool : Finset Γ :=
  ((finite_inOrbit fullRoot).toFinset.biUnion fun v =>
    if h : ∃ g : Γ, ρSym g = evalSym v then {Classical.choose h} else ∅).erase 1

lemma mem_pool_of_inOrbit {g : Γ} (hne : g ≠ 1) {v : Five.Four ℤ}
    (hv : InOrbit fullRoot v) (heq : ρSym g = evalSym v) : g ∈ pool := by
  unfold pool
  rw [Finset.mem_erase]
  refine ⟨hne, Finset.mem_biUnion.mpr ⟨v, (finite_inOrbit fullRoot).mem_toFinset.mpr hv, ?_⟩⟩
  have hex : ∃ g' : Γ, ρSym g' = evalSym v := ⟨g, heq⟩
  change g ∈ if h : ∃ g' : Γ, ρSym g' = evalSym v then {Classical.choose h} else ∅
  simp only [hex, ↓reduceDIte, Finset.mem_singleton]
  exact ρSym_inj (heq.trans (Classical.choose_spec hex).symm)

/-- Unconditional Item 10 (`Boundary.Full M036.Faithful.model M036.FullPool.pool`). -/
theorem full : Boundary.Full M036.Faithful.model pool := by
  intro g hne hFdiag
  have hFsym : F (ρSym g) ≤ 350 := by
    have hcond := sym_le_seven_fourths_diag g
    change F (Rep.ρ g) ≤ 200 at hFdiag
    linarith
  obtain ⟨v, hv, heq⟩ := ball350_complete g hFsym
  exact mem_pool_of_inOrbit hne hv heq

/-- Bridge to frozen `UniqueProds M036.G`: only `Boundary.Cover` (Item 11) remains. -/
theorem up_of_cover (hcover : Boundary.Cover M036.Faithful.frame pool) :
    UniqueProds M036.G :=
  M036.Faithful.up_of_full_cover pool full hcover

end Pool

end M036.FullPool
end
