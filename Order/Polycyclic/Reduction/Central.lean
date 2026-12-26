module
public import Order.Polycyclic.Reduction.Refine
public import Order.Polycyclic.Reduction.Block

/-! For any proper invariant B, find a nonzero operator on the quotient
commuting with the action. It kills every fixed vector. -/
@[expose] public section
namespace Poly.Grid
open Subgroup
open scoped commutatorElement
variable {G P : Type} [Group G] {K H N : Subgroup G} [N.Normal] [Fintype P]
  (D : Grid N P) (B : Submodule ℝ (Euclid P))

def Invariant (K : Subgroup G) : Prop :=
  ∀ k ∈ K, ∀ v ∈ B, D.act k v ∈ B

def TrivialOn (K : Subgroup G) : Prop :=
  ∀ k ∈ K, ∀ v, D.act k v - v ∈ B

theorem moves (idx : (⁅K,N⁆).IsFiniteRelIndex N) (pr : B ≠ ⊤) : ¬ D.TrivialOn B K := by
  classical
  intro ht
  have := HasUniqueDiv.of_isTorsionFree ℝ (Euclid P ⧸ B)
  have zero (a : N) : B.mkQ (D.v a) = 0 := by
    apply fixed_zero idx (fun a => B.mkQ (D.v a)) _ _ a
    · intro x y
      simp only [D.plus,map_add]
    · intro h hh x
      rw [← D.act_v]
      exact (Submodule.Quotient.eq B).mpr (ht h hh _)
  have e : B.mkQ = 0 := by
    apply (PiLp.basisFun 2 ℝ P).ext
    intro i
    obtain ⟨a,ha⟩ := D.onto (Pi.single (M := fun _ => ℤ) i 1)
    have eq : D.v a = (PiLp.basisFun 2 ℝ P) i := by
      ext j
      by_cases ji : j = i <;> simp [Grid.v,ha,Pi.single_apply,ji]
    rw [← eq]
    exact zero a
  exact pr (Submodule.eq_top_iff'.mpr fun v =>
    (Submodule.Quotient.mk_eq_zero B).mp (LinearMap.congr_fun e v))

theorem trivial_N : D.TrivialOn B N := by
  intro x hx v
  have e : D.act x v = v := by
    apply D.determine (D.act x) (ContinuousLinearMap.id ℝ _) _ v
    intro a
    rw [D.act_v,D.inner_trivial x hx]
    rfl
  rw [e,sub_self]
  exact B.zero_mem

theorem central_element (idx : (⁅K,N⁆).IsFiniteRelIndex N) (pr : B ≠ ⊤)
    (stop : ∃ n, K.lowerCentralSeries n ≤ N) :
    ∃ x ∈ K, (∃ v, D.act x v - v ∉ B) ∧
      ∀ k ∈ K, ∀ v, D.act x (D.act k v) - D.act k (D.act x v) ∈ B := by
  classical
  have ex : ∃ n, D.TrivialOn B (K.lowerCentralSeries n) := by
    obtain ⟨n,h⟩ := stop
    exact ⟨n,fun g hg => D.trivial_N B g (h hg)⟩
  have h := Nat.find_spec ex
  have pos : Nat.find ex ≠ 0 := by
    intro e
    rw [e] at h
    exact D.moves B idx pr h
  obtain ⟨i,ei⟩ := Nat.exists_eq_succ_of_ne_zero pos
  have bad := Nat.find_min ex (show i < Nat.find ex by omega)
  unfold TrivialOn at bad
  push Not at bad
  obtain ⟨x,hx,v,hv⟩ := bad
  refine ⟨x,lowerCentralSeries_le_self _ _ hx,⟨v,hv⟩,fun k hk w => ?_⟩
  rw [ei,lowerCentralSeries_succ] at h
  have c := h _ (commutator_mem_commutator hx hk) (D.act (k*x) w)
  rw [← D.act_mul,show ⁅x,k⁆ * (k*x) = x*k by rw [commutatorElement_def]; group,
    D.act_mul,D.act_mul] at c
  exact c

end Poly.Grid
