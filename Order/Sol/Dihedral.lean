module

public import Order.Sol.Affine

/-! The affine hypotheses by themselves suffice. Even a finite kernel
of the action is harmless. -/

@[expose] public section

namespace Retreat
open scoped commutatorElement Pointwise
variable {G : Type*} [Group G]

theorem vanish {H : Subgroup G} {f : G → ℝ}
    (add : ∀ a ∈ H, ∀ b ∈ H, f (a * b) = f a + f b) :
    ∀ x ∈ ⁅H, H⁆, f x = 0 := by
  have z : f 1 = 0 := by simpa using (add 1 H.one_mem 1 H.one_mem).symm
  have neg (g) (h : g ∈ H) : f g⁻¹ = -f g := by
    have w := add g h _ (H.inv_mem h)
    rw [mul_inv_cancel, z] at w
    linarith
  let L : Subgroup G :=
    { carrier := {g | g ∈ H ∧ f g = 0}
      one_mem' := ⟨H.one_mem, z⟩
      mul_mem' := fun a b => ⟨H.mul_mem a.1 b.1, by rw [add _ a.1 _ b.1, a.2, b.2, zero_add]⟩
      inv_mem' := fun a => ⟨H.inv_mem a.1, by rw [neg _ a.1, a.2, neg_zero]⟩ }
  have sub : ⁅H, H⁆ ≤ L := by
    rw [Subgroup.commutator_le]
    intro a ha b hb
    refine ⟨H.commutator_le_self (Subgroup.commutator_mem_commutator ha hb), ?_⟩
    rw [commutatorElement_def, add _ (H.mul_mem (H.mul_mem ha hb) (H.inv_mem ha)) _ (H.inv_mem hb),
        add _ (H.mul_mem ha hb) _ (H.inv_mem ha), add _ ha _ hb, neg _ ha, neg _ hb]
    ring
  exact fun x hx => (sub hx).2

theorem finite_kernel (n : ℕ) (h : Finite (derivedSeries G n)) : Small G := by
  classical
  let N := derivedSeries G n
  have q : derivedSeries (G ⧸ N) n = ⊥ := by
    rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective N), Subgroup.map_eq_bot_iff,
      QuotientGroup.ker_mk']
  have f : Fol G := by
    apply extend (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N) _ (fol_derived n q)
    rw [QuotientGroup.ker_mk']
    let _ : Fintype N := Fintype.ofFinite _
    intro S r hr
    refine ⟨Finset.univ, lt_of_le_of_lt
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.subset_univ _))) ?_⟩
    exact lt_mul_of_one_lt_left (by simp; positivity) hr
  intro S
  obtain ⟨F, lt⟩ := f S 2 (by norm_num)
  exact ⟨F, by exact_mod_cast lt⟩

namespace Affine
variable (M : Affine G)
include M

theorem derived : Finite (derivedSeries G 4) := by
  have odd (g) (h : g ∈ derivedSeries G 1) : M.sign g = 1 := by
    have c : g ∈ commutator G := h
    have p : commutator G ≤ M.sign.ker := by
      apply Subgroup.commutator_le.mpr
      intro a _ b _
      rw [MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul]
      calc
        _ = M.sign (a * a⁻¹) * M.sign (b * b⁻¹) := by simp only [map_mul]; ring
        _ = 1 := by simp
    exact p c
  have ht : ∀ g ∈ derivedSeries G 2, M.D.t g = 0 := by
    apply vanish (H := derivedSeries G 1)
    intro a _ b hb
    exact (M.even (odd b hb) a).1.trans (add_comm _ _)
  have back {i j : ℕ} {g : G} (le : i ≤ j) (h : g ∈ derivedSeries G j) :
      g ∈ derivedSeries G i := derivedSeries_antitone G le h
  have nzero (g) (hg : g ∈ derivedSeries G 2) : M.n g = 0 := by
    have := ht g hg
    rw [M.time] at this
    exact_mod_cast this
  have hx : ∀ g ∈ derivedSeries G 3, M.D.x g = 0 := by
    apply vanish (H := derivedSeries G 2)
    intro a _ b hb
    simpa [nzero b hb, add_comm] using (M.even (odd b (back (by decide) hb)) a).2.1
  have hy : ∀ g ∈ derivedSeries G 3, M.D.y g = 0 := by
    apply vanish (H := derivedSeries G 2)
    intro a _ b hb
    simpa [nzero b hb, add_comm] using (M.even (odd b (back (by decide) hb)) a).2.2.1
  have hz : ∀ g ∈ derivedSeries G 4, M.D.z g = 0 := by
    apply vanish (H := derivedSeries G 3)
    intro a _ b hb
    simpa [hx b hb, hy b hb, add_comm] using (M.even (odd b (back (by decide) hb)) a).2.2.2
  apply (M.proper 0).subset
  intro g hg
  change g ∈ derivedSeries G 4 at hg
  simp [ht g (back (by decide) hg), hx g (back (by decide) hg),
    hy g (back (by decide) hg), hz g hg]

theorem nonUP : ¬UniqueProds G :=
  M.D.sol_nonUP (finite_kernel 4 M.derived) M.chart
end Affine
end Retreat
