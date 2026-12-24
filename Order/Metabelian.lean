module

public import Order.Derived
public import Order.Ball

@[expose] public section

namespace Odd.Affine
noncomputable section
open Finset
attribute [local instance] commutatorElement

variable {G : Type} [Group G]
  {P C : Type} [Fintype P] [Nonempty P] [AddCommGroup C]

/-- When the two generators control all the directions, the length
of the walks can be any common period of the rotations. -/
theorem in_coordinates [Fintype (H G)] {F : Frame (H G) (P → ℤ) C}
    (e : G ≃* F.Point) (et : ∀ g, (e g).h = tag g)
    (covers : ∀ v : P → ℤ, ∃ g ∈ commutator G, (e g).z = Fintype.card (H G) • v)
    (a b : G) (gen : Subgroup.closure ({a, b} : Set G) = ⊤)
    (r : H G) (nr : r ≠ 0)
    (m : ℕ) (period : ∀ h : H G, (m + 1) • h = 0) :
    ∃ A B : Finset G, A.Nonempty ∧ B.Nonempty ∧
      A.card ≤ Fintype.card (H G) * ((m + 1) * (m + 1)) ∧
      ∀ x ∈ A, ∀ y ∈ B, ¬UniqueMul A B x y := by
  classical
  let c := (e ⁅a, b⁆).z
  have hc : F.grade c = 0 := by
    unfold c
    rw [Frame.Point.ok, et, commutatorElement_def,
        show tag (a * b * a⁻¹ * b⁻¹) = 0 by simp, F.origin]
  let u (g : G) := if tag g = 0 then r else tag g
  have ne (g : G) : u g ≠ 0 := by unfold u; split <;> assumption
  let D := drift F (u a) (ne a) (period _) c hc (F.rep (u a))
  let E := drift F (u b) (ne b) (period _) c hc (-F.rep (u b))
  let M := summit F D.x E.x
  have reduce (g) (h : c - F.R (u g) c ∈ small F M) :
      c - F.R (tag g) c ∈ small F M := by
    by_cases t : tag g = 0
    · simp [t, F.id]
    exact (show u g = tag g from ite_eq_right t) ▸ h
  have hi (L : (P → ℤ) →+ ℤ) (k : H G ⊕ H G) :
      Sum.elim (fun s => L (F.R s D.x)) (fun s => L (F.R s E.x)) k ≤ M L :=
    le_sup' (f := fun i => Sum.elim (fun s => L (F.R s D.x)) (fun s => L (F.R s E.x)) i)
      (mem_univ k)
  have ha := reduce a (small_diff F M c (u a) (fun L k => hi L (.inl k)))
  have hb := reduce b (small_diff F M c (u b) (fun L k => hi L (.inr k)))
  have h := small_average F M c (zero_sum e et a b) (paths F a b gen c M ha hb)
  let ctrl := controlOfSpan D E (span_of_small e et a b gen covers M h)
  obtain ⟨A, B, na, nb, sz, bad⟩ := witness D E (F.lift (u a)) (by
    change F.grade (-F.rep (u b)) = -F.mark (u b)
    rw [map_neg, F.lift]) ctrl
  refine ⟨A.image e.symm, B.image e.symm, na.image _, nb.image _, card_image_le.trans sz, ?_⟩
  intro x hx y hy un
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
  apply bad i hi j hj
  intro p q hp hq eq
  obtain ⟨s, t⟩ := un (mem_image_of_mem e.symm hp) (mem_image_of_mem e.symm hq)
    (by rw [← map_mul, ← map_mul, eq])
  exact ⟨e.symm.injective s, e.symm.injective t⟩

variable [Nontrivial G] [IsMulTorsionFree G]
  [IsMulCommutative (commutator G)] [Finite (Abelianization G)]

/-- A quantitative obstruction for two-generator torsion-free metabelian
groups with finite abelianization. The period may be its exponent. -/
theorem metabelian (a b : G) (gen : Subgroup.closure ({a, b} : Set G) = ⊤)
    (n : ℕ) (pos : 0 < n) (kill : ∀ t : Abelianization G, t ^ n = 1) :
    ∃ A B : Finset G, A.Nonempty ∧ B.Nonempty ∧
      A.card ≤ Nat.card (Abelianization G) * n ^ 2 ∧
      ∀ x ∈ A, ∀ y ∈ B, ¬UniqueMul A B x y := by
  let _ : Group.FG G := Group.fg_iff.mpr ⟨_, gen, Set.toFinite _⟩
  let _ : (commutator G).FiniteIndex :=
    Subgroup.finiteIndex_iff_finite_quotient.mpr (inferInstanceAs (Finite (Abelianization G)))
  let _ : Group.FG (commutator G) := (commutator G).fg_of_index_ne_zero
  let _ : CommGroup (commutator G) :=
    { (inferInstance : Group (commutator G)) with mul_comm := mul_comm' }
  obtain ⟨g, ng⟩ := exists_ne (1 : G)
  have inN : g ^ n ∈ commutator G := by
    rw [← Abelianization.ker_of, MonoidHom.mem_ker, map_pow, kill]
  have ngn : g ^ n ≠ 1 := fun z => ng
    (IsMulTorsionFree.eq_of_pow_eq_pow_of_commute pos.ne' (Commute.one_right g)
      (z.trans (one_pow n).symm))
  let _ : Nontrivial (commutator G) :=
    ⟨⟨⟨g ^ n, inN⟩, 1, fun eq => ngn (congrArg Subtype.val eq)⟩⟩
  have nz : ∃ r : H G, r ≠ 0 := by
    by_contra! h
    have all (x : G) : x ∈ commutator G := (ker _).mp (h _)
    have com : IsMulCommutative G := ⟨⟨fun x y => congrArg Subtype.val
      (mul_comm (⟨x, all x⟩ : commutator G) ⟨y, all y⟩)⟩⟩
    have mem := all g
    rw [(commutator_eq_bot_iff G).mpr com, Subgroup.mem_bot] at mem
    exact ng mem
  obtain ⟨r, nr⟩ := nz
  obtain ⟨P, hP, pP, ⟨f⟩⟩ := basis_exists (Additive (commutator G))
  let _ := Fintype.ofFinite P
  let _ := Fintype.ofFinite (H G)
  obtain ⟨C, add, F, e, et, covers⟩ := coordinates f
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have card : Nat.card (Abelianization G) = Fintype.card (H G) :=
    (Nat.card_congr Additive.ofMul).trans Nat.card_eq_fintype_card
  rw [card, pow_two]
  exact in_coordinates e et covers a b gen r nr m (fun k => congrArg Additive.ofMul (kill k.toMul))

theorem no_unique (a b : G) (gen : Subgroup.closure ({a, b} : Set G) = ⊤) :
    ¬UniqueProds G := by
  obtain ⟨_, _, u, v, _, bad⟩ := metabelian a b gen _ Nat.card_pos (fun _ => pow_card_eq_one')
  intro up
  obtain ⟨x, hx, y, hy, w⟩ := up.uniqueMul_of_nonempty u v
  exact bad x hx y hy w

end

end Odd.Affine
