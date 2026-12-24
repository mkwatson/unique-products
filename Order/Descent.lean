module

public import Order.Classification

/-! A finite test on the rational derived series. -/

@[expose] public section

namespace Fibres
noncomputable section

/-- The inverse image of the torsion subgroup of the abelianization. -/
def radical (G : Type) [Group G] : Subgroup G :=
  (CommGroup.torsion (Abelianization G)).comap Abelianization.of

/-- The group becomes trivial after `k` iterations of `radical`. -/
def Ends : (k : ℕ) → (G : Type) → [Group G] → Prop
  | 0, G, _ => Subsingleton G
  | k + 1, G, _ => Ends k (radical G)

variable {G H F : Type} [Group G] [Group H] [Group F]

theorem Ends.trivial (k : ℕ) [Subsingleton G] : Ends k G := by
  induction k generalizing G with
  | zero => exact (inferInstance : Subsingleton G)
  | succ k ih => exact ih (G := radical G)

theorem Ends.kill {k : ℕ} (h : Ends k G) [Finite (Abelianization F)] (f : F →* G) (x : F) :
    f x = 1 := by
  induction k generalizing G with
  | zero =>
    let _ : Subsingleton G := h
    exact Subsingleton.elim _ _
  | succ k ih =>
    have mem (y : F) : f y ∈ radical G := by
      apply (CommGroup.mem_torsion _).mpr
      have t := torsion_image (Abelianization.lift (Abelianization.of.comp f))
        (isOfFinOrder_of_finite (Abelianization.of y))
      rw [Abelianization.lift_apply_of] at t
      exact t
    exact congrArg Subtype.val (ih (G := radical G) h (f.codRestrict _ mem))

theorem Ends.local {k : ℕ} (h : Ends k G) : Local G := by
  intro K _ nt
  obtain ⟨x, ne⟩ := exists_ne (1 : K)
  exact ⟨fun _ => ne (Subtype.ext (h.kill K.subtype x))⟩

theorem smaller [Finite H] (π : G →* H) [IsMulCommutative π.ker] (u : UniqueProds G)
    [Nontrivial (radical G)] : ¬Function.Surjective (π.comp (radical G).subtype) := by
  let _ := torsionFree u
  let _ := Fintype.ofFinite H
  intro sur
  choose r sec using sur
  obtain ⟨x, hx⟩ := exists_ne (1 : radical G)
  let s (h) := (r h).val
  let K := Subgroup.closure (insert x.val (Set.range s))
  let _ : Group.FG K := closure_fg ((Set.finite_range _).insert _)
  let _ : Nontrivial K := ⟨⟨⟨x.val, Subgroup.subset_closure (Set.mem_insert _ _)⟩, 1,
    fun e => hx (Subtype.ext (congrArg (fun z : K => (z.val : G)) e))⟩⟩
  have sub : K ≤ radical G := by
    unfold K
    rw [Subgroup.closure_le]
    exact Set.insert_subset x.prop (by rintro _ ⟨h, rfl⟩; exact (r h).prop)
  apply descend π s sec K (fun h => Subgroup.subset_closure (Set.mem_insert_of_mem _ ⟨h, rfl⟩))
  · exact fun a => (CommGroup.mem_torsion _).mp (sub a.prop)
  exact UniqueProds.of_injective_mulHom K.subtype.toMulHom Subtype.val_injective u

theorem half [Finite H] (π : F →* H) (ns : ¬Function.Surjective π) :
    Nat.card π.range * 2 ≤ Nat.card H := by
  have ns' : ¬Function.Surjective ((π.range).subtype) := by
    intro s
    apply ns
    intro y
    obtain ⟨⟨_, x, rfl⟩, rfl⟩ := s y
    exact ⟨x, rfl⟩
  have lt : Nat.card π.range < Nat.card H := by
    let _ := Fintype.ofFinite H
    let _ := Fintype.ofFinite π.range
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_lt_of_injective_not_surjective _ Subtype.val_injective ns'
  obtain ⟨d, hd⟩ := π.range.card_subgroup_dvd_card
  have big : 2 ≤ d := by
    by_contra! sm
    have b := Nat.mul_le_mul_left (Nat.card π.range) (show d ≤ 1 by omega)
    omega
  rw [hd]
  exact Nat.mul_le_mul_left _ big

theorem bounded_series [Finite H] (π : G →* H) [IsMulCommutative π.ker] (k : ℕ)
    (bound : Nat.card H < 2 ^ k) : UniqueProds G ↔ Ends k G := by
  refine ⟨fun u => ?_, fun h => h.local.up⟩
  induction k generalizing G H with
  | zero => exact False.elim ((not_lt_of_ge (show 1 ≤ Nat.card H from Nat.card_pos))
      (by simpa using bound))
  | succ k ih =>
    change Ends k (radical G)
    cases subsingleton_or_nontrivial (radical G) with
    | inl s => exact Ends.trivial _
    | inr nt =>
      let ρ := π.comp (radical G).subtype
      let _ : IsMulCommutative ρ.ker := restrict π _
      let _ : IsMulCommutative ρ.rangeRestrict.ker := by
          rw [MonoidHom.ker_rangeRestrict]; infer_instance
      have lt := (half ρ (smaller π u)).trans_lt bound
      rw [pow_succ] at lt
      exact ih ρ.rangeRestrict (by omega)
        (UniqueProds.of_injective_mulHom (radical G).subtype.toMulHom Subtype.val_injective u)

theorem logarithmic [Finite H] (π : G →* H) [IsMulCommutative π.ker] :
    UniqueProds G ↔ Ends (Nat.log 2 (Nat.card H) + 1) G :=
  bounded_series π _ (Nat.lt_pow_succ_log_self (by decide) _)

end

end Fibres
