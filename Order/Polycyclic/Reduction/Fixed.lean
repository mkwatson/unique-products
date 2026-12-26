module
public import Order.Polycyclic.Reduction.Central

/-! Kernel and image of a central difference, computed modulo B. -/
@[expose] public section
namespace Poly.Grid
open Subgroup
open scoped commutatorElement
variable {G P : Type} [Group G] {K N : Subgroup G} [N.Normal] [Fintype P]
  (D : Grid N P)

theorem no_fixed (idx : (⁅K,N⁆).IsFiniteRelIndex N)
    (stop : ∃ n, K.lowerCentralSeries n ≤ N)
    (B : Submodule ℝ (Euclid P)) (st : D.Invariant B K)
    (w : Euclid P) (fix : ∀ k ∈ K, D.act k w - w ∈ B) : w ∈ B := by
  induction B using (IsNoetherian.wf (inferInstance : IsNoetherian ℝ (Euclid P))).induction
      generalizing w with
  | ind B ih =>
    by_contra out
    obtain ⟨x,hx,⟨a,ha⟩,comm⟩ := D.central_element B idx
      (fun e => out (by simp [e])) stop
    let S := (D.act x).toLinearMap - LinearMap.id
    have e (v) : S v = D.act x v - v := rfl
    have eq (k) (hk : k ∈ K) (v) : S (D.act k v) - D.act k (S v) ∈ B := by
      rw [e,e,map_sub,sub_sub_sub_cancel_right]
      exact comm _ hk _
    let C := B.comap S
    have gt : B < C := by
      apply lt_of_le_not_ge (fun v hv => B.sub_mem (st _ hx v hv) hv)
      exact fun h => out (h (show w ∈ C from fix x hx))
    have ci : D.Invariant C K := by
      intro k hk v hv
      exact (B.sub_mem_iff_left (st _ hk _ hv)).mp (eq k hk v)
    let L := B ⊔ LinearMap.range S
    have left : B ≤ L := le_sup_left
    have right : LinearMap.range S ≤ L := le_sup_right
    have gl : B < L := by
      apply lt_of_le_not_ge le_sup_left
      exact fun h => ha (h (show S a ∈ L from right (LinearMap.mem_range_self S a)))
    have li : D.Invariant L K := by
      intro k hk v hv
      obtain ⟨b,hb,_,⟨z,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hv
      rw [map_add]
      apply L.add_mem (left (st _ hk _ hb))
      have hz : S (D.act k z) ∈ L := right (LinearMap.mem_range_self _ _)
      exact (L.sub_mem_iff_right hz).mp (left (eq k hk z))
    have wl : w ∈ L := ih L gl li w (fun k hk => left (fix k hk))
    obtain ⟨b,hb,_,⟨z,rfl⟩,hw⟩ := Submodule.mem_sup.mp wl
    subst w
    have fz (k) (hk : k ∈ K) : D.act k z - z ∈ C := by
      change S _ ∈ B
      rw [map_sub]
      have ft := fix k hk
      rw [map_add,add_sub_add_comm] at ft
      have hz := (B.add_mem_iff_right (B.sub_mem (st _ hk _ hb) hb)).mp ft
      simpa only [sub_add_sub_cancel] using B.add_mem (eq k hk z) hz
    exact out (B.add_mem hb (ih C gt ci z fz))

end Poly.Grid
