module

public import Order.Gardam.Right

@[expose] public section

noncomputable section
namespace Cuts.Coordinates
open Index Associates MonoidAlgebra
local notation "mk" => Associates.mk
variable {G : Type*} [Group G] (D : Coordinates G) {k : Type*} [Field k]
variable (u : (Space D k)) (r : Bool) {f g : (Poly k)}

def meter := w (D.axis r).φ (cut (D.turns k) u r)

theorem one_step (p : D.Reversible u) (hg : g ≠ 0) :
    D.meter ((D.table k).block r f g * u) (!r) = D.meter u (!r) ∧
    2*w (D.axis r).φ (cut (D.turns k) u (!r)) + width (D.axis r).φ ((D.axis r).delta f g) ≤
      D.meter u r + D.meter ((D.table k).block r f g * u) r + 2*width (D.axis r).φ g := by
  have b := D.bounded u p
  have c := D.bounded _ (D.inv_block u r f g p (.inr hg))
  have nn := ((D.axis r).bound f hg).1
  rw [D.block_act] at c ⊢
  unfold meter
  rw [←D.delta_eq] at nn
  rw [opposite (D.turns k) u r f g b c nn]
  exact ⟨rfl,gain (D.turns k) u r (D.axis r) (D.matched r) hg b c⟩

theorem start_small (p : D.Reversible u) (h : (D.table k).Thin u) (n : u ≠ 0)
    (hf : f ≠ 0) (hg : g ≠ 0) (le : width (D.axis r).φ g ≤ width (D.axis r).φ f) :
    0 < D.meter ((D.table k).block r f g * u) r := by
  have b := (D.one_step u r (f:=f) p hg).2
  have q := ((D.axis r).mixed hf hg).2.2.2 le
  have a : D.meter u r = 0 := by rw [meter,D.single_cut _ _ h n,zeroWidth]
  rw [a,D.single_cut _ _ h n,zeroWidth] at b
  omega

theorem start (p : D.Reversible u) (h : (D.table k).Thin u) (n : u ≠ 0)
    (hf : f ≠ 0) (hg : g ≠ 0) :
    0 < D.meter ((D.table k).block r f g * u) r := by
  rcases le_total (width (D.axis r).φ g) (width (D.axis r).φ f) with le|le
  · exact D.start_small u r p h n hf hg le
  let z := (D.table k).block r 0 1 * u
  let y := (D.axis r).Y k
  have yn : y ≠ 0 := (D.axis r).Y_ne
  have zy : (D.table k).block r (y*g) f * z = D.scalar k y * ((D.table k).block r f g * u) := by
    have ze : z = ((D.turns k) r).a u := by unfold z; rw [D.block_act]; simp [change]
    rw [D.block_act,ze,D.block_act]
    change change (D.turns k) (((D.turns k) r).a u) r (y*g) f = y • (change (D.turns k) u r f g)
    rw [change,change,((D.turns k) r).sq,(D.matched r).2,smul_add,mul_smul,smul_comm f y,add_comm]
  have v := D.inv_block u r 0 1 p (.inr one_ne_zero)
  have nz : z ≠ 0 := by
    obtain ⟨x,c,cn,e⟩ := v
    intro eq
    change z*x = _ at e
    rw [eq,zero_mul] at e
    exact (D.table k).scalar_ne c cn e.symm
  have lt : width (D.axis r).φ f ≤ width (D.axis r).φ (y*g) := by
    rw [width_mul _ yn hg]
    exact le.trans (le_add_of_nonneg_left (width_nn _ yn))
  have a := D.start_small z r v (Table.pure h r 1) nz (mul_ne_zero yn hg) hf lt
  rw [zy,meter,D.left_scal _ _ _ (D.inv_block _ _ _ _ p (.inr hg)) yn] at a
  exact a

theorem grow (t : Transverse (D.axis true) (D.axis false)) {m : ℕ}
    (p : D.Reversible u) (h : (D.table k).Good u) (q : (D.table k).Peak u r m) :
    (D.table k).Thin u ∨ D.meter u (!r) < D.meter u r := by
  induction m generalizing u r with
  | zero =>
    refine .inl ⟨0,fun j hj => ?_⟩
    have := q.2 j hj
    omega
  | succ m ih =>
    obtain ⟨f,g,hg,hz,qz⟩ := Table.step (D.table k) h q
    let z := (D.table k).remove r f g u
    have pz : D.Reversible z := D.inv_block u r _ _ p (.inr (neg_ne_zero.mpr hg))
    have hd := ((D.axis r).bound f hg).1
    have e (b : Bool) : D.meter ((D.table k).block r f g * z) b = D.meter u b := by
      unfold z
      rw [Table.rebuild,meter,meter]
      exact congrArg _ (D.left_scal u b _ p hd)
    obtain ⟨same,bound⟩ := D.one_step z r (f:=f) pz hg
    rw [e] at same bound
    rcases ih z (!r) pz hz qz with sm|lt
    · by_cases h0 : f = 0
      · left
        apply Table.liftThin (show ((D.table k).axis r).delta f g ≠ 0 from hd)
        rw [← Table.rebuild (D.table k) u r f g,h0]
        unfold z at sm
        rw [h0] at sm
        exact Table.pure sm r g
      have a := D.start z r pz sm hz.ne h0 hg
      rw [e] at a
      right
      rw [same,meter,D.single_cut z _ sm hz.ne,zeroWidth]
      exact a
    right
    rw [Bool.not_not] at lt
    have cross : (D.axis r).φ (D.axis (!r)).y ≠ 0 := by
      cases r
      · exact t.right
      · exact t.left
    have c : D.meter z (!r) ≤ w (D.axis r).φ (cut (D.turns k) z (!r)) :=
      reflect_bound (D.turns k) z (!r) _ (D.matched _) _ cross (D.bounded _ pz)
    have a := (D.axis r).bound f hg
    have b := a.2
    rw [(D.axis r).off_width hg] at b
    omega

theorem no_mixed (t : Transverse (D.axis true) (D.axis false)) (p : IsUnit u) :
    (D.table k).Thin u := by
  have h : (D.table k).Good u := by
    obtain ⟨x,rfl⟩ := p
    exact ⟨↑x⁻¹,1,one_ne_zero,by rw [Table.scalar_one,Units.inv_mul]⟩
  obtain ⟨q,m,z⟩ := Table.peak (D.table k) h.ne
  obtain ⟨v,e⟩ := D.inv_unit u q p
  rcases D.grow u q t v h z with sm|lt
  · exact sm
  rw [meter,meter,e,(D.inv_unit u (!q) p).2,zeroWidth,zeroWidth] at lt
  exact (lt_irrefl _ lt).elim

theorem only_trivial (t : Transverse (D.axis true) (D.axis false))
    {x y : MonoidAlgebra k G} (h : x*y = 1) (h' : y*x = 1) :
    ∃ g c, x = single g c :=
  trivial (D.lifts k) (D.no_mixed x t ⟨⟨x,y,h,h'⟩,rfl⟩) h

end Cuts.Coordinates
