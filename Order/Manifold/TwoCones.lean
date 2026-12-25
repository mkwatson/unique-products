module

public import Order.Manifold.Crosscap

/-! The two cone relations yield inverse nonmonomial units in characteristic two. -/

@[expose] public section

namespace Geo
open MonoidAlgebra Inversion
noncomputable section
variable {G : Type*} [Group G]

structure TwoCones (G : Type*) [Group G] where
  x : G
  c : G
  T : G
  P : ℕ
  Q : ℕ
  first : x ^ P = T
  second : (x * (c * c)) ^ Q = T
  flip : c * T = T⁻¹ * c
  longC : InfinitePowers c
  longT : InfinitePowers T
  noncomm : x * (c * c) ≠ (c * c) * x

namespace TwoCones
variable (d : TwoCones G) (R : Type*) [Ring R]
local notation "ι" => of R G
local notation "A" => MonoidAlgebra R G
local notation "C" => ι d.c
local notation "X" => ι d.x
local notation "T" => ι d.T
local notation "V" => ι d.T⁻¹

def delta := (1 - V) * (1 - T)
def comp (s : G) (n : ℕ) : A := (1 - V) * ∑ i ∈ Finset.range n, (ι s) ^ i
def M := d.comp R d.x d.P
def L := d.comp R (d.x * (d.c * d.c)) d.Q

theorem xt : Commute d.x d.T := by rw [← d.first]; exact (Commute.refl _).pow_right _
theorem tv : Commute T V := ((Commute.refl d.T).inv_right).map _
theorem delta_eq : d.delta R = (1 + 1) - (T + V) := by
  unfold delta
  rw [sub_mul, one_mul, mul_sub, mul_one, ← map_mul, inv_mul_cancel, map_one]
  abel

theorem dc : Commute (d.delta R) C := by
  have h := (show SemiconjBy d.c d.T d.T⁻¹ from d.flip)
  have i := h.inv_right
  rw [inv_inv] at i
  rw [d.delta_eq]
  exact ((Commute.one_left _).add_left (.one_left _)).sub_left
    (odd (h.map _) (i.map _)).symmPoly.symm

theorem geom {s : G} {n : ℕ} (e : s ^ n = d.T) :
    d.comp R s n * (1 - ι s) = d.delta R ∧ (1 - ι s) * d.comp R s n = d.delta R ∧
    Commute (d.delta R) (d.comp R s n) ∧ Commute (d.comp R s n) T := by
  have ct : Commute s d.T := by rw [← e]; exact (Commute.refl _).pow_right _
  have st := ct.map (of R G)
  have sv := ct.inv_right.map (of R G)
  have sm : Commute (ι s) (d.comp R s n) :=
    ((Commute.one_right _).sub_right sv).mul_right
      (Commute.sum_right _ _ _ fun i _ => (Commute.refl _).pow_right i)
  have mt : Commute T (d.comp R s n) :=
    ((Commute.one_right _).sub_right (d.tv R)).mul_right
      (Commute.sum_right _ _ _ fun i _ => st.symm.pow_right i)
  have mv : Commute V (d.comp R s n) :=
    ((Commute.one_right _).sub_right (Commute.refl _)).mul_right
      (Commute.sum_right _ _ _ fun i _ => sv.symm.pow_right i)
  have q : d.comp R s n * (1 - ι s) = d.delta R := by
    unfold comp delta
    rw [mul_assoc, geom_sum_mul_neg, ← map_pow, e]
  exact ⟨q, ((Commute.one_left _).sub_left sm).eq.trans q,
    ((Commute.one_left _).sub_left mv).mul_left ((Commute.one_left _).sub_left mt), mt.symm⟩

theorem factors : Factors C X (d.M R) (d.L R) (d.delta R) (d.delta R) := by
  obtain ⟨a, b, f, _⟩ := d.geom R d.first
  obtain ⟨c, e, g, _⟩ := d.geom R d.second
  rw [map_mul, map_mul] at c e
  exact ⟨a, b, c, e, d.dc R, d.dc R, f, g, Commute.refl _⟩

theorem product :
    Factors.K C X (d.M R) (d.delta R) * Factors.J C X (d.L R) (d.delta R) =
      d.delta R * d.delta R ∧
    Factors.J C X (d.L R) (d.delta R) * Factors.K C X (d.M R) (d.delta R) =
      d.delta R * d.delta R :=
  ⟨(d.factors R).prod (diffReg R d.longC).right, (d.factors R).back (diffReg R d.longC).right⟩

variable [Nontrivial R]
theorem oddTest : ¬ Commute X C := by
  intro h
  have e := h.eq
  rw [← map_mul, ← map_mul] at e
  have k : Commute d.x d.c := of_injective e
  exact d.noncomm (k.mul_right k)

theorem evenTest : C * (1 - X) * C * X ≠ 1 - X := by
  have xn : d.x ≠ 1 := by intro h; apply d.noncomm; simp [h]
  have zn : d.c * d.c * d.x ≠ d.x := fun h =>
    d.noncomm (by rw [mul_right_cancel (h.trans (one_mul _).symm)]; simp)
  have z' : d.c * d.x * d.c * d.x ≠ d.x := by
    intro h
    have g := mul_right_cancel (h.trans (one_mul _).symm)
    have q : d.x = (d.c * d.c)⁻¹ := by
      calc
        _ = d.c⁻¹ * (d.c * d.x * d.c) * d.c⁻¹ := by group
        _ = _ := by rw [g]; group
    apply d.noncomm; rw [q, inv_mul_cancel, mul_inv_cancel]
  intro h
  rw [mul_sub, mul_one, sub_mul, sub_mul] at h
  simp only [← map_mul] at h
  have q := congrArg (fun w : A => w.coeff d.x) h
  simp [of_apply, one_def, zn, z', xn] at q

theorem applyGap (n : ℕ) (hn : 0 < n) (H : A)
    (e : H * (d.delta R * d.delta R) = ι (d.T ^ n) - ι (d.T ^ n)⁻¹)
    (e' : (d.delta R * d.delta R) * H = ι (d.T ^ n) - ι (d.T ^ n)⁻¹) :
    TraceUnit R (d.T ^ n) := by
  have i := (show SemiconjBy d.c d.T d.T⁻¹ from d.flip).pow_right n
  rw [inv_pow] at i
  refine crosscap (d.longT.pow hn) d.longC i (d.factors R) ?_ ?_
    (d.oddTest R) (d.evenTest R) e e'
  · rw [map_pow]; exact (d.xt.map _).pow_right _
  rw [map_pow]; exact (d.geom R d.first).2.2.2.pow_right _

theorem binary [CharP R 2] : TraceUnit R (d.T ^ 2) := by
  let : CharP A 2 := ⟨fun n => by
    rw [← map_natCast (singleOneRingHom : R →+* A)]
    change single (1 : G) (n : R) = 0 ↔ 2 ∣ n
    rw [single_eq_zero, CharP.cast_eq_zero_iff R 2]⟩
  have e : d.delta R * d.delta R = ι (d.T ^ 2) - ι (d.T ^ 2)⁻¹ := by
    rw [d.delta_eq, CharTwo.add_self_eq_zero, zero_sub, neg_mul_neg,
      ← pow_two, add_pow_char_of_commute 2 (d.tv R), ← inv_pow, map_pow, map_pow,
      sub_eq_add_neg, CharTwo.neg_eq]
  exact d.applyGap R 2 (by decide) 1 (by rw [one_mul, e]) (by rw [mul_one, e])

end TwoCones
end

end Geo
