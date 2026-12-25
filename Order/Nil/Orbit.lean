module

public import Order.Nil.Glide

@[expose] public section
noncomputable section

namespace Nil.Glide
open Inversion MonoidAlgebra
variable {G : Type*} [Group G] (d : Glide G)

def Moves (v w : G) := Function.Injective (fun n : ℕ => (w * v ^ n)⁻¹ * v ^ n)

/-- A direction on which the six nonstationary words have infinite orbits. -/
structure Direction (v : G) : Prop where
  cy : Commute v d.y
  cz : Commute v (d.c * d.c)
  flip : SemiconjBy (d.b * (d.c * d.c)) v v⁻¹
  b : Moves v d.b
  ycbc : Moves v (d.y * d.c * d.b * d.c)
  yc : Moves v (d.y * d.c)
  bc : Moves v (d.b * d.c)
  c : Moves v d.c
  ycb : Moves v (d.y * d.c * d.b)

variable (R : Type*) [Ring R]
local notation "A" => MonoidAlgebra R G
local notation "ι" => of R G
local notation "B" => ι d.b
local notation "C" => ι d.c
local notation "Y" => ι d.y
local notation "V" => ι d.y⁻¹
local notation "Z" => ι (d.c * d.c)
local notation "W" => ι (d.c * d.c)⁻¹
local notation "T" => ι (d.y ^ d.p)
local notation "I" => ι (d.y ^ d.p)⁻¹

theorem rare {v w : G} (m : Moves v w) (a : G) (x : A) :
    {n : ℕ | (ι w * ι (v ^ n) * x).coeff (v ^ n * a) ≠ 0}.Finite := by
  let f := fun n : ℕ => ((w * v ^ n)⁻¹ * v ^ n) * a
  have i : Function.Injective f := fun _ _ e => m (mul_right_cancel e)
  apply (x.coeff.support.finite_toSet.preimage i.injOn).subset
  intro n h
  change f n ∈ x.coeff.support
  apply Finsupp.mem_support_iff.mpr
  change (ι w * ι (v ^ n) * x).coeff (v ^ n * a) ≠ 0 at h
  rw [← map_mul, show v ^ n * a = w * v ^ n * f n by unfold f; group,
    of_apply, coeff_single_mul_mul, one_mul] at h
  exact h

theorem isolate {v : G} (m : d.Direction v) (x z : A)
    (h : ∀ n : ℕ, d.evenPart R * ι (v ^ n) * x + d.oddPart R * ι (v ^ n) * z = 0) :
    x = 0 := by
  have reg : IsLeftRegular (1 + Z) := by
    have t := (diffReg R (d.longZ.pow (show 0<2 by decide))).left
    rw [map_pow, show (1 : A) - Z ^ 2 = (1 - Z) * (1 + Z) by noncomm_ring] at t
    exact t.of_mul
  apply reg.mul_left_eq_zero_iff.mp
  ext a
  have q := (((((rare R m.b a x).union (rare R m.ycbc a x)).union
    (rare R m.yc a z)).union (rare R m.bc a z)).union (rare R m.c a z)).union (rare R m.ycb a z)
  obtain ⟨n, hn⟩ := q.exists_notMem
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hn
  have e := h n
  have en : d.evenPart R = (1 + Z) - B - Y * C * B * C := by unfold evenPart; abel
  have eq : (1 + Z) * ι (v ^ n) * x = ι (v ^ n) * ((1 + Z) * x) := by
    rw [((Commute.one_left _).add_left ((m.cz.symm.pow_right n).map ι)).eq, mul_assoc]
  rw [en, oddPart, sub_mul, sub_mul, sub_mul, sub_mul, eq] at e
  simp only [add_mul, sub_mul, ← map_mul ι d.y d.c, ← map_mul ι (d.y * d.c) d.b,
    ← map_mul ι (d.y * d.c * d.b) d.c, ← map_mul ι d.b d.c] at e
  have p := congrArg (fun t : A => t.coeff (v ^ n * a)) e
  simp only [coeff_add, coeff_sub, Finsupp.add_apply, Finsupp.sub_apply, h1, h2, h3, h4, h5, h6,
    sub_zero, add_zero, coeff_zero, Finsupp.zero_apply] at p
  rw [of_apply, coeff_single_mul_mul, one_mul] at p
  simpa only [add_mul, coeff_zero, Finsupp.zero_apply] using p

theorem ks : Split T I (d.k R) := by
  obtain ⟨e, o, e', o'⟩ := d.parity R
  exact ⟨_, _, d.parts R, e, e', o, o'⟩

theorem ls : Split T I (d.l R) := by
  have s := Split.one T I
  have y := even (Commute.refl Y) (d.yvC R)
  have v : Split T I I := even ((Commute.refl (d.y ^ d.p)).inv_left.map ι) (.refl _)
  have t : Split T I T := even (.refl _) ((Commute.refl (d.y ^ d.p)).inv_right.map ι)
  have c : Split T I C := by
    rw [← inv_pow, map_pow, map_pow]; exact (odd (d.yc R) (d.vc R)).scale _
  have b : Split T I B := by
    rw [← inv_pow, map_pow, map_pow]; exact (even (d.byC R) (d.bvC R)).scale _
  have a : Split T I Y := by rw [← inv_pow, map_pow, map_pow]; exact y.scale _
  have w : Split T I W := by
    have g : Commute (d.c * d.c) (d.y ^ d.p) := by
      have q := show SemiconjBy d.c d.y d.y⁻¹ from d.flip
      have u := q.inv_right
      rw [inv_inv] at u
      exact (show Commute _ _ from u.mul_left q).pow_right _
    exact even (g.inv_left.map _) (g.inv_left.inv_right.map _)
  have u : Split T I (d.U R) := v.mul (a.geom _)
  exact (u.mul (s.sub t)).add ((((s.sub c).mul u).mul (b.sub (t.mul w))).mul (s.sub (a.mul c)))

theorem longT : InfinitePowers (d.y ^ d.p) := d.longY.pow d.pos

theorem nreg : IsRightRegular (d.N R) := by
  have eq : d.N R = -((1 - T) * (1 - I)) := by
    have ti : T * I = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    unfold N; noncomm_ring [ti]
  rw [eq]
  have j : IsRightRegular (1 - I) := by
    have w : InfinitePowers (d.y ^ d.p)⁻¹ := by
      intro i j h
      simp only [inv_pow] at h
      exact d.longT (inv_injective h)
    exact (diffReg R w).right
  intro a b h
  apply ((diffReg R d.longT).right.mul j)
  simpa only [mul_neg, neg_inj] using h

def beta : A := (1 + I) * (B * Z)

theorem betaReg : IsLeftRegular (d.beta R) := by
  have j : InfinitePowers (d.y ^ d.p)⁻¹ := by
    intro i j h
    simp only [inv_pow] at h
    exact d.longT (inv_injective h)
  have q := (diffReg R (j.pow (show 0 < 2 by decide))).left
  rw [map_pow, show (1 : A) - I ^ 2 = (1 - I) * (1 + I) by noncomm_ring] at q
  exact q.of_mul.mul ((monoReg R d.b).left.mul (monoReg R (d.c * d.c)).left)

theorem bT : Commute (B * Z) T := by rw [map_pow]; exact ((d.byC R).mul_left (d.zy R)).pow_right _
theorem bI : Commute (B * Z) I := by
  rw [← inv_pow, map_pow]; exact ((d.bvC R).mul_left (d.zv R)).pow_right _
theorem betaT : Commute (d.beta R) T :=
  ((Commute.one_left _).add_left ((Commute.refl (d.y ^ d.p)).inv_left.map ι)).mul_left (d.bT R)

theorem moving [Nontrivial R] {v : G} (m : d.Direction v) :
    ∃ n : ℕ, ¬ Commute (d.k R * (ι (v ^ n) * d.beta R) * d.l R) T := by
  by_contra! no
  obtain ⟨e, o, he, ho⟩ := d.parity R
  obtain ⟨a, b, fac, ca, _, sb, _⟩ := d.ls R
  have bb : b = 0 := by
    apply (d.betaReg R).mul_left_eq_zero_iff.mp
    apply d.isolate R m _ (d.beta R * a)
    intro n
    have q := no n
    have vn : Commute (ι (v ^ n)) T := ((m.cy.pow_left n).pow_right _).map _
    have vi : Commute (ι (v ^ n)) I := ((m.cy.pow_left n).pow_right _).inv_right.map _
    have mi : Commute (d.beta R) I :=
      ((Commute.one_left _).add_left (.refl _)).mul_left (d.bI R)
    have u := vn.mul_left (d.betaT R)
    have w := vi.mul_left mi
    have e1 := ((e.mul_left u).mul_left ca).add_left ((ho.mul_left w).mul_left sb)
    have o1 := ((show SemiconjBy _ I I from he).mul_left w |>.mul_left sb)
    have o2 := (o.mul_left u).mul_left ca
    rw [d.parts R, fac, add_mul, add_mul, mul_add, mul_add] at q
    have p := q.sub_left e1
    rw [show ∀ a b c d : A, a + b + (c + d) - (a + d) = b + c by intros; abel] at p
    have r := split_unique (gapReg R d.longT) p (o1.add_left o2) rfl
    simpa only [mul_assoc] using r
  have lc : Commute (d.l R) T := by rw [fac, bb, add_zero]; exact ca
  have lr := d.nreg R
  rw [← d.lk R] at lr
  have kc : Commute (d.k R) T := commute_cancel lr.of_mul lc (by
    rw [d.kl R, N]
    exact (((Commute.refl _).add_left ((Commute.refl (d.y ^ d.p)).inv_left.map ι))).sub_left
      ((Commute.one_left _).add_left (.one_left _)))
  rw [d.parts R] at kc
  have oc : Commute (d.oddPart R) T := by simpa only [add_sub_cancel_left] using kc.sub_left e
  exact d.oddNZ R (split_unique (gapReg R d.longT) oc o rfl)

end Nil.Glide
end
