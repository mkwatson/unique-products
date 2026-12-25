module

public import Order.Sol.Energy

/-! The linear part on a bounded height interval takes finitely many values. -/

@[expose] public section
noncomputable section

namespace Retreat
open scoped Pointwise
variable {G : Type*} [Group G]

structure Frame where
  swap : Bool
  p : ℝ
  q : ℝ
  r : ℝ
  np : p ≠ 0
  nq : q ≠ 0
  nr : r ≠ 0

namespace Frame
variable (f : Frame)

def a (D : Coord G) (g : G) := f.p * (if f.swap then D.y g else D.x g)
def b (D : Coord G) (g : G) := f.q * (if f.swap then D.x g else D.y g)
def d (D : Coord G) (g : G) := f.r * D.z g
def scale := min |f.p| (min |f.q| |f.r|)

theorem positive : 0 < f.scale :=
  lt_min (abs_pos.mpr f.np) (lt_min (abs_pos.mpr f.nq) (abs_pos.mpr f.nr))

theorem gain {m : ℝ} (mf : m ≤ f.scale) (u v w : ℝ) :
    m * length₁ u v w ≤ length₁ (u * f.p) (v * f.q) (w * f.r) := by
  obtain ⟨hp, h⟩ := le_min_iff.mp mf
  obtain ⟨hq, hr⟩ := le_min_iff.mp h
  simp only [length₁, abs_mul]
  linarith [mul_le_mul_of_nonneg_left hp (abs_nonneg u),
    mul_le_mul_of_nonneg_left hq (abs_nonneg v), mul_le_mul_of_nonneg_left hr (abs_nonneg w)]

theorem pull {D : Coord G} {S F : Set G} (all : D.Both S F)
    {m : ℝ} (mf : m ≤ f.scale) (t u v w : ℝ) (live : D.live ∨ w = 0) :
    Can S (fun g => g ∈ F ∧ t * D.t g ≤ 0 ∧
      u * f.a D g + v * f.b D g + w * f.d D g ≤ -(m * length₁ u v w)) := by
  have ok : D.live ∨ w * f.r = 0 := live.imp_right fun e => by rw [e, zero_mul]
  have gain := f.gain mf u v w
  by_cases sw : f.swap = true
  · apply (all t (v * f.q) (u * f.p) (w * f.r) ok).weaken
    rintro g ⟨hg, st, dn⟩
    refine ⟨hg, st, ?_⟩
    simp [a, b, d, sw]
    unfold Coord.Down at dn
    unfold length₁ at gain ⊢
    linarith
  · apply (all t (u * f.p) (v * f.q) (w * f.r) ok).weaken
    rintro g ⟨hg, st, dn⟩
    refine ⟨hg, st, ?_⟩
    simp [a, b, d, sw]
    unfold Coord.Down at dn
    unfold length₁ at gain ⊢
    linarith

omit [Group G] in
theorem bounds (D : Coord G) {W : Set Frame} {F : Set G} (fw : W.Finite) (ff : F.Finite) :
    ∃ m K : ℝ, 0 < m ∧ 0 < K ∧ ∀ f ∈ W, m ≤ f.scale ∧
      ∀ g ∈ F, (f.a D g) ^ 2 + (f.b D g) ^ 2 + (f.d D g) ^ 2 ≤ K := by
  classical
  obtain ⟨k, hk⟩ := ((fw.prod ff).image fun (p : Frame × G) =>
    (p.1.a D p.2) ^ 2 + (p.1.b D p.2) ^ 2 + (p.1.d D p.2) ^ 2).exists_le
  let A := insert 1 (scale '' W)
  have fa : A.Finite := (fw.image scale).insert _
  obtain ⟨m, hm, le⟩ := fa.toFinset.exists_min_image id
    ⟨1, fa.mem_toFinset.mpr (Set.mem_insert _ _)⟩
  have mp : 0 < m := by
    rcases fa.mem_toFinset.mp hm with (h|⟨f, _, rfl⟩)
    · exact h.symm ▸ zero_lt_one
    · exact f.positive
  refine ⟨m, max 1 k, mp, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun f hf =>
    ⟨le _ (fa.mem_toFinset.mpr (.inr (Set.mem_image_of_mem scale hf))), fun g hg => ?_⟩⟩
  exact le_trans (hk _ ⟨(f, g), ⟨hf, hg⟩, rfl⟩) (le_max_right _ _)
end Frame

namespace Coord
variable (D : Coord G)

def Law (s : Bool) (f : Frame) (c : ℝ) (b : G) : Prop :=
  ∀ g, D.t (g * b) = D.t b + sgn s * D.t g ∧
    D.x (g * b) = D.x b + f.a D g ∧ D.y (g * b) = D.y b + f.b D g ∧
    D.z (g * b) = D.z b + (f.d D g + c * (D.x b * f.b D g - D.y b * f.a D g))

structure Geometry : Prop where
  origin : D.t 1 = 0 ∧ D.x 1 = 0 ∧ D.y 1 = 0 ∧ D.z 1 = 0
  proper : ∀ R, {b | |D.t b| ≤ R ∧ D.x b ^ 2 + D.y b ^ 2 ≤ R ∧ D.z b ^ 2 ≤ R}.Finite
  active : ∀ b, D.live ∨ D.z b = 0
  frames : ∀ T, ∃ W : Set Frame, W.Finite ∧
    ∀ b, |D.t b| ≤ T → ∃ f ∈ W, ∃ s c, c ^ 2 ≤ 1 ∧ D.Law s f c b

theorem bounded (geo : D.Geometry) (T e M : ℝ) (ep : 0 < e) :
    {b | |D.t b| ≤ T ∧ energy e (D.x b) (D.y b) (D.z b) ≤ M}.Finite := by
  apply (geo.proper (max T (max (M / e) (M / e ^ 2)))).subset
  rintro b ⟨tb, h⟩
  unfold energy at h
  refine ⟨tb.trans (le_max_left _ _), le_sup_of_le_right (le_sup_of_le_left ?_),
    le_sup_of_le_right (le_sup_of_le_right ?_)⟩
  · rw [le_div_iff₀ ep]
    linarith [sq_nonneg (e * D.z b)]
  · rw [le_div_iff₀ (by positivity : 0 < e ^ 2)]
    linarith [show 0 ≤ e * (D.x b ^ 2 + D.y b ^ 2) by positivity]

theorem height {t t' T : ℝ} (s : Bool) (p : |t| ≤ T) (q : |t'| ≤ T)
    (h : t * sgn s * t' ≤ 0) : |t + sgn s * t'| ≤ T := by
  have a := signAbs s t'
  have := abs_le.mp (show |sgn s * t'| ≤ T by linarith)
  rw [mul_assoc] at h
  have pp := abs_le.mp p
  rw [abs_le]
  rcases le_total 0 t with pos|neg
  · rcases le_total (sgn s * t') 0 with n|u
    · constructor <;> linarith
    rcases pos.eq_or_lt with rfl|tp
    · constructor <;> linarith
    have z := nonpos_of_mul_nonpos_right h tp
    constructor <;> linarith
  · rcases le_total 0 (sgn s * t') with u|n
    · constructor <;> linarith
    rcases n.eq_or_lt with eq|tn
    · constructor <;> linarith
    have z : 0 ≤ t := by by_contra! lt; exact h.not_gt (mul_pos_of_neg_of_neg lt tn)
    constructor <;> linarith

theorem obstruction (geo : D.Geometry) {S F : Set G} (fs : S.Finite) (os : 1 ∈ S)
    (ff : F.Finite) (all : D.Both S F) : ¬UniqueProds G := by
  obtain ⟨t0, ht⟩ := (ff.image (fun g => |D.t g|)).exists_le
  let T := max 0 t0
  obtain ⟨W, fw, fr⟩ := geo.frames T
  obtain ⟨m, K, hm, hk, bd⟩ := Frame.bounds D fw ff
  obtain ⟨e, M, ep, mp, rule⟩ := trap m K hm hk
  apply finish fs os (D.bounded geo T e M ep)
  · obtain ⟨t, x, y, z⟩ := geo.origin
    exact ⟨1, by simp [t, T], by simpa [x, y, z, energy] using mp.le⟩
  rintro b ⟨tb, en⟩
  obtain ⟨f, hf, s, c, cs, law⟩ := fr b tb
  let w := e * D.z b
  have live : D.live ∨ w = 0 := (geo.active b).imp_right fun eq => by simp [w, eq]
  apply (f.pull all (bd f hf).1 (D.t b * sgn s) (D.x b - c * D.y b * w)
    (D.y b + c * D.x b * w) w live).weaken
  rintro g ⟨hg, sign, lin⟩
  obtain ⟨t, x, y, z⟩ := law g
  constructor
  · rw [t]
    exact height s tb ((ht _ (Set.mem_image_of_mem _ hg)).trans (le_max_right _ _)) sign
  · rw [x, y, z]
    exact rule _ _ _ _ _ _ _ cs en ((bd f hf).2 g hg) lin

/-- Both the abelian and Heisenberg fibres are allowed, as is a missing last axis. -/
theorem nonUP {A : Half G} (am : Small G) (geo : D.Geometry)
    (hi : D.EndData A) (lo : D.flip.EndData A) : ¬UniqueProds G := by
  intro up
  obtain ⟨S, F, fs, os, ff, all⟩ := D.both hi lo am up
  exact D.obstruction geo fs os ff all up
end Coord
end Retreat
