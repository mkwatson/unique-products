module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Group

/-! No unique product in a square. A small shell, with a collision at
the middle of every product, allows arbitrary fillings of its interior. -/

@[expose] public section

namespace Shell
variable {G : Type*} [Group G]

def Repeated (A : Finset G) :=
  ∀ a ∈ A, ∀ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, c ≠ a ∧ c * d = a * b

def Packet (A T : Finset G) (p g : G) :=
  ∃ a ∈ A, ∃ t ∈ T, ∃ b ∈ A, g = a * p⁻¹ * t * p⁻¹ * b

theorem square {A T R : Finset G} {p : G} (bad : Repeated A)
    (spec : ∀ x, x ∈ R ↔ Packet A T p x) : Repeated R := by
  intro x hx y hy
  obtain ⟨a, ha, t, ht, b, hb, rfl⟩ := (spec x).mp hx
  obtain ⟨c, hc, u, hu, d, hd, rfl⟩ := (spec y).mp hy
  obtain ⟨i, hi, j, hj, ne, e⟩ := bad b hb c hc
  refine ⟨a * p⁻¹ * t * p⁻¹ * i, (spec _).mpr ⟨a, ha, t, ht, i, hi, rfl⟩,
    j * p⁻¹ * u * p⁻¹ * d, (spec _).mpr ⟨j, hj, u, hu, d, hd, rfl⟩,
      fun h => ne (mul_left_cancel h), ?_⟩
  simp only [mul_assoc]
  rw [← mul_assoc i j, e, mul_assoc]

theorem fill [DecidableEq G] {A T R I : Finset G} {p : G} {n : ℕ}
    (bad : Repeated A) (hp : p ∈ A) (spec : ∀ x, x ∈ R ↔ Packet A T p x)
    (lo : R.card ≤ n) (hi : n ≤ I.card)
    (cover : ∀ x ∈ R ∪ I, ∀ y ∈ R ∪ I, x ∈ I ∨ y ∈ I →
        ∃ a ∈ T, ∃ b ∈ T, x * y = a * b) :
    ∃ B : Finset G, R ⊆ B ∧ B ⊆ R ∪ I ∧ B.card = n ∧ Repeated B := by
  have sub : T ⊆ R := by
    intro t ht
    exact (spec _).mpr ⟨p, hp, t, ht, p, hp, by group⟩
  obtain ⟨B, hR, hB, sz⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_union_left (s₁ := R) (s₂ := I)) lo
    (hi.trans (Finset.card_le_card Finset.subset_union_right))
  refine ⟨B, hR, hB, sz, ?_⟩
  intro x hx y hy
  have prod : ∃ a ∈ R, ∃ b ∈ R, x * y = a * b := by
    by_cases hi' : x ∈ I ∨ y ∈ I
    · obtain ⟨a, ha, b, hb, e⟩ := cover _ (hB hx) _ (hB hy) hi'
      exact ⟨a, sub ha, b, sub hb, e⟩
    push Not at hi'
    exact ⟨x, (Finset.mem_union.mp (hB hx)).resolve_right hi'.1,
      y, (Finset.mem_union.mp (hB hy)).resolve_right hi'.2, rfl⟩
  obtain ⟨a, ha, b, hb, e⟩ := prod
  obtain ⟨i, hi', j, hj, ne, h⟩ := square bad spec a ha b hb
  by_cases hax : a = x
  · exact ⟨i, hR hi', j, hR hj, hax ▸ ne, h.trans e.symm⟩
  · exact ⟨a, hR ha, b, hR hb, hax, e.symm⟩

/-- Work in doubled translation coordinates. The first vector is integral
in undoubled coordinates, so the second inherits the required coset. -/
theorem cut (k x y z : ℤ) (hk : 1 ≤ k)
    (hx : -4 * k ≤ x ∧ x ≤ 4 * k) (hy : -4 * k ≤ y ∧ y ≤ 4 * k)
    (hz : -4 * k ≤ z ∧ z ≤ 4 * k) :
    ∃ a b c : ℤ, a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 0 ∧
      (a = 2 * k ∨ a = -2 * k) ∧ -2 * k - 1 ≤ b ∧ b ≤ 2 * k + 1 ∧ -2 * k ≤ c ∧ c ≤ 2 * k ∧
      -2 * k ≤ x - a ∧ x - a ≤ 2 * k ∧
      (2 * k - 1 ≤ y - b ∧ y - b ≤ 2 * k + 1 ∨ -2 * k - 1 ≤ y - b ∧ y - b ≤ -2 * k + 1) ∧
      -2 * k ≤ z - c ∧ z - c ≤ 2 * k := by
  refine ⟨if x ≥ 0 then 2 * k else -2 * k,
    if y ≥ 0 then y - y % 2 - 2 * k else y - y % 2 + 2 * k, if z ≥ 0 then 2 * k else -2 * k, ?_⟩
  split_ifs <;> omega

/-- Coordinates are twice the translation part. Left multiplication by
a pure integral translation shifts the three coordinates independently. -/
structure Coordinates (G : Type*) [Group G] where
  x : G → ℤ
  y : G → ℤ
  z : G → ℤ
  tr : ∀ g a b c, a % 2 = 0 → b % 2 = 0 → c % 2 = 0 →
    ∃ u, x u = a ∧ y u = b ∧ z u = c ∧
      x (u⁻¹ * g) = x g - a ∧ y (u⁻¹ * g) = y g - b ∧ z (u⁻¹ * g) = z g - c

def Coordinates.d (f : Coordinates G) (g : G) : ℤ :=
  max |f.x g| (max |f.y g| |f.z g|)

variable [DecidableEq G]
/-- A quantitative result given the three coarse volume bounds and
the small witness. No hypotheses on possible sizes of large witnesses. -/
theorem radius (f : Coordinates G) (tri : ∀ g h, f.d (g * h) ≤ f.d g + f.d h)
    (sym : ∀ g, f.d g⁻¹ = f.d g)
    (A : Finset G) (bad : Repeated A) (p : G) (hp : p ∈ A)
    (seed : ∀ x ∈ A, f.d x ≤ 3)
    (k n : ℕ) (big : 1441 ≤ k) (lo : k ^ 3 ≤ n) (hi : n < (k + 1) ^ 3)
    (I T E : Finset G)
    (central : ∀ g ∈ I, f.d g ≤ (k : ℤ))
    (thick : ∀ g, g ∈ T ↔ 2 * (k : ℤ) - 2 ≤ f.d g ∧ f.d g ≤ 2 * k + 2)
    (outer : ∀ g, g ∈ E ↔ 2 * (k : ℤ) - 14 ≤ f.d g ∧ f.d g ≤ 2 * k + 14)
    (vol : (k + 1) ^ 3 ≤ I.card) (area : E.card ≤ 1440 * k ^ 2 + 27000) :
    ∃ B : Finset G, B.card = n ∧ Repeated B ∧ ∀ x ∈ B, f.d x ≤ 2 * (k : ℤ) + 14 := by
  classical
  let R := E.filter (Packet A T p)
  have spec (g) : g ∈ R ↔ Packet A T p g := by
    refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_, h⟩⟩
    obtain ⟨a, ha, t, ht, b, hb, rfl⟩ := h
    obtain ⟨l, u⟩ := (thick _).mp ht
    have r : t = (a * p⁻¹)⁻¹ * (a * p⁻¹ * t * p⁻¹ * b) * (p⁻¹ * b)⁻¹ := by group
    have low := tri ((a * p⁻¹)⁻¹ * (a * p⁻¹ * t * p⁻¹ * b)) (p⁻¹ * b)⁻¹
    rw [← r, sym] at low
    have L := tri (a * p⁻¹)⁻¹ (a * p⁻¹ * t * p⁻¹ * b)
    rw [sym] at L
    apply (outer _).mpr
    have := sym p
    constructor <;> linarith [tri a p⁻¹, tri p⁻¹ b, tri (a * p⁻¹) t,
      tri (a * p⁻¹ * t) p⁻¹, tri (a * p⁻¹ * t * p⁻¹) b, seed a ha, seed b hb, seed p hp]
  have le : R.card ≤ n := by
    apply (Finset.card_le_card (Finset.filter_subset _ _)).trans
    apply area.trans
    apply le_trans _ lo
    have h1 : 1441 ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left big _
    have h2 := Nat.mul_le_mul_right (k ^ 2) big
    nlinarith
  have range' (g) (h : g ∈ R ∪ I) : f.d g ≤ 2 * (k : ℤ) + 14 := by
    rcases Finset.mem_union.mp h with he|he
    · exact ((outer _).mp (Finset.mem_filter.mp he).1).2
    · have := central g he
      omega
  suffices C : ∀ x ∈ R ∪ I, ∀ y ∈ R ∪ I, x ∈ I ∨ y ∈ I →
      ∃ a ∈ T, ∃ b ∈ T, x * y = a * b by
    obtain ⟨B, _, sub, sz, ok⟩ := fill bad hp spec le (hi.le.trans vol) C
    exact ⟨B, sz, ok, fun g h => range' _ (sub h)⟩
  intro x hx y hy h
  have size : f.d (x * y) ≤ 4 * (k : ℤ) := by
    apply (tri _ _).trans
    rcases h with h|h
    · have := central _ h
      have := range' _ hy
      omega
    · have := central _ h
      have := range' _ hx
      omega
  simp only [Coordinates.d, max_le_iff, abs_le] at size
  obtain ⟨a, b, c, ha, hb, hc, lower, b1, b2, c1, c2, x1, x2, lower', z1, z2⟩ :=
    cut k _ _ _ (by omega) size.1 size.2.1 size.2.2
  obtain ⟨u, hu, hv, hw, i, j, l⟩ := f.tr (x * y) a b c ha hb hc
  refine ⟨u, (thick u).mpr ?_, u⁻¹ * (x * y), (thick _).mpr ?_, by group⟩
  · simp only [Coordinates.d, hu, hv, hw, max_le_iff, le_max_iff, abs_le, le_abs]
    omega
  · simp only [Coordinates.d, i, j, l, max_le_iff, le_max_iff, abs_le, le_abs]
    omega

end Shell
