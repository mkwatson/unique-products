module

public import Order.Hyperbolic3.Statement

import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Shared Cayley–Hamilton and Unique-Product Helpers

This module collects the reusable algebraic machinery shared across the Weeks (`m003(-3,1)`) and
`m003(-4,3)` proofs:

* Generator words `Gen` and word evaluation `evalWordGroup` in an arbitrary group;
* Universal Cayley–Hamilton identities for norm-`1` elements in a quaternion algebra
  `QuaternionAlgebra K c 0 d`, together with injectivity of the `{1, a, b, ab}` basis;
* Abstract reductions from `NoUniqueProd` and finite indexed witness tables to `¬ UniqueProds`.
-/

@[expose] public section

namespace Collision.CraiLin.Proof

open Finset

/-! ### Generator words and evaluation -/

/-- Generator letters of the 2-generator free group on `{a, b}`. -/
inductive Gen
  /-- Generator `a`. -/
  | a
  /-- Inverse generator `a⁻¹`. -/
  | ai
  /-- Generator `b`. -/
  | b
  /-- Inverse generator `b⁻¹`. -/
  | bi
  deriving DecidableEq

/-- Evaluate a single generator letter in a group `G`. -/
def evalGen {G : Type*} [Group G] (a b : G) : Gen → G
  | .a => a
  | .ai => a⁻¹
  | .b => b
  | .bi => b⁻¹

/-- Evaluate a word `List Gen` in a group `G`. -/
def evalWordGroup {G : Type*} [Group G] (a b : G) (w : List Gen) : G :=
  w.foldl (fun acc g => acc * evalGen a b g) 1

lemma evalWordGroup_append {G : Type*} [Group G] (a b : G) (w₁ w₂ : List Gen) :
    evalWordGroup a b (w₁ ++ w₂) = evalWordGroup a b w₁ * evalWordGroup a b w₂ := by
  have hfold : ∀ (l : List Gen) (x y : G),
      l.foldl (fun acc g => acc * evalGen a b g) (x * y) =
        x * l.foldl (fun acc g => acc * evalGen a b g) y := by
    intro l
    induction l with
    | nil => intro x y; rfl
    | cons g gs ih =>
      intro x y
      simp only [List.foldl_cons, mul_assoc]
      exact ih x (y * evalGen a b g)
  unfold evalWordGroup
  rw [List.foldl_append]
  simpa only [mul_one] using hfold w₂ (w₁.foldl (fun acc g => acc * evalGen a b g) 1) 1

lemma evalWordGroup_mem_closure {G : Type*} [Group G] (a b : G) (w : List Gen) :
    evalWordGroup a b w ∈ Subgroup.closure ({a, b} : Set G) := by
  have ha : a ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (by simp)
  have hb : b ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (by simp)
  have hgen : ∀ g : Gen, evalGen a b g ∈ Subgroup.closure ({a, b} : Set G) := by
    intro g
    cases g with
    | a => exact ha
    | ai => exact Subgroup.inv_mem _ ha
    | b => exact hb
    | bi => exact Subgroup.inv_mem _ hb
  have hfold : ∀ (l : List Gen) (x : G),
      x ∈ Subgroup.closure ({a, b} : Set G) →
      l.foldl (fun acc g => acc * evalGen a b g) x ∈ Subgroup.closure ({a, b} : Set G) := by
    intro l
    induction l with
    | nil => intro x hx; exact hx
    | cons g gs ih =>
      intro x hx
      simp only [List.foldl_cons]
      exact ih _ (Subgroup.mul_mem _ hx (hgen g))
  exact hfold w 1 (Subgroup.one_mem _)

lemma evalWordGroup_map {G H : Type*} [Group G] [Group H] (φ : G →* H) (a b : G) (w : List Gen) :
    φ (evalWordGroup a b w) = evalWordGroup (φ a) (φ b) w := by
  have hgen : ∀ g : Gen, φ (evalGen a b g) = evalGen (φ a) (φ b) g := by
    intro g
    cases g <;> simp [evalGen]
  have hfold : ∀ (l : List Gen) (x : G),
      φ (l.foldl (fun acc g => acc * evalGen a b g) x) =
        l.foldl (fun acc g => acc * evalGen (φ a) (φ b) g) (φ x) := by
    intro l
    induction l with
    | nil => intro x; rfl
    | cons g gs ih =>
      intro x
      simp only [List.foldl_cons]
      rw [ih, map_mul, hgen]
  unfold evalWordGroup
  rw [hfold, map_one]

/-! ### Quaternion Cayley–Hamilton identities -/

section QuatCH

variable {K : Type*} [CommRing K] {c d : K}

/-- In `QuaternionAlgebra K c 0 d`, `q + star q = (2 * q.re) • 1`. -/
lemma quat_add_star (q : QuaternionAlgebra K c 0 d) :
    q + star q = (2 * q.re) • (1 : QuaternionAlgebra K c 0 d) := by
  ext
  · simp [two_mul]
  · simp
  · simp
  · simp

/-- Every norm-`1` quaternion satisfies `q * q = (2 * q.re) • q - 1`. -/
lemma quat_sq_eq {q : QuaternionAlgebra K c 0 d} (hq : q * star q = 1) :
    q * q = (2 * q.re) • q - 1 := by
  have h1 : q * (q + star q) = (2 * q.re) • q := by
    rw [quat_add_star, mul_smul_comm, mul_one]
  rw [mul_add, hq] at h1
  exact eq_sub_of_add_eq h1

/-- For a norm-`1` unit `u` in `QuaternionAlgebra K c 0 d`, `u⁻¹ = (2 * u.re) • 1 - u`. -/
lemma quat_inv_eq {u : (QuaternionAlgebra K c 0 d)ˣ} (hu : u.val * star u.val = 1) :
    (u⁻¹ : (QuaternionAlgebra K c 0 d)ˣ).val = (2 * u.val.re) • 1 - u.val := by
  have hstar : (u⁻¹ : (QuaternionAlgebra K c 0 d)ˣ).val = star u.val := by
    have hinv : (u⁻¹ : (QuaternionAlgebra K c 0 d)ˣ).val * u.val = 1 :=
      congrArg Units.val (inv_mul_cancel u)
    calc
      (u⁻¹ : (QuaternionAlgebra K c 0 d)ˣ).val
          = (u⁻¹ : (QuaternionAlgebra K c 0 d)ˣ).val * (u.val * star u.val) := by
            rw [hu, mul_one]
      _ = ((u⁻¹ : (QuaternionAlgebra K c 0 d)ˣ).val * u.val) * star u.val :=
            (mul_assoc _ _ _).symm
      _ = star u.val := by rw [hinv, one_mul]
  rw [hstar]
  have hadd := quat_add_star u.val
  exact eq_sub_of_add_eq' hadd

/-- The trace commutator relation
`b * a = (2 * (a * b).re - (2 * a.re) * (2 * b.re)) • 1 + (2 * b.re) • a + (2 * a.re) • b - a * b`
for any two norm-`1` quaternions `a, b`. -/
lemma quat_mul_rev {a b : QuaternionAlgebra K c 0 d} :
    b * a = (2 * (a * b).re - (2 * a.re) * (2 * b.re)) • (1 : QuaternionAlgebra K c 0 d) +
      (2 * b.re) • a + (2 * a.re) • b - a * b := by
  have hstar_a : star a = (2 * a.re) • (1 : QuaternionAlgebra K c 0 d) - a :=
    eq_sub_of_add_eq' (quat_add_star a)
  have hstar_b : star b = (2 * b.re) • (1 : QuaternionAlgebra K c 0 d) - b :=
    eq_sub_of_add_eq' (quat_add_star b)
  have hab : a * b + star b * star a = (2 * (a * b).re) • (1 : QuaternionAlgebra K c 0 d) := by
    rw [← star_mul]
    exact quat_add_star (a * b)
  rw [hstar_a, hstar_b] at hab
  have hexp :
      ((2 * b.re) • (1 : QuaternionAlgebra K c 0 d) - b) *
        ((2 * a.re) • (1 : QuaternionAlgebra K c 0 d) - a) =
      ((2 * a.re) * (2 * b.re)) • (1 : QuaternionAlgebra K c 0 d) -
        (2 * b.re) • a - (2 * a.re) • b + b * a := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub,
      smul_smul]
    rw [mul_comm (2 * a.re) (2 * b.re)]
    abel
  rw [hexp] at hab
  rw [sub_smul]
  have hba :
      b * a = (2 * (a * b).re) • (1 : QuaternionAlgebra K c 0 d) -
        ((2 * a.re) * (2 * b.re)) • (1 : QuaternionAlgebra K c 0 d) +
        (2 * b.re) • a + (2 * a.re) • b - a * b := by
    rw [← hab]
    abel
  exact hba

/-- For norm-`1` quaternions `a, b`, `a * b * a = -(2 * b.re) • 1 + (2 * (a * b).re) • a + b`. -/
lemma quat_ab_mul_a {a b : QuaternionAlgebra K c 0 d} (ha : a * star a = 1) :
    a * b * a = (-(2 * b.re)) • (1 : QuaternionAlgebra K c 0 d) +
      (2 * (a * b).re) • a + b := by
  have h1 : a * b * a = a * (b * a) := mul_assoc a b a
  rw [h1, quat_mul_rev (a := a) (b := b)]
  simp only [mul_sub, mul_add, mul_smul_comm, mul_one, ← mul_assoc, quat_sq_eq ha, sub_mul,
    smul_mul_assoc, one_mul]
  module

/-- For norm-`1` quaternions `a, b`, `a * b * b = -a + (2 * b.re) • (a * b)`. -/
lemma quat_ab_mul_b {a b : QuaternionAlgebra K c 0 d} (hb : b * star b = 1) :
    a * b * b = -a + (2 * b.re) • (a * b) := by
  rw [mul_assoc, quat_sq_eq hb, mul_sub, mul_smul_comm, mul_one]
  abel

/-- Over a domain `K`, if `a = ⟨a0, a1, 0, 0⟩` with `a1 ≠ 0` and `b = ⟨b0, b1, b2, 0⟩` with
`b2 ≠ 0`, then `{1, a, b, a * b}` is `K`-linearly independent in `QuaternionAlgebra K c 0 d`. -/
lemma quat_basis_injective {K : Type*} [CommRing K] [IsDomain K] {c d : K}
    {a0 a1 b0 b1 b2 : K} (ha1 : a1 ≠ 0) (hb2 : b2 ≠ 0)
    {k0 k1 k2 k3 : K}
    (h : k0 • (1 : QuaternionAlgebra K c 0 d) +
         k1 • (⟨a0, a1, 0, 0⟩ : QuaternionAlgebra K c 0 d) +
         k2 • (⟨b0, b1, b2, 0⟩ : QuaternionAlgebra K c 0 d) +
         k3 • ((⟨a0, a1, 0, 0⟩ : QuaternionAlgebra K c 0 d) * ⟨b0, b1, b2, 0⟩) = 0) :
    k0 = 0 ∧ k1 = 0 ∧ k2 = 0 ∧ k3 = 0 := by
  have hk3 : k3 = 0 := by
    have hK := congrArg QuaternionAlgebra.imK h
    simp only [QuaternionAlgebra.imK_add, QuaternionAlgebra.imK_smul, QuaternionAlgebra.imK_one,
      QuaternionAlgebra.imK_mul, QuaternionAlgebra.imK_zero, smul_eq_mul, mul_zero, zero_mul,
      add_zero, zero_add, sub_zero] at hK
    rcases mul_eq_zero.mp hK with h3 | hab
    · exact h3
    · exfalso
      rcases mul_eq_zero.mp hab with h1 | h2
      · exact ha1 h1
      · exact hb2 h2
  have hk2 : k2 = 0 := by
    have hJ := congrArg QuaternionAlgebra.imJ h
    simp only [hk3, zero_smul, add_zero, QuaternionAlgebra.imJ_add, QuaternionAlgebra.imJ_smul,
      QuaternionAlgebra.imJ_one, QuaternionAlgebra.imJ_zero, smul_eq_mul, mul_zero, zero_add] at hJ
    exact (mul_eq_zero.mp hJ).resolve_right hb2
  have hk1 : k1 = 0 := by
    have hI := congrArg QuaternionAlgebra.imI h
    simp only [hk3, hk2, zero_smul, add_zero, QuaternionAlgebra.imI_add, QuaternionAlgebra.imI_smul,
      QuaternionAlgebra.imI_one, QuaternionAlgebra.imI_zero, smul_eq_mul, mul_zero, zero_add] at hI
    exact (mul_eq_zero.mp hI).resolve_right ha1
  have hk0 : k0 = 0 := by
    have hR := congrArg QuaternionAlgebra.re h
    simp only [hk3, hk2, hk1, zero_smul, add_zero, QuaternionAlgebra.re_smul,
      QuaternionAlgebra.re_one, QuaternionAlgebra.re_zero, smul_eq_mul, mul_one] at hR
    exact hR
  exact ⟨hk0, hk1, hk2, hk3⟩

end QuatCH

/-! ### Finite checking helper and `UniqueProds` reductions -/

/-- Pure `Nat`-recursive universal checker on `Fin n`, avoiding `Fintype` overhead in the kernel. -/
def checkFin : (n : ℕ) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f ⟨n, Nat.lt_succ_self n⟩ && checkFin n (fun i => f i.castSucc)

lemma checkFin_eq_true {n : ℕ} {f : Fin n → Bool} (h : checkFin n f = true) :
    ∀ i : Fin n, f i = true := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    simp only [checkFin, Bool.and_eq_true] at h
    intro i
    exact Fin.lastCases h.1 (fun j => ih h.2 j) i

/-- A `NoUniqueProd` pair in a group `G` refutes `UniqueProds G`. -/
theorem not_uniqueProds_of_noUniqueProd {G : Type*} [Mul G] {A B : Finset G}
    (h : NoUniqueProd A B) : ¬ UniqueProds G := by
  intro hUP
  rcases h with ⟨hA, hB, hmul⟩
  obtain ⟨a, ha, b, hb, huniq⟩ := hUP.uniqueMul_of_nonempty hA hB
  obtain ⟨a', ha', b', hb', heq, hne⟩ := hmul a ha b hb
  obtain ⟨rfl, rfl⟩ := huniq ha' hb' heq
  exact hne rfl

/-- Failure of `UniqueProds` pushes forward along any injective group homomorphism. -/
theorem not_uniqueProds_of_injective {G H : Type*} [MulOneClass G] [MulOneClass H]
    (f : G →* H) (hf : Function.Injective f) (hG : ¬ UniqueProds G) : ¬ UniqueProds H := by
  intro hH
  apply hG
  refine ⟨fun {A B} hA hB => ?_⟩
  classical
  have hA' : (A.image f).Nonempty := hA.image f
  have hB' : (B.image f).Nonempty := hB.image f
  obtain ⟨fa, hfa, fb, hfb, huniq⟩ := hH.uniqueMul_of_nonempty hA' hB'
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hfa
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hfb
  refine ⟨a, ha, b, hb, fun {x y} hx hy hxy => ?_⟩
  have hfx : f x ∈ A.image f := mem_image_of_mem f hx
  have hfy : f y ∈ B.image f := mem_image_of_mem f hy
  have hfxy : f x * f y = f a * f b := by rw [← map_mul, ← map_mul, hxy]
  obtain ⟨hx', hy'⟩ := huniq hfx hfy hfxy
  exact ⟨hf hx', hf hy'⟩

/-- Indexed finite witness reduction: if `fA : Fin m → G` and `fB : Fin n → G` (`m, n > 0`) are
injective and every `(i, j)` shares its product with a distinct `(i', j')`, then `G` fails
`UniqueProds`. -/
theorem not_uniqueProds_of_indexed_witness {G : Type*} [Mul G] {m n : ℕ}
    [NeZero m] [NeZero n]
    (fA : Fin m → G) (fB : Fin n → G)
    (hfA : Function.Injective fA) (hfB : Function.Injective fB)
    (hcoll : ∀ (i : Fin m) (j : Fin n),
      ∃ (i' : Fin m) (j' : Fin n), (i', j') ≠ (i, j) ∧ fA i' * fB j' = fA i * fB j) :
    ¬ UniqueProds G := by
  classical
  let A : Finset G := Finset.univ.image fA
  let B : Finset G := Finset.univ.image fB
  refine not_uniqueProds_of_noUniqueProd (A := A) (B := B) ⟨?_, ?_, ?_⟩
  · exact ⟨fA 0, mem_image_of_mem fA (mem_univ 0)⟩
  · exact ⟨fB 0, mem_image_of_mem fB (mem_univ 0)⟩
  · intro a ha b hb
    obtain ⟨i, -, rfl⟩ := mem_image.mp ha
    obtain ⟨j, -, rfl⟩ := mem_image.mp hb
    obtain ⟨i', j', hne, heq⟩ := hcoll i j
    refine ⟨fA i', mem_image_of_mem fA (mem_univ i'),
      fB j', mem_image_of_mem fB (mem_univ j'), heq, ?_⟩
    intro hpair
    apply hne
    have h1 : fA i' = fA i := congrArg Prod.fst hpair
    have h2 : fB j' = fB j := congrArg Prod.snd hpair
    exact Prod.ext (hfA h1) (hfB h2)

end Collision.CraiLin.Proof
