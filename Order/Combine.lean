module

public import Order.Prefix

@[expose] public section

namespace Fibres.Chart
open Finset Odd
noncomputable section

variable {G H P I U : Type} [Group G] [Group H] [Fintype H]
  [Fintype P] [Nonempty P] (C : Chart G H (Vec P))
  (d : U → H) (v : U → Vec P)

/-- Difference between two translates of the same test vector. -/
def ray (t : U × H) := C.turn t.2 (v t.1) - C.turn (d t.1 * t.2) (v t.1)

theorem assemble (m : ℕ) (per : ∀ u, (d u) ^ (m + 1) = 1) (S : Finset U) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (A : H → I → G),
      C.Covers A ∧ Fintype.card I = (m + 1) ^ S.card ∧
      ∀ u ∈ S, ∀ r : H, ∃ B : Finset G, B.Nonempty ∧
        ∀ p : Vec P, p ≠ 0 → size p ≤ 2 * dot p (C.ray d v (u, r)) → C.Good A B p := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨Unit, inferInstance, inferInstance, fun h _ => C.r h, fun _ _ => C.sec _,
      by simp, by simp⟩
  | @insert u S hu ih =>
    obtain ⟨I, fi, ni, A, cov, sz, old⟩ := ih
    let x := C.r (d u)
    have tag : C.π x = d u := C.sec _
    obtain ⟨N, hit⟩ := C.walk_pair A x (v u) cov (m := m) (by rw [tag, per])
    let f (i : Fin (m + 1)) := C.walk x (v u) N i
    refine ⟨Fin (m + 1) × I, inferInstance, inferInstance, C.extend A f, C.extend_covers cov f, ?_,
        ?_⟩
    · rw [Fintype.card_prod, Fintype.card_fin, sz, card_insert_of_notMem hu, pow_succ']
    intro j hj r
    rcases mem_insert.mp hj with rfl | mem
    · refine ⟨_, C.minors_ne r (C.extend A f), fun p np a => hit r p np ?_⟩
      rw [tag]; exact a
    obtain ⟨B, ne, h⟩ := old j mem r
    exact ⟨B, ne, fun p np a => C.preserve f (h p np a)⟩

variable [Fintype U] [Nonempty U] [Fintype I] [Nonempty I]

omit [Fintype H] [Fintype U] [Nonempty U] [Fintype I] [Nonempty I] in
theorem Better.right {C : Chart G H (Vec P)} {p : Vec P} {b x b' y : G}
    (h : C.Better p b x b' y) (a : Vec P) :
    C.Better p (b * C.tr a) (x * C.tr a) (b' * C.tr a) (y * C.tr a) := by
  refine ⟨by rw [map_mul, map_mul, h.1], by simpa only [map_mul, C.ker, mul_one] using h.2.1, ?_⟩
  rcases h.2.2 with e | u
  · exact .inl (by rw [e])
  right
  rw [C.right, C.right, map_add, map_add]
  omega

omit [Nonempty I] in
/-- Give each right factor a large translation in its assigned direction.
An inactive factor loses by at least the prescribed margin. -/
theorem combine (A : H → I → G) (cov : C.Covers A) (F : U → Vec P)
    (peak : ∀ p, ∃ u, size p ≤ dot p (F u))
    (B : U → Finset G) (ne : ∀ u, (B u).Nonempty)
    (hit : ∀ u p, p ≠ 0 → size p ≤ 2 * dot p (F u) → C.Good A (B u) p) :
    ∃ D : Finset G, D.Nonempty ∧ ∀ p, p ≠ 0 → C.Good A D p := by
  classical
  let J := Σ u, ↥(B u)
  let z (t : H × I × J) := C.z (A t.1 t.2.1 * t.2.2.2.val)
  obtain ⟨n, hn⟩ := bounded (fun t : (H × I × J) × (H × I × J) => z t.1 - z t.2)
  let N := 2 * n + 2
  let b (t : J) := t.2.val * C.tr (N • F t.1)
  let D := univ.image b
  have mem (u) (x) (hx : x ∈ B u) : x * C.tr (N • F u) ∈ D :=
    mem_image_of_mem b (mem_univ (⟨u, ⟨x, hx⟩⟩ : J))
  obtain ⟨u₀⟩ := ‹Nonempty U›
  obtain ⟨x₀, h₀⟩ := ne u₀
  refine ⟨D, ⟨_, mem _ _ h₀⟩, fun p np h i y hy => ?_⟩
  obtain ⟨⟨u, ⟨x, hx⟩⟩, _, rfl⟩ := mem_image.mp hy
  change ∃ k j c, c ∈ D ∧ C.Better p (x * C.tr (N • F u))
      (A h i * (x * C.tr (N • F u))) c (A k j * c)
  by_cases a : size p ≤ 2 * dot p (F u)
  · obtain ⟨k, j, c, hc, ok⟩ := hit u p np a h i x hx
    exact ⟨k, j, _, mem _ _ hc, by simpa only [mul_assoc] using ok.right (N • F u)⟩
  obtain ⟨t, ht⟩ := peak p
  obtain ⟨y, hy, ny⟩ : ∃ y ∈ B t, C.π y ≠ C.π x := by
    obtain ⟨z, hz⟩ := ne t
    by_cases e : C.π z = C.π x
    · have pos := size_pos np
      obtain ⟨_, _, c, hc, better⟩ := hit t p np (by omega) h i z hz
      exact ⟨c, hc, by rw [← e]; exact better.2.1⟩
    exact ⟨z, hz, e⟩
  let k := C.π (A h i * x) * (C.π y)⁻¹
  refine ⟨k, i, _, mem _ _ hy, ?_, by simpa only [map_mul, C.ker, mul_one] using ny, .inr ?_⟩
  · rw [← mul_assoc, ← mul_assoc, map_mul, map_mul (C.π) (A h i * x), C.ker, C.ker, map_mul (C.π)
      (A k i), cov]
    exact congrArg (· * 1) (inv_mul_cancel_right ..)
  have gap : size p ≤ 2 * dot p (F t - F u) := by rw [map_sub]; omega
  have bound : dot p (C.z (A h i * x) - C.z (A k i * y)) ≤ n * size p :=
    hn p np ((h, i, ⟨u, ⟨x, hx⟩⟩), (k, i, ⟨t, ⟨y, hy⟩⟩))
  have up := gain (x := F u) bound gap (size_pos np)
  rw [add_comm (F u), sub_add_cancel] at up
  rw [← mul_assoc, ← mul_assoc, C.right, C.right]
  exact up

omit [Fintype H] [Fintype U] [Nonempty U] [Fintype I] [Nonempty I] in
theorem radius {J : Type} [Fintype J] (diff : J → Vec P) :
    ∃ R : ℤ, 0 ≤ R ∧ ∀ q : Vec P, energy q ≤ R →
      ∃ p : Vec P, p ≠ 0 ∧ ∀ j, dot p (diff j) + size p ≤ 0 → energy (q + diff j) ≤ R := by
  let b := univ.sup fun j => (energy (diff j)).toNat
  have hb (j) : energy (diff j) ≤ b := by
    have e : (energy (diff j)).toNat ≤ b :=
      le_sup (f := fun j => (energy (diff j)).toNat) (mem_univ j)
    omega
  let R : ℤ := Fintype.card P * (b : ℤ) ^ 2 + b
  have le : (b : ℤ) ≤ R := le_add_of_nonneg_left (by positivity)
  refine ⟨R, by omega, fun q h => ?_⟩
  by_cases e : q = 0
  · subst q
    exact ⟨fun _ => 1, fun h => one_ne_zero (congrFun h (Classical.arbitrary P)),
      fun j _ => by rw [zero_add]; exact (hb j).trans le⟩
  refine ⟨q, e, fun j hj => ?_⟩
  rw [energy_add]
  have hh := hb j
  have pos := size_pos e
  by_cases m : b ≤ size q
  · omega
  have sm := energy_le q (b : ℤ) fun i => (coord_le q i).trans (le_of_not_ge m)
  unfold R
  omega

omit [Fintype U] [Nonempty U] in
theorem finish (A : H → I → G) (D : Finset G) (ne : D.Nonempty)
    (all : ∀ p, p ≠ 0 → C.Good A D p) :
    ∃ X Y : Finset G, X.Nonempty ∧ Y.Nonempty ∧ X.card ≤ Fintype.card H * Fintype.card I ∧
      ∀ a ∈ X, ∀ b ∈ Y, ¬UniqueMul X Y a b := by
  classical
  let z (t : H × I × D) := C.z (A t.1 t.2.1 * t.2.2.val)
  obtain ⟨R, hR, step⟩ := radius (fun t : (H × I × D) × (H × I × D) => z t.1 - z t.2)
  let ball := {q : Vec P | energy q ≤ R}
  let _ := (finite_ball R (P := P)).fintype
  let X := univ.image (fun t : H × I => A t.1 t.2)
  let Y := univ.image (fun t : D × ball => t.1.val * C.tr t.2.val)
  have left (h i) : A h i ∈ X := mem_image_of_mem _ (mem_univ (h, i))
  have mem (b) (hb : b ∈ D) (q : Vec P) (hq : q ∈ ball) : b * C.tr q ∈ Y :=
    mem_image_of_mem _ (mem_univ ((⟨b, hb⟩ : D), (⟨q, hq⟩ : ball)))
  obtain ⟨b, hb⟩ := ne
  refine ⟨X, Y, univ_nonempty.image _, ⟨_, mem b hb 0 (by simp [ball, energy, hR])⟩,
    card_image_le.trans (by simp), ?_⟩
  intro x hx y hy un
  obtain ⟨⟨h, i⟩, _, rfl⟩ := mem_image.mp hx
  obtain ⟨⟨⟨a, ha⟩, ⟨q, hq⟩⟩, _, rfl⟩ := mem_image.mp hy
  obtain ⟨p, np, stay⟩ := step q hq
  obtain ⟨k, j, c, hc, tag, neq, alt⟩ := all p np h i a ha
  let r := C.z (A h i * a) - C.z (A k j * c)
  have stay' : q + r ∈ ball := by
    rcases alt with e | u
    · simpa [r, e] using hq
    apply stay ((h, i, ⟨a, ha⟩), (k, j, ⟨c, hc⟩))
    change dot p (C.z (A h i * a) - C.z (A k j * c)) + size p ≤ 0
    rw [map_sub]; omega
  have g : A k j * (c * C.tr (q + r)) = A h i * (a * C.tr q) := by
    rw [← mul_assoc, ← mul_assoc]
    apply C.ext
    · rw [map_mul, map_mul (C.π) (A h i * a), C.ker, C.ker, tag]
    rw [C.right, C.right]
    unfold r
    abel
  have t := congrArg C.π (un (left k j) (mem c hc _ stay') g).2
  change C.π (c * C.tr (q + r)) = C.π (a * C.tr q) at t
  exact neq (by simpa only [map_mul, C.ker, mul_one] using t)

omit [Fintype I] [Nonempty I] in
/-- A finite list of pairs of a rotation and a translation, whose
differences control all integral linear functionals. -/
theorem witness (m : ℕ) (per : ∀ u, (d u) ^ (m + 1) = 1)
    (peak : ∀ p, ∃ u, size p ≤ dot p (C.ray d v u)) :
    ∃ X Y : Finset G, X.Nonempty ∧ Y.Nonempty ∧
      X.card ≤ Fintype.card H * (m + 1) ^ Fintype.card U ∧
      ∀ a ∈ X, ∀ b ∈ Y, ¬UniqueMul X Y a b := by
  obtain ⟨T, fi, ni, A, cov, sz, h⟩ := C.assemble d v m per univ
  choose B ne hit using fun t : U × H => h t.1 (mem_univ _) t.2
  obtain ⟨D, nd, ok⟩ := C.combine A cov _ peak B ne hit
  rw [card_univ] at sz
  rw [← sz]
  exact C.finish A D nd ok

omit [Fintype U] [Nonempty U] [Fintype I] [Nonempty I] in
theorem balanced (zero : ∀ v, ∑ s, C.turn s v = 0)
    (n : ℕ) (pos : 0 < n) (kill : ∀ h : H, h ^ n = 1) :
    ∃ X Y : Finset G, X.Nonempty ∧ Y.Nonempty ∧
      X.card ≤ Fintype.card H * n ^ (Fintype.card P * (2 * Fintype.card H)) ∧
      ∀ a ∈ X, ∀ b ∈ Y, ¬UniqueMul X Y a b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [show Fintype.card P * (2 * Fintype.card H) = Fintype.card (Dir P H) by simp [Dir]]
  apply C.witness (fun u : Dir P H => u.2.2) (fun u => axis u.1 u.2.1) m
    (fun _ => kill _)
  intro p
  obtain ⟨u, hu⟩ := C.peak zero p
  exact ⟨(u, 1), by simpa only [ray, mul_one, C.turn_one, focus] using hu⟩

end

end Fibres.Chart
