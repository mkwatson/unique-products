module

public import Order.Units.Models

/-! Dietzel, Table 3.1, p. 7. Read the blocks across each pair, then down.
The lists use zero-based indices, including the last two columns in a Row. -/

@[expose] public section

namespace Dietzel
open Inversion
set_option maxRecDepth 16384

def eight {α : Type} (a b c d e f g h : α) (i : I) : α :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | 6 => g
  | _ => h

def perm (s t : I → I) (h : (∀ i, t (s i) = i) ∧ ∀ i, s (t i) = i) : P :=
  ⟨s, t, h.1, h.2⟩

def p1_0 := perm (eight 0 1 6 4 2 5 3 7) (eight 0 1 4 6 3 5 2 7) (by decide +kernel)
def p1_1 := perm (eight 7 5 2 3 4 0 6 1) (eight 5 7 2 3 4 1 6 0) (by decide +kernel)
def p1_2 := perm (eight 2 3 7 5 0 4 1 6) (eight 4 6 0 1 5 3 7 2) (by decide +kernel)
def p1_3 := perm (eight 6 4 0 1 5 2 7 3) (eight 2 3 5 7 1 4 0 6) (by decide +kernel)
def case1 : Row := ⟨(eight p1_0 p1_0 p1_1 p1_1 p1_2 p1_3 p1_2 p1_3), 2, 4⟩
set_option maxHeartbeats 1600000 in
theorem valid1 : case1.valid := by decide +kernel

def p2_0 := perm (eight 0 1 6 4 2 7 3 5) (eight 0 1 4 6 3 7 2 5) (by decide +kernel)
def p2_1 := perm (eight 7 5 2 3 6 0 4 1) (eight 5 7 2 3 6 1 4 0) (by decide +kernel)
def p2_2 := perm (eight 3 2 7 5 0 4 1 6) (eight 4 6 1 0 5 3 7 2) (by decide +kernel)
def p2_3 := perm (eight 6 4 1 0 5 2 7 3) (eight 3 2 5 7 1 4 0 6) (by decide +kernel)
def case2 : Row := ⟨(eight p2_0 p2_0 p2_1 p2_1 p2_2 p2_3 p2_2 p2_3), 4, 2⟩
set_option maxHeartbeats 1600000 in
theorem valid2 : case2.valid := by decide +kernel

def p3_0 := perm (eight 1 0 2 5 3 6 4 7) (eight 1 0 2 4 6 3 5 7) (by decide +kernel)
def p3_1 := perm (eight 3 6 4 2 0 1 7 5) (eight 4 5 3 0 2 7 1 6) (by decide +kernel)
def p3_2 := perm (eight 4 5 3 1 7 2 0 6) (eight 6 3 5 2 0 1 7 4) (by decide +kernel)
def p3_3 := perm (eight 7 2 0 3 5 4 6 1) (eight 2 7 1 3 5 4 6 0) (by decide +kernel)
def case3 : Row := ⟨(eight p3_0 p3_0 p3_1 p3_2 p3_3 p3_3 p3_2 p3_1), 2, 4⟩
set_option maxHeartbeats 1600000 in
theorem valid3 : case3.valid := by decide +kernel

def p4_0 := perm (eight 1 0 4 7 2 6 3 5) (eight 1 0 4 6 2 7 5 3) (by decide +kernel)
def p4_1 := perm (eight 5 3 6 2 7 4 0 1) (eight 6 7 3 1 5 0 2 4) (by decide +kernel)
def p4_2 := perm (eight 6 7 3 0 5 1 4 2) (eight 3 5 7 2 6 4 0 1) (by decide +kernel)
def p4_3 := perm (eight 2 4 1 5 0 3 7 6) (eight 4 2 0 5 1 3 7 6) (by decide +kernel)
def case4 : Row := ⟨(eight p4_0 p4_0 p4_1 p4_2 p4_1 p4_2 p4_3 p4_3), 6, 2⟩
set_option maxHeartbeats 1600000 in
theorem valid4 : case4.valid := by decide +kernel

def p5_0 := perm (eight 1 0 2 3 4 5 7 6) (eight 1 0 2 3 4 5 7 6) (by decide +kernel)
def p5_1 := perm (eight 4 5 1 0 7 6 2 3) (eight 3 2 6 7 0 1 5 4) (by decide +kernel)
def p5_2 := perm (eight 0 1 3 2 5 4 6 7) (eight 0 1 3 2 5 4 6 7) (by decide +kernel)
def p5_3 := perm (eight 3 2 6 7 0 1 5 4) (eight 4 5 1 0 7 6 2 3) (by decide +kernel)
def case5 : Row := ⟨(eight p5_0 p5_1 p5_2 p5_3 p5_2 p5_3 p5_0 p5_1), 1, 2⟩
set_option maxHeartbeats 1600000 in
theorem valid5 : case5.valid := by decide +kernel

def p6_0 := perm (eight 1 0 4 5 2 3 7 6) (eight 1 0 4 5 2 3 7 6) (by decide +kernel)
def p6_1 := perm (eight 2 3 1 0 7 6 4 5) (eight 3 2 0 1 6 7 5 4) (by decide +kernel)
def p6_2 := perm (eight 6 7 3 2 5 4 0 1) (eight 6 7 3 2 5 4 0 1) (by decide +kernel)
def p6_3 := perm (eight 3 2 0 1 6 7 5 4) (eight 2 3 1 0 7 6 4 5) (by decide +kernel)
def case6 : Row := ⟨(eight p6_0 p6_1 p6_2 p6_3 p6_2 p6_3 p6_0 p6_1), 1, 2⟩
set_option maxHeartbeats 1600000 in
theorem valid6 : case6.valid := by decide +kernel

def p7_0 := perm (eight 2 0 5 1 3 7 4 6) (eight 1 3 0 4 6 2 7 5) (by decide +kernel)
def p7_1 := perm (eight 6 4 1 5 7 3 0 2) (eight 6 2 7 5 1 3 0 4) (by decide +kernel)
def p7_2 := perm (eight 7 3 0 2 6 4 1 5) (eight 2 6 3 1 5 7 4 0) (by decide +kernel)
def p7_3 := perm (eight 3 7 4 6 2 0 5 1) (eight 5 7 4 0 2 6 3 1) (by decide +kernel)
def case7 : Row := ⟨(eight p7_0 p7_1 p7_2 p7_3 p7_2 p7_3 p7_0 p7_1), 2, 1⟩
set_option maxHeartbeats 1600000 in
theorem valid7 : case7.valid := by decide +kernel

def p8_0 := perm (eight 5 0 2 3 1 4 6 7) (eight 1 4 2 3 5 0 6 7) (by decide +kernel)
def p8_1 := perm (eight 6 7 1 4 2 3 5 0) (eight 7 2 4 5 3 6 0 1) (by decide +kernel)
def p8_2 := perm (eight 0 1 7 2 4 5 3 6) (eight 0 1 3 6 4 5 7 2) (by decide +kernel)
def p8_3 := perm (eight 3 6 4 5 7 2 0 1) (eight 6 7 5 0 2 3 1 4) (by decide +kernel)
def case8 : Row := ⟨(eight p8_0 p8_1 p8_2 p8_3 p8_0 p8_1 p8_2 p8_3), 2, 1⟩
set_option maxHeartbeats 1600000 in
theorem valid8 : case8.valid := by decide +kernel

theorem all_eight (R : Type*) [Ring R] [Nontrivial R] :
    TraceUnit R (case1.y ^ 9) ∧
    TraceUnit R (case2.y ^ 9) ∧
    TraceUnit R (case3.y ^ 9) ∧
    TraceUnit R (case4.y ^ 9) ∧
    TraceUnit R (case5.y ^ 9) ∧
    TraceUnit R (case6.y ^ 9) ∧
    TraceUnit R (case7.y ^ 9) ∧
    TraceUnit R (case8.y ^ 9) :=
  ⟨case1.units valid1 R,
   case2.units valid2 R,
   case3.units valid3 R,
   case4.units valid4 R,
   case5.units valid5 R,
   case6.units valid6 R,
   case7.units valid7 R,
   case8.units valid8 R⟩
end Dietzel
