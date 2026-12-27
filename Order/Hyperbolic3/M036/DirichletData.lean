module
public import Order.Hyperbolic3.M036.SymmetricFrame

/-!
# Generated data: Dirichlet neighbors, KD-tree, and small balls `B₁₀`, `B₁₂`

Generated data module supplying the 22 Dirichlet neighbor words `W22`, the
654-leaf exact integer KD-tree `kdCert` (split into 45 subtrees), and the
canonical word lists `ball10Words` (67 elements) and `ball12Words` (103 elements).
-/

@[expose] public section
namespace M036.DirichletData

open Proof Proof.L M036.Sym

/-- The 22 Dirichlet neighbor words `W` from `coverage.py`. -/
def W22 : List Word := [
  [a],
  [A],
  [b],
  [B],
  [a, b],
  [b, a],
  [A, B],
  [B, A],
  [a, b, a],
  [b, a, b],
  [A, B, A],
  [B, A, B],
  [a, a, b, a],
  [a, b, a, a],
  [A, A, B, A],
  [A, B, A, A],
  [b, a, b, b],
  [b, b, a, b],
  [B, A, B, B],
  [B, B, A, B],
  [a, a, b, a, a],
  [A, A, B, A, A]
]

/-- Exact integer KD-tree proving Klein radius `< 81/100` on the first quadrant. -/
inductive KDTree where
  | b : KDTree
  | f : Nat → KDTree
  | s : Nat → KDTree → KDTree → KDTree

def kdSub_0 : KDTree := (.s 0 (.s 2 (.f 12) (.s 1 .b (.s 0 (.s 2 (.f 20) .b) (.s 2 (.f 20) .b)))) (.s 2 (.f 12) (.s 1 (.s 0 (.s 2 (.f 20) .b) (.s 2 (.f 12) .b)) (.s 0 (.s 2 (.f 12) .b) (.f 0)))))
def kdSub_1 : KDTree := (.s 0 (.s 2 (.f 12) (.s 1 (.s 0 (.s 2 (.f 20) .b) (.s 2 (.f 0) (.s 1 .b (.f 0)))) (.s 0 (.s 2 (.f 0) (.s 1 (.s 0 (.s 2 (.s 1 (.s 0 (.s 2 (.f 20) .b) (.f 0)) (.f 0)) .b) (.f 0)) (.f 0))) (.f 0)))) (.f 0))
def kdSub_2 : KDTree := (.s 0 (.s 2 (.s 1 .b (.s 0 (.s 2 (.s 1 .b (.s 0 .b (.s 2 (.f 0) .b))) .b) (.s 2 (.s 1 .b (.f 0)) .b))) .b) (.s 2 (.s 1 (.s 0 (.s 2 (.s 1 .b (.f 0)) .b) (.f 0)) (.f 0)) (.s 1 .b (.s 0 .b (.f 0)))))
def kdSub_3 : KDTree := (.s 1 (.s 0 (.s 2 (.s 1 (.s 0 (.s 2 (.f 0) (.s 1 .b (.f 0))) (.f 0)) (.f 0)) (.s 1 .b (.s 0 (.s 2 (.f 0) (.s 1 .b (.f 0))) (.f 0)))) (.f 0)) (.f 0))
def kdSub_4 : KDTree := (.s 0 (.s 2 (.s 1 .b (.s 0 (.s 2 (.s 1 .b (.s 0 (.f 10) (.f 0))) .b) (.s 2 (.f 0) .b))) .b) (.s 2 (.s 1 .b (.f 0)) (.s 1 .b (.s 0 .b (.f 0)))))
def kdSub_5 : KDTree := (.s 1 (.s 0 (.f 10) (.f 0)) (.f 0))
def kdSub_6 : KDTree := (.s 2 (.s 1 (.s 0 (.s 2 (.f 10) (.s 1 .b (.f 10))) (.s 2 (.s 1 .b (.f 0)) (.s 1 .b (.f 0)))) (.f 10)) (.s 1 (.s 0 (.s 2 (.s 1 .b (.f 10)) (.s 1 .b (.s 0 (.f 10) (.f 8)))) (.s 2 (.s 1 .b (.s 0 (.s 2 (.f 10) (.f 8)) (.f 0))) (.s 1 .b (.f 8)))) (.f 8)))
def kdSub_7 : KDTree := (.s 2 (.f 0) (.s 1 (.s 0 (.s 2 (.s 1 .b (.f 0)) (.f 8)) (.f 0)) (.f 0)))
def kdSub_8 : KDTree := (.s 1 .b (.s 0 (.s 2 .b (.s 1 .b (.s 0 .b (.s 2 .b (.s 1 .b (.s 0 .b (.s 2 .b (.s 1 .b (.f 8))))))))) (.s 2 .b (.s 1 .b (.s 0 (.s 2 .b (.s 1 .b (.s 0 (.s 2 .b (.f 8)) (.f 8)))) (.s 2 .b (.s 1 (.s 0 (.s 2 .b (.s 1 .b (.f 8))) (.s 2 .b (.s 1 .b (.f 8)))) (.f 8))))))))
def kdSub_9 : KDTree := (.s 1 .b (.s 0 .b (.s 2 (.s 1 .b (.f 0)) (.s 1 .b (.f 4)))))
def kdSub_10 : KDTree := (.s 0 (.s 2 .b (.s 1 .b (.s 0 .b (.s 2 .b (.s 1 .b (.s 0 .b (.s 2 .b (.s 1 (.s 0 .b (.s 2 .b (.f 3))) (.s 0 .b (.f 4)))))))))) (.s 2 (.s 1 .b (.s 0 .b (.s 2 .b (.s 1 .b (.f 4))))) (.s 1 (.f 3) (.s 0 (.s 2 (.s 1 .b (.s 0 .b (.f 4))) (.s 1 (.f 3) (.f 4))) (.f 3)))))
def kdSub_11 : KDTree := (.s 1 .b (.s 0 .b (.s 2 .b (.f 4))))
def kdSub_12 : KDTree := (.s 0 (.s 2 .b (.s 1 .b (.s 0 .b (.s 2 .b (.s 1 (.s 0 .b (.s 2 .b (.f 4))) (.f 4)))))) (.s 2 (.s 1 .b (.s 0 .b (.f 4))) (.s 1 (.s 0 (.s 2 .b (.s 1 .b (.s 0 (.s 2 .b (.f 4)) (.f 4)))) (.f 4)) (.f 4))))
def kdSub_13 : KDTree := (.s 0 (.s 2 (.s 1 .b (.f 8)) (.s 1 (.s 0 (.s 2 (.s 1 .b (.f 8)) (.f 8)) (.f 4)) (.f 4))) (.f 4))
def kdSub_14 : KDTree := (.s 2 (.s 1 (.s 0 (.s 2 .b (.s 1 .b (.f 4))) (.f 4)) (.f 4)) (.f 4))
def kdSub_15 : KDTree := (.s 0 (.s 2 .b (.s 1 .b (.s 0 (.s 2 .b (.s 1 .b (.f 8))) (.s 2 .b (.s 1 .b (.f 8)))))) (.s 2 (.s 1 .b (.s 0 .b (.s 2 (.f 0) (.f 8)))) (.s 1 .b (.s 0 (.s 2 (.s 1 .b (.f 8)) (.f 8)) (.f 8)))))
def kdSub_16 : KDTree := (.s 0 (.s 2 (.s 1 (.s 0 (.s 2 (.s 1 (.s 0 (.s 2 (.s 1 .b (.f 8)) (.s 1 .b (.f 8))) (.s 2 (.s 1 .b (.f 8)) (.f 8))) (.f 8)) (.f 8)) (.f 8)) (.f 8)) (.f 8)) (.f 8))
def kdSub_17 : KDTree := (.s 1 (.s 0 (.s 2 (.s 1 .b (.s 0 (.s 2 (.s 1 .b (.f 8)) (.f 8)) (.f 8))) (.s 1 (.s 0 (.s 2 (.s 1 .b (.f 13)) (.f 13)) (.s 2 (.s 1 .b (.f 8)) (.f 8))) (.f 8))) (.s 2 (.s 1 (.s 0 (.s 2 .b (.s 1 .b (.f 8))) (.s 2 .b (.f 8))) (.f 8)) (.f 8))) (.f 8))
def kdSub_18 : KDTree := (.s 2 (.s 1 (.s 0 (.s 2 (.s 1 .b (.f 0)) (.s 1 (.s 0 .b (.f 4)) (.f 4))) (.f 0)) (.f 0)) (.f 8))
def kdSub_19 : KDTree := (.s 0 (.s 2 (.s 1 .b (.s 0 (.s 2 .b (.f 21)) (.s 2 .b (.f 21)))) (.f 21)) (.s 2 (.s 1 (.s 0 (.s 2 .b (.f 21)) (.s 2 .b (.f 19))) (.s 0 (.s 2 .b (.f 21)) (.s 2 .b (.f 19)))) (.f 19)))
def kdSub_20 : KDTree := (.s 0 (.s 2 .b (.f 21)) (.s 2 (.s 1 .b (.s 0 .b (.s 2 .b (.s 1 .b (.s 0 .b (.s 2 .b (.f 21))))))) (.f 21)))
def kdSub_21 : KDTree := (.s 2 (.s 1 (.s 0 (.s 2 .b (.s 1 (.s 0 (.s 2 .b (.f 21)) (.s 2 .b (.f 21))) (.f 13))) (.s 2 .b (.s 1 (.s 0 (.s 2 .b (.f 13)) (.s 2 .b (.f 13))) (.f 13)))) (.f 13)) (.f 13))
def kdSub_22 : KDTree := (.s 2 (.s 1 (.s 0 (.s 2 .b (.s 1 (.s 0 (.s 2 .b (.f 13)) (.s 2 .b (.f 13))) (.f 13))) (.s 2 (.s 1 .b (.s 0 .b (.s 2 .b (.f 13)))) (.s 1 (.s 0 (.s 2 .b (.f 13)) (.s 2 (.s 1 .b (.f 13)) (.f 13))) (.f 13)))) (.f 13)) (.f 13))
def kdSub_23 : KDTree := (.s 2 (.s 1 .b (.s 0 (.s 2 .b (.s 1 .b (.s 0 (.s 2 .b (.f 21)) (.s 2 .b (.f 21))))) (.s 2 .b (.s 1 (.s 0 (.s 2 .b (.f 21)) (.s 2 .b (.f 21))) (.s 0 (.s 2 .b (.f 21)) (.s 2 (.s 1 .b (.s 0 (.s 2 .b (.s 1 .b (.f 13))) (.s 2 .b (.s 1 (.s 0 .b (.s 2 .b (.f 13))) (.f 8))))) (.f 21))))))) (.f 21))
def kdSub_24 : KDTree := (.s 0 (.s 2 .b (.s 1 .b (.s 0 (.s 2 .b (.f 21)) (.s 2 .b (.f 21))))) (.s 2 .b (.s 1 (.s 0 (.s 2 .b (.f 19)) (.s 2 .b (.f 19))) (.s 0 (.s 2 .b (.f 19)) (.s 2 (.s 1 .b (.s 0 (.s 2 .b (.f 19)) (.s 2 .b (.f 19)))) (.f 19))))))
def kdSub_25 : KDTree := (.s 1 .b (.s 0 .b (.s 2 .b (.s 1 .b (.s 0 .b (.f 8))))))
def kdSub_26 : KDTree := (.s 2 .b (.f 21))
def kdSub_27 : KDTree := (.s 0 .b (.s 2 .b (.s 1 .b (.s 0 (.s 2 .b (.s 1 .b (.s 0 (.s 2 .b (.s 1 .b (.s 0 .b (.s 2 .b (.f 8))))) (.s 2 .b (.s 1 (.s 0 .b (.s 2 .b (.f 19))) (.f 8)))))) (.s 2 .b (.s 1 (.s 0 (.s 2 .b (.f 19)) (.s 2 .b (.f 19))) (.s 0 (.s 2 .b (.f 19)) (.s 2 (.s 1 .b (.f 8)) (.f 8)))))))))
def kdSub_28 : KDTree := (.s 2 (.s 1 (.s 0 .b (.s 2 .b (.s 1 .b (.s 0 (.s 2 .b (.s 1 .b (.f 8))) (.s 2 .b (.f 8)))))) (.s 0 (.s 2 .b (.s 1 (.s 0 (.s 2 .b (.f 8)) (.f 8)) (.f 8))) (.s 2 (.s 1 .b (.f 8)) (.f 8)))) (.f 21))
def kdSub_29 : KDTree := (.s 2 (.s 1 (.s 0 (.s 2 .b (.s 1 (.s 0 (.s 2 .b (.s 1 .b (.s 0 (.s 2 .b (.f 8)) (.f 8)))) (.s 2 .b (.s 1 (.s 0 (.s 2 .b (.s 1 .b (.f 8))) (.s 2 .b (.f 8))) (.f 8)))) (.f 8))) (.s 2 (.s 1 .b (.f 8)) (.s 1 (.s 0 (.s 2 (.s 1 .b (.f 8)) (.f 8)) (.f 8)) (.f 8)))) (.f 8)) (.f 21))
def kdSub_30 : KDTree := (.s 1 (.s 0 .b (.s 2 .b (.s 1 .b (.s 0 .b (.s 2 .b (.s 1 .b (.f 8))))))) (.s 0 (.s 2 .b (.s 1 .b (.f 8))) (.s 2 .b (.s 1 (.s 0 (.s 2 .b (.f 8)) (.f 8)) (.f 8)))))
def kdSub_31 : KDTree := (.s 0 .b (.s 2 .b (.s 1 .b (.s 0 (.s 2 .b (.f 19)) (.f 19)))))
def kdSub_32 : KDTree := (.s 2 .b (.s 1 (.s 0 (.s 2 .b (.f 19)) (.s 2 .b (.f 19))) (.s 0 (.s 2 (.s 1 .b (.s 0 .b (.f 8))) (.s 1 (.s 0 (.s 2 .b (.f 19)) (.f 19)) (.f 8))) (.s 2 (.s 1 (.s 0 .b (.s 2 .b (.f 19))) (.f 8)) (.f 19)))))
def kdSub_33 : KDTree := (.s 2 (.s 1 .b (.s 0 .b (.s 2 .b (.f 8)))) (.s 1 (.s 0 (.s 2 (.s 1 .b (.s 0 .b (.f 19))) (.f 19)) (.f 19)) (.s 0 (.s 2 (.s 1 (.s 0 (.s 2 .b (.f 8)) (.f 8)) (.f 8)) (.f 8)) (.f 8))))
def kdSub_34 : KDTree := (.s 2 (.s 1 (.s 0 (.s 2 .b (.f 19)) (.s 2 (.s 1 .b (.s 0 (.s 2 .b (.f 19)) (.s 2 .b (.f 19)))) (.f 19))) (.s 0 (.s 2 (.s 1 (.s 0 .b (.s 2 .b (.f 19))) (.f 8)) (.f 19)) (.s 2 (.s 1 (.s 0 (.s 2 .b (.f 19)) (.s 2 (.s 1 .b (.f 8)) (.f 8))) (.f 8)) (.f 8)))) (.f 19))
def kdSub_35 : KDTree := (.s 0 (.s 2 (.s 1 (.s 0 (.s 2 (.s 1 (.s 0 .b (.f 8)) (.f 8)) (.f 8)) (.f 8)) (.f 8)) (.f 8)) (.f 8))
def kdSub_36 : KDTree := (.s 0 (.s 2 (.s 1 (.s 0 (.s 2 (.s 1 .b (.f 13)) (.s 1 (.s 0 (.s 2 (.s 1 .b (.f 13)) (.f 13)) (.f 13)) (.f 8))) (.s 2 (.s 1 (.s 0 .b (.s 2 .b (.s 1 .b (.f 8)))) (.f 8)) (.f 13))) (.f 8)) (.f 13)) (.s 2 (.s 1 (.s 0 (.s 2 (.s 1 (.s 0 (.s 2 .b (.f 8)) (.f 8)) (.f 8)) (.f 8)) (.f 8)) (.f 8)) (.f 8)))
def kdSub_37 : KDTree := (.s 0 (.s 2 (.s 1 (.s 0 (.s 2 (.s 1 .b (.s 0 .b (.s 2 .b (.f 19)))) (.f 19)) (.f 3)) (.s 0 (.s 2 (.s 1 (.s 0 .b (.s 2 .b (.f 19))) (.s 0 (.s 2 .b (.f 19)) (.s 2 .b (.f 19)))) (.f 19)) (.s 2 (.s 1 (.f 19) (.s 0 (.s 2 (.s 1 (.f 19) (.s 0 (.s 2 .b (.f 19)) (.f 19))) (.f 19)) (.f 19))) (.f 19)))) (.f 19)) (.f 3))
def kdSub_38 : KDTree := (.s 2 (.s 1 .b (.s 0 .b (.s 2 .b (.s 1 .b (.s 0 .b (.s 2 .b (.f 19))))))) (.f 19))
def kdSub_39 : KDTree := (.s 2 (.s 1 (.s 0 (.s 2 .b (.f 19)) (.s 2 .b (.f 19))) (.s 0 (.s 2 .b (.s 1 (.s 0 (.s 2 .b (.f 19)) (.f 19)) (.s 0 (.s 2 (.s 1 .b (.s 0 .b (.f 19))) (.f 19)) (.f 19)))) (.s 2 (.s 1 (.s 0 .b (.s 2 .b (.f 4))) (.f 4)) (.f 19)))) (.f 19))
def kdSub_40 : KDTree := (.s 2 .b (.s 1 (.s 0 .b (.s 2 .b (.s 1 .b (.s 0 .b (.s 2 .b (.f 19)))))) (.s 0 (.s 2 .b (.s 1 (.s 0 .b (.f 8)) (.f 8))) (.s 2 (.s 1 .b (.f 8)) (.f 8)))))
def kdSub_41 : KDTree := (.s 2 (.s 1 .b (.s 0 .b (.s 2 .b (.f 8)))) (.s 1 (.s 0 (.s 2 .b (.s 1 (.f 19) (.s 0 (.s 2 .b (.f 8)) (.f 8)))) (.s 2 (.s 1 .b (.f 8)) (.f 19))) (.f 8)))
def kdSub_42 : KDTree := (.s 1 (.f 19) (.f 8))
def kdSub_43 : KDTree := (.s 2 (.s 1 (.s 0 (.s 2 (.s 1 (.s 0 .b (.f 4)) (.f 4)) (.s 1 (.s 0 (.s 2 (.s 1 (.s 0 (.s 2 .b (.f 19)) (.f 4)) (.f 4)) (.f 4)) (.f 4)) (.f 4))) (.f 4)) (.f 4)) (.f 4))
def kdSub_44 : KDTree := (.s 2 (.s 1 (.s 0 (.s 2 (.s 1 (.s 0 (.s 2 (.s 1 .b (.s 0 .b (.f 4))) (.f 19)) (.f 4)) (.f 4)) (.f 19)) (.f 4)) (.f 4)) (.f 4))

def kdCert : KDTree :=
  (.s 2 (.s 2 (.s 1 (.s 0 (.s 2 (.f 12) (.s 1 kdSub_0 kdSub_1)) (.f 0)) (.f 0)) (.s 1 kdSub_2 (.s 0 (.s 2 kdSub_3 (.s 1 kdSub_4 (.s 0 (.s 2 kdSub_5 (.s 1 (.s 0 kdSub_6 kdSub_7) (.f 8))) (.f 0)))) (.f 0)))) (.s 2 (.s 1 (.s 0 (.s 2 .b kdSub_8) (.s 2 kdSub_9 (.s 1 kdSub_10 (.s 0 (.s 2 kdSub_11 (.s 1 kdSub_12 kdSub_13)) kdSub_14)))) (.s 0 (.s 2 (.s 1 kdSub_15 kdSub_16) kdSub_17) kdSub_18)) (.s 1 (.s 0 (.s 2 (.s 1 kdSub_19 (.s 0 (.s 2 (.s 1 kdSub_20 (.s 0 kdSub_21 kdSub_22)) (.f 21)) (.s 2 (.s 1 (.s 0 kdSub_23 (.s 2 (.s 1 kdSub_24 (.s 0 (.s 2 kdSub_25 (.s 1 (.s 0 kdSub_26 (.s 2 (.s 1 .b kdSub_27) (.f 21))) (.s 0 kdSub_28 kdSub_29))) (.s 2 kdSub_30 (.s 1 (.s 0 (.s 2 (.s 1 kdSub_31 (.s 0 kdSub_32 kdSub_33)) (.f 19)) kdSub_34) kdSub_35)))) (.f 19))) kdSub_36) (.f 19)))) (.f 14)) (.s 2 (.s 1 kdSub_37 (.s 0 (.s 2 (.s 1 (.s 0 (.s 2 (.s 1 (.s 0 kdSub_38 kdSub_39) (.s 0 (.s 2 (.s 1 (.s 0 kdSub_40 kdSub_41) (.f 8)) kdSub_42) kdSub_43)) (.f 19)) kdSub_44) (.f 8)) (.f 19)) (.f 4))) (.f 19))) (.f 8))))

/-- The 67 canonical words of `B₁₀` (`F_sym ≤ 10`), starting with `[], [a], [A], [b], [B]`. -/
def ball10Words : List Word := [
  [],
  [a],
  [A],
  [b],
  [B],
  [a, b],
  [b, a],
  [A, B],
  [B, A],
  [a, b, a],
  [b, a, b],
  [A, B, A],
  [B, A, B],
  [a, a, b, a],
  [a, b, a, a],
  [A, A, B, A],
  [A, B, A, A],
  [b, a, b, b],
  [b, b, a, b],
  [B, A, B, B],
  [B, B, A, B],
  [a, a, b, a, a],
  [A, A, B, A, A],
  [a, a],
  [a, B],
  [a, a, b],
  [a, b, a, b],
  [B, A, A],
  [a, B, B, A, B],
  [A, A],
  [A, b],
  [A, A, B],
  [A, B, A, B],
  [b, a, a],
  [a, b, a, a, B],
  [b, A],
  [b, b],
  [b, b, a],
  [b, a, b, a],
  [b, A, A, B, A],
  [A, B, B],
  [B, a],
  [B, B],
  [B, B, A],
  [B, A, B, A],
  [b, a, b, b, A],
  [a, b, b],
  [a, b, a, a, b, a],
  [a, b, a, a, b, a, a],
  [b, a, b, b, a, b],
  [b, a, a, a, b, a, a],
  [A, B, A, A, B, A],
  [A, B, A, A, B, A, A],
  [B, A, B, B, A, B],
  [B, A, A, A, B, A, A],
  [a, b, a, b, b, a, b],
  [A, B, A, B, B, A, B],
  [b, a, b, a, a, b, a],
  [B, A, B, A, A, B, A],
  [a, a, b, a, a, b, a],
  [B, A, B, B, A, B, A],
  [a, b, a, a, b, a, b],
  [A, A, B, A, A, B, A],
  [b, a, b, b, a, b, a],
  [A, B, A, A, B, A, B],
  [A, A, B, A, A, A, B],
  [a, a, b, a, a, a, b]
]

/-- The 103 canonical words of `B₁₂` (`F_sym ≤ 12`), extending `ball10Words`. -/
def ball12Words : List Word := [
  [],
  [a],
  [A],
  [b],
  [B],
  [a, b],
  [b, a],
  [A, B],
  [B, A],
  [a, b, a],
  [b, a, b],
  [A, B, A],
  [B, A, B],
  [a, a, b, a],
  [a, b, a, a],
  [A, A, B, A],
  [A, B, A, A],
  [b, a, b, b],
  [b, b, a, b],
  [B, A, B, B],
  [B, B, A, B],
  [a, a, b, a, a],
  [A, A, B, A, A],
  [a, a],
  [a, B],
  [a, a, b],
  [a, b, a, b],
  [B, A, A],
  [a, B, B, A, B],
  [A, A],
  [A, b],
  [A, A, B],
  [A, B, A, B],
  [b, a, a],
  [a, b, a, a, B],
  [b, A],
  [b, b],
  [b, b, a],
  [b, a, b, a],
  [b, A, A, B, A],
  [A, B, B],
  [B, a],
  [B, B],
  [B, B, A],
  [B, A, B, A],
  [b, a, b, b, A],
  [a, b, b],
  [a, b, a, a, b, a],
  [a, b, a, a, b, a, a],
  [b, a, b, b, a, b],
  [b, a, a, a, b, a, a],
  [A, B, A, A, B, A],
  [A, B, A, A, B, A, A],
  [B, A, B, B, A, B],
  [B, A, A, A, B, A, A],
  [a, b, a, b, b, a, b],
  [A, B, A, B, B, A, B],
  [b, a, b, a, a, b, a],
  [B, A, B, A, A, B, A],
  [a, a, b, a, a, b, a],
  [B, A, B, B, A, B, A],
  [a, b, a, a, b, a, b],
  [A, A, B, A, A, B, A],
  [b, a, b, b, a, b, a],
  [A, B, A, A, B, A, B],
  [A, A, B, A, A, A, B],
  [a, a, b, a, a, a, b],
  [a, B, A],
  [a, b, a, b, b],
  [a, b, b, a, b],
  [a, a, a, b, a, a],
  [A, b, a],
  [A, B, A, B, B],
  [A, B, B, A, B],
  [A, A, A, B, A, A],
  [b, A, B],
  [b, a, a, b, a],
  [b, a, b, a, a],
  [b, a, a, b, a, a],
  [B, a, b],
  [B, A, A, B, A],
  [B, A, B, A, A],
  [B, A, A, B, A, A],
  [a, b, A],
  [b, a, B],
  [A, B, a],
  [B, A, b],
  [a, b, a, a, b],
  [a, b, a, a, a, b, a],
  [b, a, b, b, a],
  [b, a, b, b, b, a, b],
  [A, B, A, A, B],
  [A, B, A, A, A, B, A],
  [B, A, B, B, A],
  [B, A, B, B, B, A, B],
  [a, a, b, a, b],
  [a, a, b, a, a, b],
  [A, A, B, A, B],
  [A, A, B, A, A, B],
  [b, b, a, b, a],
  [a, a, b, a, a, a],
  [B, B, A, B, A],
  [A, A, B, A, A, A]
]

end M036.DirichletData
end
