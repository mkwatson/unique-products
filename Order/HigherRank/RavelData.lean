module
public import Order.HigherRank.RavelCore

/-!
# Explicit 352-matrix ravel in `Γ(3) ≤ SL₃(ℤ)`

Generated from `work/ravel_n3_min.txt` (352 distinct matrices in `Γ(3)`,
maximum entry 19). Each leaf stores `(x, py, pz)` where `py` and `pz` are
binary-tree paths to `y` and `z = x * y⁻¹ * x` inside `ravelTree`.
-/

@[expose] public section
namespace HigherRank.Ravel

def ravelQ0 : BTree Entry :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf (⟨1, -3, 3, 0, -8, 3, 0, -3, 1⟩, [false, false, false, true, true, false, true, true, false], [false, false, true, true, false, true, false, true, false]))
              (.leaf (⟨1, 6, 0, 0, 1, 3, 0, 0, 1⟩, [true, false, false, false, false, true, true, false], [true, false, false, false, true, false, true, false])))
            (.node
              (.leaf (⟨10, 6, -3, -9, 1, 3, -3, 0, 1⟩, [true, false, false, true, false, true, true, false], [true, true, true, true, true, false, true, false]))
              (.node
                (.leaf (⟨10, -3, 3, 0, 1, 0, 3, -3, 1⟩, [true, false, false, true, true, false, true, true, true], [true, true, false, true, true, true, true, true, true]))
                (.leaf (⟨1, -3, 3, 0, 1, 0, 0, -3, 1⟩, [false, false, false, false, false, false, false, false], [false, false, false, false, false, true, true, true, true])))))
          (.node
            (.node
              (.leaf (⟨1, 6, 0, 0, 1, 0, 0, 0, 1⟩, [false, false, false, false, false, false, false, true], [false, false, false, false, true, false, false, true]))
              (.node
                (.leaf (⟨10, 6, -3, 0, 1, 0, -3, 0, 1⟩, [false, false, false, false, true, false, true, false], [true, false, true, false, false, false, true, true, true]))
                (.leaf (⟨-8, -3, -3, 0, 1, 0, 3, 3, 1⟩, [false, false, false, false, true, false, true, true, true], [true, false, true, true, true, false, true, false]))))
            (.node
              (.leaf (⟨1, -3, -3, 0, 1, 0, 0, 3, 1⟩, [false, false, false, false, false, true, false, true, true], [false, false, false, false, false, true, true, true, false]))
              (.node
                (.leaf (⟨10, -3, -3, 0, 1, 0, -3, 3, 1⟩, [false, true, false, true, false, false, false, false], [true, false, true, true, false, false, true, true, false]))
                (.leaf (⟨1, -3, 3, 0, 10, -3, 0, -3, 1⟩, [false, false, false, true, true, true, true, true, true], [false, true, false, true, true, false, true, true, false]))))))
        (.node
          (.node
            (.node
              (.leaf (⟨10, 6, 3, -9, 1, -3, 3, 0, 1⟩, [false, false, true, false, true, true, false, true, true], [true, false, true, false, true, false, true, false]))
              (.leaf (⟨1, 6, 0, 0, 1, -3, 0, 0, 1⟩, [false, false, true, false, false, false, false, true], [false, true, true, false, false, false, true, true, true])))
            (.node
              (.leaf (⟨1, 6, 0, 0, 1, 0, -3, 3, 1⟩, [false, false, false, false, false, true, false, true, false], [false, true, false, true, true, true, false, false]))
              (.node
                (.leaf (⟨1, 0, 0, -3, 10, 3, -3, 3, 1⟩, [false, true, false, false, true, true, true, true, false], [true, false, true, true, true, true, false, true, false]))
                (.leaf (⟨1, 3, 0, 0, 1, 0, 3, 6, 1⟩, [false, false, false, false, false, true, false, false], [true, true, false, false, true, true, true, true, false])))))
          (.node
            (.node
              (.leaf (⟨19, -15, 6, 9, -8, 3, 3, -3, 1⟩, [false, false, false, false, false, false, true, true, false], [false, false, false, true, false, false, false, true]))
              (.node
                (.leaf (⟨-17, -15, 6, -9, -8, 3, -3, -3, 1⟩, [false, false, true, false, true, false, true, false], [false, true, true, true, true, false, false, false]))
                (.leaf (⟨10, 0, -3, -6, 1, 0, -3, 0, 1⟩, [false, false, true, true, true, true, true, true, false], [true, false, false, true, true, false, true, false]))))
            (.node
              (.leaf (⟨-8, -15, 3, -9, -17, 3, -3, -6, 1⟩, [false, false, false, false, false, false, false, false], [false, false, true, true, false, false, true, false]))
              (.node
                (.leaf (⟨1, -3, 0, 0, 19, 3, 0, 6, 1⟩, [false, true, false, false, true, false, false, true], [true, false, true, false, false, true, true, false]))
                (.leaf (⟨1, 3, 3, 0, 1, 3, 0, 0, 1⟩, [false, false, false, false, false, false, false, false], [true, false, true, false, false, false, false, true])))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf (⟨1, 0, 0, 6, 1, 0, 0, 0, 1⟩, [false, true, false, false, true, true, false, false], [true, true, true, true, true, false, false, false]))
              (.leaf (⟨1, 0, 0, 18, -17, 6, 3, -3, 1⟩, [false, false, true, false, true, true, true, false], [true, false, true, false, false, true, false, true, true])))
            (.node
              (.leaf (⟨1, 0, 0, 3, -8, 3, 0, -3, 1⟩, [false, false, true, true, false, true, false, true, true], [false, true, true, false, true, true, true, false]))
              (.node
                (.leaf (⟨1, 3, 0, 9, -8, 3, 3, -3, 1⟩, [false, false, false, true, false, true, false, true, false], [true, false, false, true, true, true, true, true, true]))
                (.leaf (⟨1, 3, 0, -9, 1, 3, -3, 0, 1⟩, [false, false, true, true, true, true, false, false], [true, false, false, false, true, true, true, true, false])))))
          (.node
            (.node
              (.leaf (⟨-8, -15, -3, 9, 19, 3, 3, 6, 1⟩, [true, false, false, true, true, false, false, true], [true, true, true, true, false, true, false, true, true]))
              (.node
                (.leaf (⟨10, 0, 3, 9, 1, 3, 3, 0, 1⟩, [false, false, true, true, false, false, false, true], [false, false, true, true, false, false, true, true, false]))
                (.leaf (⟨19, 9, -3, -15, -8, 3, -6, -3, 1⟩, [false, false, true, true, true, false, true, true, true], [true, true, true, false, false, true, true, true, true]))))
            (.node
              (.leaf (⟨19, -15, 6, 0, 1, 0, 3, -3, 1⟩, [false, false, true, false, true, false, false, true], [false, false, true, false, true, true, false, true, true]))
              (.node
                (.leaf (⟨1, 0, 0, -3, -8, -3, 0, 3, 1⟩, [false, true, false, false, true, false, true, true, false], [false, true, true, false, true, true, false, true, false]))
                (.leaf (⟨-8, -15, 3, 0, 1, 0, -3, -6, 1⟩, [false, false, false, false, false, false, true, true, true], [false, true, false, false, false, true, true, false]))))))
        (.node
          (.node
            (.node
              (.leaf (⟨-17, 18, 6, 0, 1, 0, -3, 3, 1⟩, [false, true, true, true, true, false, true, false], [true, false, false, false, true, true, true, true, false]))
              (.leaf (⟨1, 3, 0, 0, 19, 3, 0, 6, 1⟩, [true, true, true, false, true, false, false, false], [true, true, true, true, true, false, true, false])))
            (.node
              (.leaf (⟨1, 3, 0, 0, 1, 0, 0, 6, 1⟩, [false, false, false, false, true, false, true, false], [false, true, true, true, true, true, true, false]))
              (.node
                (.leaf (⟨1, 3, 6, 0, 1, 3, 0, 0, 1⟩, [false, false, false, false, false, true, false, false], [false, false, true, false, false, true, true, true, true]))
                (.leaf (⟨19, 0, 3, 3, 1, 0, 6, 0, 1⟩, [false, true, false, false, false, true, true, true, true], [true, true, true, true, false, true, true, true, false])))))
          (.node
            (.node
              (.leaf (⟨1, 3, 0, -9, -8, 3, -3, -3, 1⟩, [false, false, false, true, false, false, true, true, true], [false, true, false, false, false, false, true, false]))
              (.node
                (.leaf (⟨19, -15, -6, 0, 1, 0, -3, 3, 1⟩, [false, true, true, true, false, true, true, true, false], [true, true, true, true, true, false, true, false]))
                (.leaf (⟨-8, -15, 3, 9, 19, -3, -3, -6, 1⟩, [false, false, false, false, false, true, true, true, true], [false, true, true, false, false, false, false, false]))))
            (.node
              (.leaf (⟨-8, -6, 3, 9, 10, -3, -3, -3, 1⟩, [false, false, false, true, true, true, false, true, true], [false, false, false, true, true, true, true, true, false]))
              (.node
                (.leaf (⟨-8, 3, 3, 9, 1, -3, -3, 0, 1⟩, [false, true, true, false, true, false, true, false], [true, false, true, false, true, true, false, false]))
                (.leaf (⟨1, 3, 0, 0, 19, -3, 0, -6, 1⟩, [false, false, true, false, true, true, false, true, true], [false, true, true, false, true, true, false, false]))))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf (⟨1, 3, 0, -9, -17, -3, 3, 6, 1⟩, [false, true, true, false, true, false, true, true, true], [true, true, true, true, true, true, false, true, false]))
              (.leaf (⟨1, 12, -3, 0, 10, -3, 0, -3, 1⟩, [false, false, false, false, false, false, true, true, true], [false, true, false, false, true, false, false, false])))
            (.node
              (.leaf (⟨1, 3, -3, 0, 1, -3, 0, 0, 1⟩, [false, false, false, false, false, true, false, false], [true, true, false, false, false, false, true, false]))
              (.node
                (.leaf (⟨-8, -9, -3, 15, 19, 6, 3, 3, 1⟩, [true, false, false, false, false, true, false, true, false], [true, true, false, true, true, true, true, false]))
                (.leaf (⟨10, -6, -3, 9, -8, -3, -3, 3, 1⟩, [false, true, true, true, true, false, true, false], [true, true, false, true, false, false, false, false])))))
          (.node
            (.node
              (.leaf (⟨-8, 9, 3, -15, 19, 6, -3, 3, 1⟩, [false, false, false, false, true, false, true, true, false], [false, false, false, true, true, false, false, false]))
              (.node
                (.leaf (⟨1, 0, 0, -3, 1, 0, 6, -3, 1⟩, [true, false, false, true, true, false, true, true, true], [true, true, true, false, false, true, false, true, true]))
                (.leaf (⟨1, 3, -3, 0, 1, 0, 0, -3, 1⟩, [false, false, true, false, true, true, false, true, false], [true, false, true, true, true, false, true, true, true]))))
            (.node
              (.leaf (⟨1, -6, 0, 0, 1, 0, 3, 3, 1⟩, [false, false, true, true, true, true, true, false], [true, true, true, true, false, false, true, true, true]))
              (.node
                (.leaf (⟨-8, -9, 3, -15, -17, 6, -3, -3, 1⟩, [false, false, true, true, false, true, false, true, true], [true, false, true, true, false, false, true, false]))
                (.leaf (⟨1, 0, 3, 0, 1, 6, 0, 0, 1⟩, [false, false, true, false, true, false, true, true, false], [true, true, false, false, false, false, true, true, false]))))))
        (.node
          (.node
            (.node
              (.leaf (⟨10, -9, 3, 0, 1, 0, 3, -3, 1⟩, [false, false, false, true, false, true, true, false], [true, false, false, false, true, true, false, true, false]))
              (.leaf (⟨10, -9, 3, 9, -8, 3, 3, -3, 1⟩, [false, false, false, false, true, true, false, false], [true, false, true, true, false, true, false, true, false])))
            (.node
              (.leaf (⟨1, 0, 0, -18, -17, 6, -3, -3, 1⟩, [false, true, false, false, false, true, false, false], [true, true, true, false, true, true, true, false]))
              (.node
                (.leaf (⟨1, 0, 0, 3, 1, 6, 0, 0, 1⟩, [false, true, false, true, true, false, true, false], [true, true, false, false, true, false, true, true, true]))
                (.leaf (⟨1, 0, -3, -3, 1, 6, 0, 0, 1⟩, [true, false, true, false, true, true, true, true, false], [true, true, true, false, false, true, false, true, true])))))
          (.node
            (.node
              (.leaf (⟨1, 0, -3, 0, 1, 6, 0, 0, 1⟩, [true, false, false, true, true, true, false, false], [true, true, false, true, false, false, true, false]))
              (.node
                (.leaf (⟨10, 3, -3, 0, 1, 0, -3, -3, 1⟩, [true, false, false, false, true, false, false, false], [true, true, true, false, true, false, true, true, false]))
                (.leaf (⟨1, 6, 0, -9, 10, -3, 3, -3, 1⟩, [false, false, false, false, true, false, false, false], [true, false, true, true, false, true, true, false]))))
            (.node
              (.leaf (⟨10, -9, 3, 6, -8, 3, 3, -3, 1⟩, [true, false, false, false, false, false, false, false], [true, false, true, false, false, true, false, true, false]))
              (.node
                (.leaf (⟨1, -9, 3, 0, -8, 3, 0, -3, 1⟩, [false, false, true, false, false, true, true, true, false], [true, true, true, true, false, true, true, true, false]))
                (.leaf (⟨1, 0, 3, -6, 1, 3, 0, 0, 1⟩, [false, true, false, false, false, true, false, true, false], [false, true, false, false, true, false, true, false])))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf (⟨1, 0, 3, -3, 1, -3, 0, 0, 1⟩, [false, true, false, true, true, true, true, true, false], [false, true, false, true, true, true, true, true, true]))
              (.leaf (⟨19, 0, 3, 15, 1, 3, 6, 0, 1⟩, [false, false, true, false, true, false, false, true], [false, false, true, true, false, true, false, false])))
            (.node
              (.leaf (⟨-17, 0, 3, -18, 1, 3, -6, 0, 1⟩, [true, false, true, false, false, true, false, true, false], [true, true, false, false, false, false, false, false]))
              (.node
                (.leaf (⟨1, 0, 3, 3, 1, 3, 0, 0, 1⟩, [false, false, false, true, false, false, false, false], [false, true, false, true, true, false, true, true, false]))
                (.leaf (⟨1, -3, 0, 9, 1, -3, -3, 0, 1⟩, [false, false, false, true, true, true, true, false], [false, true, true, true, false, true, true, true, false])))))
          (.node
            (.node
              (.leaf (⟨1, 9, 3, -6, 10, 3, 0, 3, 1⟩, [false, false, true, false, false, true, false, false], [true, true, true, false, false, true, true, false]))
              (.node
                (.leaf (⟨1, 0, 0, 0, -17, 3, 0, -6, 1⟩, [false, false, true, true, true, false, true, true, true], [true, true, true, true, false, true, false, false]))
                (.leaf (⟨1, 0, 0, -3, -8, 3, -3, -3, 1⟩, [true, false, false, true, true, false, true, true, false], [true, false, true, false, false, false, false, false]))))
            (.node
              (.leaf (⟨1, 0, 0, -18, 1, 3, -6, 0, 1⟩, [true, false, false, true, true, false, false, false], [true, true, false, false, true, false, true, false]))
              (.node
                (.leaf (⟨1, -3, 0, 0, 1, 0, -3, 6, 1⟩, [false, true, false, false, true, true, true, true, false], [true, true, false, false, true, true, false, true, false]))
                (.leaf (⟨1, 0, 0, -3, 1, 3, -3, 0, 1⟩, [false, false, false, false, true, false, true, true, false], [false, false, true, true, false, true, false, true, true]))))))
        (.node
          (.node
            (.node
              (.leaf (⟨1, 0, 0, 6, 10, 3, 3, 3, 1⟩, [false, true, false, false, true, true, true, true, true], [true, false, true, false, true, true, true, true, true]))
              (.leaf (⟨1, 0, 0, -12, 10, 3, -3, 3, 1⟩, [true, false, false, false, false, true, true, true, true], [true, true, true, true, false, true, true, true, true])))
            (.node
              (.leaf (⟨-17, 9, -3, 15, -8, 3, 6, -3, 1⟩, [false, false, true, true, true, false, true, true, true], [false, false, true, true, true, true, false, true, false]))
              (.node
                (.leaf (⟨1, 0, 0, -9, 10, 3, -3, 3, 1⟩, [false, false, true, true, false, true, true, false], [true, false, false, false, false, true, true, true, true]))
                (.leaf (⟨1, 18, -3, 0, -17, 3, 0, -6, 1⟩, [true, false, false, true, false, true, false, false], [true, false, true, false, true, true, true, false])))))
          (.node
            (.node
              (.leaf (⟨10, 9, -3, -9, -8, 3, -3, -3, 1⟩, [false, false, false, true, true, true, false, false], [true, false, false, true, false, true, true, false]))
              (.node
                (.leaf (⟨-8, 0, -3, 3, 1, 3, 3, 0, 1⟩, [false, false, true, false, true, false, true, true, true], [false, true, false, true, false, false, true, true, false]))
                (.leaf (⟨1, 0, -3, -3, 1, 3, 0, 0, 1⟩, [false, false, true, true, true, true, false, true, false], [true, false, false, false, true, false, true, true, false]))))
            (.node
              (.leaf (⟨-8, -15, -3, 0, 1, 0, 3, 6, 1⟩, [false, false, false, false, false, true, true, false], [false, true, false, true, false, false, true, true, false]))
              (.node
                (.leaf (⟨19, 0, -3, -15, 1, 3, -6, 0, 1⟩, [false, false, true, true, true, true, false, false], [true, true, false, false, false, true, false, true, true]))
                (.leaf (⟨-8, -9, -3, 6, 10, 3, 3, 3, 1⟩, [false, false, true, false, false, false, true, true, false], [false, true, false, true, false, true, false, true, true])))))))))

def ravelQ1 : BTree Entry :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf (⟨1, 0, -6, -3, 1, 3, 0, 0, 1⟩, [false, true, false, true, true, false, false, false], [true, false, false, true, true, false, true, false]))
              (.leaf (⟨1, -9, -3, 0, -8, -3, 0, 3, 1⟩, [false, false, true, false, false, false, true, true, true], [true, false, true, true, false, true, true, false])))
            (.node
              (.leaf (⟨1, 3, 0, -9, -17, 3, -3, -6, 1⟩, [false, false, true, true, false, true, true, false], [true, false, true, false, true, false, true, true, true]))
              (.node
                (.leaf (⟨1, 0, 9, 0, 1, 0, 0, 0, 1⟩, [false, false, false, false, true, false, false, true], [true, true, false, true, true, false, false, false]))
                (.leaf (⟨10, 0, 3, 3, 1, 3, 3, 0, 1⟩, [false, false, true, false, false, true, true, true, true], [false, true, false, false, false, true, false, true, true])))))
          (.node
            (.node
              (.leaf (⟨-8, -9, 3, -3, 1, 0, -3, -3, 1⟩, [false, true, false, true, true, true, false, true, true], [true, true, false, true, true, false, false, true]))
              (.node
                (.leaf (⟨10, 0, 3, -6, 1, 0, 3, 0, 1⟩, [false, false, true, false, true, true, true, true, true], [true, true, true, false, false, false, true, true, true]))
                (.leaf (⟨19, 0, 3, -3, 1, 0, 6, 0, 1⟩, [true, true, true, false, false, true, true, false], [true, true, true, true, true, true, true, true, false]))))
            (.node
              (.leaf (⟨-17, 0, 3, 0, 1, 0, -6, 0, 1⟩, [false, false, true, true, false, false, true, false], [false, true, true, false, false, false, false, false]))
              (.node
                (.leaf (⟨10, 9, 3, 0, 1, 0, 3, 3, 1⟩, [true, true, false, true, false, true, true, true, false], [true, true, true, true, false, false, false, true]))
                (.leaf (⟨1, 9, 3, 0, 1, 0, 0, 3, 1⟩, [false, true, true, false, false, false, true, true, true], [true, false, true, false, false, false, false, true]))))))
        (.node
          (.node
            (.node
              (.leaf (⟨1, 0, 0, 0, 19, -6, 0, -3, 1⟩, [false, true, true, true, true, true, false, true, true], [true, true, false, false, false, true, false, false]))
              (.leaf (⟨1, 0, 0, -9, 1, 3, -3, 0, 1⟩, [false, false, true, true, true, false, true, true, false], [true, false, true, true, false, false, false, true])))
            (.node
              (.leaf (⟨-8, 0, 3, -15, 1, 6, -3, 0, 1⟩, [false, false, true, false, false, true, false, false], [false, false, true, false, false, true, true, true, false]))
              (.node
                (.leaf (⟨1, 0, 0, 3, -8, -3, -3, 3, 1⟩, [false, true, true, true, true, true, true, true, false], [true, true, false, true, false, false, true, true, false]))
                (.leaf (⟨10, -6, 3, 9, -8, 3, 3, -3, 1⟩, [false, false, false, false, true, true, false, false], [false, false, false, true, false, false, true, true, false])))))
          (.node
            (.node
              (.leaf (⟨1, 0, 0, 6, 1, 0, 0, -3, 1⟩, [false, true, true, false, true, true, true, false], [true, true, true, false, false, true, false, false]))
              (.node
                (.leaf (⟨1, 0, 0, 0, 1, 0, 9, 0, 1⟩, [false, true, false, false, true, true, false, false], [true, false, false, true, false, false, true, true, false]))
                (.leaf (⟨1, 0, 0, 0, 1, 0, -3, 0, 1⟩, [false, false, false, false, true, false, true, false], [true, true, true, false, true, false, true, false]))))
            (.node
              (.leaf (⟨1, 0, 0, 0, 1, 0, -9, 0, 1⟩, [true, true, false, false, true, false, false, true], [true, true, true, true, true, false, false, false]))
              (.node
                (.leaf (⟨1, 0, 0, 0, 1, 0, -6, 3, 1⟩, [false, true, false, false, true, true, true, false], [false, true, false, true, false, false, false, false]))
                (.leaf (⟨1, 0, 0, 3, 1, 0, 6, 3, 1⟩, [false, false, false, true, false, false, false, false], [true, true, true, false, true, true, false, false])))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf (⟨1, 0, 0, 0, 1, 0, -3, 6, 1⟩, [true, false, false, false, true, true, true, true, true], [true, false, false, true, true, true, true, true, false]))
              (.leaf (⟨10, 9, -3, -6, 1, 0, -3, -3, 1⟩, [false, false, false, true, false, true, false, true, true], [false, true, true, false, true, true, true, true, true])))
            (.node
              (.leaf (⟨1, 9, -3, 0, 1, 0, 0, -3, 1⟩, [false, true, true, true, false, false, false, false], [true, false, false, false, true, false, true, false]))
              (.node
                (.leaf (⟨-17, 0, -3, 0, 1, 0, 6, 0, 1⟩, [false, true, true, true, false, false, true, true, false], [true, false, false, true, true, false, false, true]))
                (.leaf (⟨1, 0, -3, 0, 1, 0, 0, 0, 1⟩, [false, false, false, false, false, true, true, false], [false, false, true, false, false, true, false, true, true])))))
          (.node
            (.node
              (.leaf (⟨19, 0, -3, 3, 1, 0, -6, 0, 1⟩, [false, true, false, true, false, false, true, false], [true, true, true, true, true, true, false, false]))
              (.node
                (.leaf (⟨10, 0, -3, 6, 1, 0, -3, 0, 1⟩, [true, false, false, false, false, true, false, false], [true, true, false, false, true, false, true, true, true]))
                (.leaf (⟨-8, -9, -3, -3, 1, 0, 3, 3, 1⟩, [false, true, true, true, false, true, true, true, true], [true, false, true, true, false, true, true, true, false]))))
            (.node
              (.leaf (⟨10, -9, -3, 0, 1, 0, -3, 3, 1⟩, [false, false, false, true, true, true, false, true, false], [true, false, false, true, false, true, false, true, false]))
              (.node
                (.leaf (⟨1, 3, -6, 0, 1, -3, 0, 0, 1⟩, [false, false, false, false, false, true, false, false], [true, true, true, false, false, true, true, true, false]))
                (.leaf (⟨1, 0, 0, -3, 19, 6, 0, 3, 1⟩, [false, false, true, true, false, true, false, false], [true, true, true, false, true, true, true, true, true]))))))
        (.node
          (.node
            (.node
              (.leaf (⟨1, 0, -9, 0, 1, 0, 0, 0, 1⟩, [false, false, false, false, false, false, false, true], [true, true, false, true, false, true, true, true, true]))
              (.leaf (⟨10, 9, 3, -6, -8, -3, 3, 3, 1⟩, [false, true, true, false, false, true, false, false], [true, false, false, false, true, false, false, true])))
            (.node
              (.leaf (⟨1, 0, 3, 0, 1, 0, 0, 0, 1⟩, [false, false, false, false, false, false, true, true, true], [true, false, true, true, false, true, true, true, true]))
              (.node
                (.leaf (⟨1, 0, 6, 0, 1, -3, 0, 0, 1⟩, [false, true, false, false, false, false, true, true, false], [true, true, false, false, false, false, true, false]))
                (.leaf (⟨-8, -3, -3, -9, 1, -3, 3, 0, 1⟩, [false, true, true, false, true, false, false, true], [true, false, true, false, false, true, true, true, false])))))
          (.node
            (.node
              (.leaf (⟨-8, 15, 3, 0, 1, 0, -3, 6, 1⟩, [false, true, false, false, false, true, true, false], [true, false, true, true, false, true, true, true, true]))
              (.node
                (.leaf (⟨-8, -9, 3, 6, 10, -3, -3, -3, 1⟩, [false, true, false, false, false, true, false, false], [false, true, true, true, true, false, true, true, false]))
                (.leaf (⟨1, -9, 3, 0, 10, -3, 0, -3, 1⟩, [true, false, true, true, true, true, false, true, true], [true, true, true, false, false, false, true, false]))))
            (.node
              (.leaf (⟨1, -9, 3, 6, 10, -3, 0, -3, 1⟩, [false, true, true, true, true, false, true, true, false], [true, true, true, true, false, true, true, true, false]))
              (.node
                (.leaf (⟨-8, 0, 3, 3, 1, -3, -3, 0, 1⟩, [false, true, false, false, false, true, true, false], [false, true, true, true, true, false, true, true, true]))
                (.leaf (⟨10, 0, 3, -9, 1, -3, 3, 0, 1⟩, [false, false, true, true, false, false, false, false], [true, true, true, false, false, false, true, true, true]))))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf (⟨-17, 0, 3, 18, 1, -3, -6, 0, 1⟩, [false, true, false, true, true, true, false, true, false], [true, false, false, false, true, false, false, true]))
              (.leaf (⟨10, 0, 3, -3, 1, -3, 3, 0, 1⟩, [false, false, false, true, true, false, true, true, true], [true, true, false, false, false, false, true, false])))
            (.node
              (.leaf (⟨1, 0, 3, 6, 1, -3, 0, 0, 1⟩, [false, true, true, true, true, true, false, false], [true, false, true, false, true, false, false, true]))
              (.node
                (.leaf (⟨10, 9, 3, -9, -8, -3, 3, 3, 1⟩, [true, false, true, false, true, false, true, false], [true, false, true, true, true, true, true, false]))
                (.leaf (⟨1, 9, 3, 0, -8, -3, 0, 3, 1⟩, [false, false, false, true, true, true, false, true, true], [true, false, false, false, true, true, false, false])))))
          (.node
            (.node
              (.leaf (⟨19, 9, 3, -15, -8, -3, 6, 3, 1⟩, [false, true, true, false, false, false, false, true], [false, true, true, false, false, true, false, true, false]))
              (.node
                (.leaf (⟨1, 18, 3, 0, -17, -3, 0, 6, 1⟩, [false, false, false, true, true, true, true, true, false], [true, false, false, false, true, true, false, false]))
                (.leaf (⟨1, 0, 0, 0, 19, -3, 0, -6, 1⟩, [false, false, false, true, true, true, true, true, true], [true, false, true, true, false, false, false, false]))))
            (.node
              (.leaf (⟨-8, 9, -3, -6, 10, -3, 3, -3, 1⟩, [true, false, false, false, false, false, false, true], [true, false, true, false, false, true, false, true, true]))
              (.node
                (.leaf (⟨1, 0, 0, 3, 10, -3, -3, -3, 1⟩, [false, true, true, true, true, true, false, true, true], [true, true, false, true, true, true, false, false]))
                (.leaf (⟨1, 0, 0, -12, 10, -3, 3, -3, 1⟩, [false, true, true, false, false, true, false, true, true], [false, true, true, false, true, false, true, true, false]))))))
        (.node
          (.node
            (.node
              (.leaf (⟨1, 0, 0, 6, 10, -3, -3, -3, 1⟩, [false, true, false, false, true, false, false, false], [true, false, true, false, false, false, false, false]))
              (.leaf (⟨1, 0, 0, -9, 10, -3, 3, -3, 1⟩, [false, true, true, false, false, true, false, true, true], [false, true, true, false, true, false, true, true, true])))
            (.node
              (.leaf (⟨1, 0, 0, 9, 10, -3, -3, -3, 1⟩, [false, true, true, false, false, true, false, true, true], [true, true, true, true, false, false, true, false]))
              (.node
                (.leaf (⟨1, 0, 0, 3, 1, -3, -3, 0, 1⟩, [false, true, false, false, true, false, true, true, false], [false, true, true, false, false, true, true, true, false]))
                (.leaf (⟨1, 0, 0, -18, 1, -3, 6, 0, 1⟩, [false, false, false, true, false, true, true, true, false], [true, true, false, true, false, false, false, true])))))
          (.node
            (.node
              (.leaf (⟨1, 0, 0, 9, 1, -3, -3, 0, 1⟩, [false, true, true, false, false, true, true, true, true], [true, true, true, false, true, true, false, true, false]))
              (.node
                (.leaf (⟨1, 0, 0, -9, -8, -3, 3, 3, 1⟩, [false, false, false, false, true, false, false, false], [true, false, true, false, false, true, true, true, true]))
                (.leaf (⟨1, 0, 0, 9, -8, -3, -3, 3, 1⟩, [false, false, true, false, false, true, false, false], [false, true, true, true, false, true, false, true, true]))))
            (.node
              (.leaf (⟨1, 0, 0, 9, -8, 3, 3, -3, 1⟩, [false, false, false, false, true, true, false, false], [true, true, false, false, false, true, false, true, false]))
              (.node
                (.leaf (⟨1, 0, 0, 0, -17, -3, 0, 6, 1⟩, [false, true, true, false, false, true, false, true, false], [true, false, true, true, true, true, true, true, false]))
                (.leaf (⟨1, 9, -3, -6, 10, -3, 0, -3, 1⟩, [false, true, false, true, false, false, false, true], [true, false, false, false, false, false, false, true])))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf (⟨1, 9, -3, 0, 10, -3, 0, -3, 1⟩, [false, false, true, false, false, false, false, true], [true, false, true, true, true, false, false, true]))
              (.leaf (⟨1, 0, 6, 0, 1, 3, 0, 0, 1⟩, [false, false, true, false, false, true, true, true, true], [false, true, false, false, false, false, true, true, false])))
            (.node
              (.leaf (⟨10, 0, -3, 3, 1, -3, -3, 0, 1⟩, [true, true, false, false, false, true, true, true, false], [true, true, true, false, false, true, true, true, false]))
              (.node
                (.leaf (⟨-17, 0, -3, -18, 1, -3, 6, 0, 1⟩, [false, true, true, false, false, true, true, false], [false, true, true, true, false, true, false, true, false]))
                (.leaf (⟨1, 0, -3, 3, 1, -3, 0, 0, 1⟩, [false, false, false, true, false, false, false, false], [true, false, true, false, true, true, true, true, false])))))
          (.node
            (.node
              (.leaf (⟨-8, 0, -3, -3, 1, -3, 3, 0, 1⟩, [false, true, false, true, false, false, true, true, false], [true, true, true, true, true, true, true, true, true]))
              (.node
                (.leaf (⟨1, -9, -3, -3, -8, -3, 0, 3, 1⟩, [false, true, false, true, false, true, true, false], [true, false, false, false, false, false, true, false]))
                (.leaf (⟨10, -9, -3, 6, -8, -3, -3, 3, 1⟩, [false, true, true, true, false, true, false, true, false], [false, true, true, true, false, true, true, false]))))
            (.node
              (.leaf (⟨19, -9, -3, 15, -8, -3, -6, 3, 1⟩, [false, true, true, true, false, false, true, false], [true, false, true, true, true, true, true, true, false]))
              (.node
                (.leaf (⟨10, -9, -3, 9, -8, -3, -3, 3, 1⟩, [true, false, true, true, false, false, true, true, true], [true, true, false, true, false, false, false, false]))
                (.leaf (⟨-17, -9, -3, -15, -8, -3, 6, 3, 1⟩, [false, true, true, true, false, true, false, false], [true, false, true, true, true, true, true, true, false]))))))
        (.node
          (.node
            (.node
              (.leaf (⟨-8, -3, 3, 0, 1, 0, -3, -3, 1⟩, [true, true, false, true, false, false, true, true, true], [true, true, true, true, false, true, true, false]))
              (.leaf (⟨1, 0, -6, 0, 1, -3, 0, 0, 1⟩, [false, true, false, true, true, false, false, false], [true, true, true, false, false, true, true, true, false])))
            (.node
              (.leaf (⟨1, 3, 0, 9, -8, -3, -3, 3, 1⟩, [true, false, false, true, false, false, false, true], [true, false, false, true, true, true, false, true, true]))
              (.node
                (.leaf (⟨-8, -9, 3, 15, 19, -6, -3, -3, 1⟩, [false, true, true, false, false, true, true, true, false], [true, false, true, true, false, false, true, false]))
                (.leaf (⟨1, 0, 3, -3, 1, -6, 0, 0, 1⟩, [false, true, false, true, true, false, true, true, false], [true, true, true, false, false, true, false, true, true])))))
          (.node
            (.node
              (.leaf (⟨-8, 0, 3, 15, 1, -6, -3, 0, 1⟩, [false, true, true, false, true, false, true, true, false], [true, true, false, true, false, false, true, true, true]))
              (.node
                (.leaf (⟨-8, 9, 3, 15, -17, -6, -3, 3, 1⟩, [false, false, false, true, true, false, false, false], [false, true, false, false, true, false, true, true, false]))
                (.leaf (⟨1, 0, 0, -3, 19, -6, 0, -3, 1⟩, [false, true, true, false, true, true, true, true, true], [true, true, true, true, true, true, true, true, false]))))
            (.node
              (.leaf (⟨1, 0, 0, 0, 1, 0, 3, 0, 1⟩, [false, false, false, false, true, false, true, true, true], [true, false, false, true, true, true, false, true, false]))
              (.node
                (.leaf (⟨1, 0, 0, 0, -17, -6, 0, 3, 1⟩, [false, true, true, true, true, true, true, true, true], [true, false, true, true, false, true, false, true, true]))
                (.leaf (⟨1, 0, 0, 18, -17, -6, -3, 3, 1⟩, [false, true, true, true, false, true, false, true, true], [true, true, true, false, false, false, false, true])))))))))

def ravelQ2 : BTree Entry :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf (⟨19, -9, 3, 15, -8, 3, 6, -3, 1⟩, [false, true, false, false, false, false, true, true, true], [true, true, true, true, false, true, false, false]))
              (.leaf (⟨-8, 9, -3, -15, 19, -6, 3, -3, 1⟩, [true, false, true, false, true, false, true, true, false], [true, false, true, true, true, true, true, true, true])))
            (.node
              (.leaf (⟨-8, -9, -3, -15, -17, -6, 3, 3, 1⟩, [true, false, false, false, false, true, false, true, false], [true, false, false, false, false, true, true, true, false]))
              (.node
                (.leaf (⟨1, 0, 0, 0, 1, 0, 6, -3, 1⟩, [false, true, false, false, true, true, false, true, false], [true, false, false, true, true, false, true, true, true]))
                (.leaf (⟨-8, 9, -3, 15, -17, 6, 3, -3, 1⟩, [true, false, true, false, true, false, true, true, false], [true, true, false, false, true, false, false, false])))))
          (.node
            (.node
              (.leaf (⟨19, 0, -3, 15, 1, -3, -6, 0, 1⟩, [false, true, true, false, true, true, true, true, true], [false, true, true, true, false, true, true, true, false]))
              (.node
                (.leaf (⟨-17, -18, -6, 0, 1, 0, 3, 3, 1⟩, [true, false, true, true, true, false, true, true, false], [true, true, false, true, false, true, true, false]))
                (.leaf (⟨1, -3, 3, 0, 1, -3, 0, 0, 1⟩, [false, true, false, true, true, false, true, true, false], [true, true, false, true, false, true, true, true, true]))))
            (.node
              (.leaf (⟨1, 12, 3, 0, 10, 3, 0, 3, 1⟩, [false, false, false, false, false, true, true, false], [true, false, true, false, true, true, true, true, true]))
              (.node
                (.leaf (⟨1, 0, 0, -3, -8, -3, 3, 3, 1⟩, [false, true, false, false, true, true, true, true, true], [false, true, true, true, true, true, true, true, false]))
                (.leaf (⟨1, 0, 0, 0, 19, 3, 0, 6, 1⟩, [false, false, false, false, true, true, true, true, false], [false, false, false, true, true, false, false, true]))))))
        (.node
          (.node
            (.node
              (.leaf (⟨19, -3, -6, 0, 1, 0, -3, 0, 1⟩, [false, true, false, false, true, false, false, true], [true, true, true, true, false, false, true, true, false]))
              (.leaf (⟨1, 9, 3, 3, -8, -3, 0, 3, 1⟩, [false, true, false, false, false, true, true, true, false], [false, true, true, true, true, true, false, true, false])))
            (.node
              (.leaf (⟨1, 9, -3, 0, -8, 3, 0, -3, 1⟩, [false, false, false, true, false, true, false, false], [true, false, false, true, false, true, false, false]))
              (.node
                (.leaf (⟨10, 0, -3, -9, 1, 3, -3, 0, 1⟩, [false, false, true, true, true, true, false, true, true], [false, false, true, true, true, true, true, true, false]))
                (.leaf (⟨1, 3, -3, 0, 10, -3, 0, -3, 1⟩, [false, true, true, true, true, false, false, true], [true, false, true, true, false, false, false, false])))))
          (.node
            (.node
              (.leaf (⟨10, 6, 3, -9, -8, -3, 3, 3, 1⟩, [true, false, true, false, true, false, true, false], [true, true, false, true, false, true, true, false]))
              (.node
                (.leaf (⟨1, -3, 0, 0, 1, 0, 3, -3, 1⟩, [false, false, true, false, true, false, false, false], [true, false, true, true, true, false, true, true, true]))
                (.leaf (⟨1, -3, -3, 0, 1, 3, 0, 0, 1⟩, [false, false, true, false, false, true, true, true, true], [true, true, false, false, true, true, false, true, false]))))
            (.node
              (.leaf (⟨1, 6, 3, 0, 10, 3, 0, 3, 1⟩, [false, false, false, true, true, false, false, true], [false, true, true, true, false, false, false, true]))
              (.node
                (.leaf (⟨-8, 6, 3, -9, 10, 3, -3, 3, 1⟩, [true, true, true, false, false, true, false, true, false], [true, true, true, false, true, false, false, true]))
                (.leaf (⟨1, 3, 0, 0, 1, 0, -6, -3, 1⟩, [false, false, false, false, true, false, true, false], [false, true, false, false, true, true, true, false])))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf (⟨1, -3, 0, 9, -17, 3, 3, -6, 1⟩, [true, true, true, false, false, false, false, false], [true, true, true, true, true, true, true, false]))
              (.leaf (⟨10, 0, -3, 9, 1, -3, -3, 0, 1⟩, [false, true, true, true, false, false, true, true, true], [true, false, false, false, false, true, false, false])))
            (.node
              (.leaf (⟨1, -3, 0, 0, 1, 0, 6, -3, 1⟩, [false, false, true, false, false, true, true, false], [false, true, false, false, true, true, false, true, false]))
              (.node
                (.leaf (⟨1, 0, 0, -6, 1, 0, 0, 3, 1⟩, [false, false, true, true, true, false, false, true], [false, true, true, false, true, true, false, true, false]))
                (.leaf (⟨1, 6, 0, 0, 1, 0, 3, -3, 1⟩, [true, true, false, false, false, true, true, true, true], [true, true, false, false, true, true, false, true, true])))))
          (.node
            (.node
              (.leaf (⟨10, 6, -3, -9, -8, 3, -3, -3, 1⟩, [true, false, false, true, false, true, true, false], [true, true, false, false, true, true, true, true, true]))
              (.node
                (.leaf (⟨1, -3, 0, 0, 1, 0, -3, 3, 1⟩, [false, true, false, true, false, true, true, false], [true, true, true, false, true, false, true, true, true]))
                (.leaf (⟨1, -12, -3, 0, 10, 3, 0, 3, 1⟩, [true, false, true, false, true, true, true, true, true], [true, false, true, true, false, true, true, true, true]))))
            (.node
              (.leaf (⟨19, 15, -6, -9, -8, 3, -3, -3, 1⟩, [false, false, true, false, true, false, true, false], [false, false, true, false, true, true, false, true, false]))
              (.node
                (.leaf (⟨1, 3, 0, -9, 1, -3, 3, 0, 1⟩, [false, false, true, false, true, true, false, true, true], [false, true, true, false, true, true, false, true, false]))
                (.leaf (⟨1, 3, 3, 0, -8, -3, 0, 3, 1⟩, [false, true, true, false, true, true, true, true, false], [true, false, true, false, true, false, false, false]))))))
        (.node
          (.node
            (.node
              (.leaf (⟨1, 0, 0, -6, 10, 3, -3, 3, 1⟩, [false, false, false, false, true, false, true, true, false], [false, false, true, true, true, false, true, true, false]))
              (.leaf (⟨-17, 0, -3, 18, 1, 3, 6, 0, 1⟩, [false, false, true, true, true, true, true, true, true], [true, true, true, true, true, false, false, true])))
            (.node
              (.leaf (⟨1, 0, -3, -6, 1, -3, 0, 0, 1⟩, [false, false, false, false, true, true, false, true, true], [true, true, false, false, true, true, false, false]))
              (.node
                (.leaf (⟨1, 0, 0, 0, -17, 6, 0, -3, 1⟩, [false, false, false, true, false, false, false, true], [false, false, true, false, true, false, true, false]))
                (.leaf (⟨1, 0, 0, 0, 1, 0, 3, -6, 1⟩, [true, true, false, false, false, true, true, false], [true, true, false, true, false, true, false, true, true])))))
          (.node
            (.node
              (.leaf (⟨1, 0, -6, 3, 1, -3, 0, 0, 1⟩, [false, true, false, true, true, false, false, false], [true, true, false, false, true, false, true, true, true]))
              (.node
                (.leaf (⟨1, -3, 0, 0, 1, 0, 3, -6, 1⟩, [true, false, false, false, false, false, true, true, false], [true, true, false, false, true, true, false, true, false]))
                (.leaf (⟨-8, 15, 3, 9, -17, -3, -3, 6, 1⟩, [false, true, true, false, false, false, false, false], [true, false, false, true, false, true, true, true, true]))))
            (.node
              (.leaf (⟨1, -3, 0, 0, 1, 0, -6, 3, 1⟩, [false, true, false, false, true, true, true, false], [true, true, true, false, true, false, true, false]))
              (.node
                (.leaf (⟨1, -3, 0, 0, 1, 0, 0, 6, 1⟩, [false, false, true, false, false, true, true, false], [false, true, false, false, true, true, false, true, true]))
                (.leaf (⟨-8, 15, -3, 9, -17, 3, 3, -6, 1⟩, [true, false, false, true, true, false, false, true], [true, true, false, true, true, false, true, true, false]))))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf (⟨1, 0, 0, 3, 1, 0, -6, -3, 1⟩, [false, false, false, true, false, false, false, false], [true, true, true, false, true, false, true, true, false]))
              (.leaf (⟨1, 9, 3, 0, 10, 3, 0, 3, 1⟩, [true, false, false, false, false, true, true, false], [true, false, false, false, true, true, true, false])))
            (.node
              (.leaf (⟨1, 0, 0, 9, 10, 3, 3, 3, 1⟩, [false, false, true, true, true, false, false, false], [true, true, false, true, true, false, true, true, true]))
              (.node
                (.leaf (⟨1, -3, 0, 9, 1, 3, 3, 0, 1⟩, [false, false, true, false, true, false, false, true], [true, false, true, true, true, false, true, true, false]))
                (.leaf (⟨19, 15, -6, 0, 1, 0, -3, -3, 1⟩, [false, false, true, true, true, true, false, false], [true, true, false, true, true, true, true, true, false])))))
          (.node
            (.node
              (.leaf (⟨1, -3, -3, 0, -8, -3, 0, 3, 1⟩, [false, true, false, true, false, true, true, true, false], [false, true, true, false, true, true, true, true, false]))
              (.node
                (.leaf (⟨1, -9, 3, -3, -8, 3, 0, -3, 1⟩, [false, false, true, false, false, true, true, true, false], [false, false, true, false, true, false, false, false]))
                (.leaf (⟨-8, 9, -3, 3, 1, 0, 3, -3, 1⟩, [false, false, true, true, true, false, true, false], [false, true, true, true, false, false, false, false]))))
            (.node
              (.leaf (⟨1, -6, 0, 9, 10, 3, 3, 3, 1⟩, [false, false, false, true, false, true, false, false], [true, true, false, false, true, false, true, true, false]))
              (.node
                (.leaf (⟨-17, -15, -6, -9, -8, -3, 3, 3, 1⟩, [false, false, false, false, false, true, false, true, true], [true, false, true, true, false, true, false, true, true]))
                (.leaf (⟨-8, -15, -3, -9, -17, -3, 3, 6, 1⟩, [false, true, true, true, false, false, true, true, false], [true, false, true, false, false, true, false, false]))))))
        (.node
          (.node
            (.node
              (.leaf (⟨1, -3, 6, 0, 1, -3, 0, 0, 1⟩, [true, true, false, false, false, false, true, false], [true, true, false, false, true, true, false, true, false]))
              (.leaf (⟨10, 0, 3, 6, 1, 0, 3, 0, 1⟩, [false, false, true, true, false, false, false, true], [false, true, true, false, false, false, true, false])))
            (.node
              (.leaf (⟨19, 15, 6, -9, -8, -3, 3, 3, 1⟩, [true, false, true, true, false, true, false, true, true], [true, true, false, false, false, false, true, true, true]))
              (.node
                (.leaf (⟨-17, 18, -6, 0, 1, 0, 3, -3, 1⟩, [false, false, false, true, false, false, true, true, false], [true, false, true, true, true, false, false, false]))
                (.leaf (⟨1, 6, 0, 0, -8, 3, 0, -3, 1⟩, [false, false, false, false, true, true, true, true, true], [false, false, true, true, true, false, true, true, true])))))
          (.node
            (.node
              (.leaf (⟨-17, 15, 6, 9, -8, -3, -3, 3, 1⟩, [false, true, true, true, true, true, true, true, true], [true, true, true, false, true, false, true, true, true]))
              (.node
                (.leaf (⟨19, -3, 6, 0, 1, 0, 3, 0, 1⟩, [true, true, false, false, true, false, true, true, false], [true, true, true, true, false, true, false, true, false]))
                (.leaf (⟨1, -3, -6, 0, 1, 3, 0, 0, 1⟩, [false, false, true, false, true, true, false, false], [true, true, false, false, true, true, false, true, false]))))
            (.node
              (.leaf (⟨-8, 3, -3, 9, 1, 3, 3, 0, 1⟩, [true, false, true, false, false, false, true, false], [true, true, false, false, false, true, false, true, false]))
              (.node
                (.leaf (⟨1, 0, -6, 0, 1, 3, 0, 0, 1⟩, [false, false, true, false, true, true, false, false], [false, true, false, true, true, false, false, false]))
                (.leaf (⟨1, 0, 0, 0, 19, 6, 0, 3, 1⟩, [false, true, false, true, false, true, true, true, true], [true, false, true, true, true, true, false, true, false])))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf (⟨1, -3, 0, 0, 19, -3, 0, -6, 1⟩, [true, true, false, true, true, true, true, true, false], [true, true, true, true, false, true, false, true, false]))
              (.leaf (⟨1, 0, 0, -9, -8, 3, -3, -3, 1⟩, [false, false, false, false, false, false, true, false], [false, false, false, false, true, true, true, false])))
            (.node
              (.leaf (⟨-17, -18, 6, 0, 1, 0, -3, -3, 1⟩, [false, false, false, true, true, true, true, false], [true, true, false, false, true, true, true, true, true]))
              (.node
                (.leaf (⟨19, 3, -6, 0, 1, 0, -3, 0, 1⟩, [false, false, false, false, false, false, true, false], [false, true, true, false, true, true, false, false]))
                (.leaf (⟨1, -3, 0, 9, -8, -3, -3, 3, 1⟩, [false, false, true, true, false, false, true, true, true], [true, true, false, false, true, true, true, false])))))
          (.node
            (.node
              (.leaf (⟨1, 0, 0, 3, 1, -6, 0, 0, 1⟩, [false, true, false, true, false, false, true, true, true], [false, true, true, false, false, false, true, false]))
              (.node
                (.leaf (⟨1, -3, 0, 9, -8, 3, 3, -3, 1⟩, [true, false, false, true, false, false, false, false], [true, false, true, false, false, false, true, true, false]))
                (.leaf (⟨1, 0, 0, -18, -17, -6, 3, 3, 1⟩, [false, true, false, true, false, true, false, true, true], [false, true, false, true, true, false, false, true]))))
            (.node
              (.leaf (⟨-8, 15, -3, -9, 19, -3, 3, -6, 1⟩, [false, true, true, true, false, false, true, true, false], [true, false, false, false, true, false, true, true, true]))
              (.node
                (.leaf (⟨1, -9, -3, 0, 10, 3, 0, 3, 1⟩, [true, false, false, true, false, true, false, true, true], [true, true, false, true, true, false, true, false]))
                (.leaf (⟨1, 3, 3, 0, 1, 0, 0, 3, 1⟩, [true, false, false, true, false, true, true, true, true], [true, true, false, true, true, true, false, true, false]))))))
        (.node
          (.node
            (.node
              (.leaf (⟨-8, 6, -3, -9, 10, -3, 3, -3, 1⟩, [false, true, false, true, true, false, true, true, true], [true, false, true, true, false, true, true, false]))
              (.leaf (⟨1, 6, -3, 0, 10, -3, 0, -3, 1⟩, [false, false, false, true, true, true, true, true, true], [false, true, true, true, true, false, false, true])))
            (.node
              (.leaf (⟨-17, 0, -6, 0, 1, 0, 3, 0, 1⟩, [true, false, false, false, false, true, false, true, false], [true, false, true, false, true, false, true, true, false]))
              (.node
                (.leaf (⟨-8, -6, -3, 9, 10, 3, 3, 3, 1⟩, [false, false, false, true, false, true, false, false], [true, false, true, false, true, true, true, false]))
                (.leaf (⟨-8, 3, -3, 0, 1, 0, 3, -3, 1⟩, [true, false, false, true, true, true, false, true, false], [true, false, true, true, true, false, true, false])))))
          (.node
            (.node
              (.leaf (⟨-8, 0, 3, -3, 1, 3, -3, 0, 1⟩, [false, true, false, false, false, true, true, false], [true, true, true, true, true, false, true, true, true]))
              (.node
                (.leaf (⟨1, 0, 0, 3, 19, 6, 0, 3, 1⟩, [false, true, false, false, false, true, true, true, true], [true, true, false, false, false, true, false, true, true]))
                (.leaf (⟨1, -12, 3, 0, 10, -3, 0, -3, 1⟩, [false, false, true, false, false, true, false, true, true], [false, true, false, false, true, false, false, false]))))
            (.node
              (.leaf (⟨1, 3, 0, -9, -8, -3, 3, 3, 1⟩, [false, false, true, false, false, false, false, false], [true, false, false, true, false, true, true, true, false]))
              (.node
                (.leaf (⟨1, -18, -3, 0, -17, -3, 0, 6, 1⟩, [false, false, true, false, false, false, true, true, true], [false, true, false, true, true, false, true, true, true]))
                (.leaf (⟨1, 0, 0, -3, 10, -3, 3, -3, 1⟩, [true, false, false, false, false, false, true, true, false], [true, true, false, false, false, true, false, false])))))))))

def ravelQ3 : BTree Entry :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf (⟨-8, 9, 3, -6, 10, 3, -3, 3, 1⟩, [false, false, true, false, false, true, false, false], [true, true, true, false, false, false, false, true]))
              (.leaf (⟨1, 0, 6, 3, 1, 3, 0, 0, 1⟩, [false, true, false, false, false, false, true, true, false], [false, true, true, false, false, false, true, false])))
            (.node
              (.leaf (⟨1, 0, 3, 0, 1, -6, 0, 0, 1⟩, [true, true, false, false, false, false, false, true], [true, true, true, false, true, true, false, true, true]))
              (.node
                (.leaf (⟨1, 0, 6, -3, 1, -3, 0, 0, 1⟩, [false, false, true, false, true, true, true, true, true], [false, true, false, false, false, false, true, true, false]))
                (.leaf (⟨10, 3, 3, 0, 1, 0, 3, 3, 1⟩, [true, false, true, false, true, true, false, true, false], [true, true, true, false, true, true, false, false])))))
          (.node
            (.node
              (.leaf (⟨1, 0, 0, 3, 19, -6, 0, -3, 1⟩, [false, true, false, true, false, false, true, false], [false, true, false, true, true, true, true, false]))
              (.node
                (.leaf (⟨-17, 15, -6, 9, -8, 3, 3, -3, 1⟩, [false, false, false, true, false, false, false, true], [true, false, true, true, true, false, true, true, true]))
                (.leaf (⟨1, -9, -3, 6, 10, 3, 0, 3, 1⟩, [false, false, true, false, false, false, true, true, false], [true, true, true, true, true, true, false, false]))))
            (.node
              (.leaf (⟨1, -3, 0, 0, 1, 0, 0, -6, 1⟩, [false, true, true, true, true, true, true, false], [true, true, true, false, true, false, true, false]))
              (.node
                (.leaf (⟨19, 0, -3, -3, 1, 0, -6, 0, 1⟩, [false, true, false, true, false, false, false, true], [true, true, true, false, true, true, true, true, true]))
                (.leaf (⟨-8, 15, -3, 0, 1, 0, 3, -6, 1⟩, [false, false, true, false, false, true, false, true, true], [false, true, false, true, false, false, true, true, false]))))))
        (.node
          (.node
            (.node
              (.leaf (⟨1, 0, 0, 3, -8, 3, 3, -3, 1⟩, [false, false, true, false, false, true, false, true, false], [true, false, false, true, true, false, true, true, false]))
              (.leaf (⟨1, 0, 0, -6, 1, 0, 0, -3, 1⟩, [false, true, true, false, false, true, true, true, true], [true, false, true, true, false, false, false, true])))
            (.node
              (.leaf (⟨1, 0, 0, -3, -8, 3, 0, -3, 1⟩, [true, false, false, true, true, false, true, true, false], [true, true, false, false, true, false, false, true]))
              (.node
                (.leaf (⟨10, -6, 3, 9, 1, 3, 3, 0, 1⟩, [false, false, false, false, true, true, false, false], [true, false, true, false, false, true, true, false]))
                (.leaf (⟨1, 0, -3, 6, 1, 3, 0, 0, 1⟩, [false, true, false, true, false, true, false, true, false], [true, true, false, true, false, true, false, true, false])))))
          (.node
            (.node
              (.leaf (⟨-8, 0, -3, -15, 1, -6, 3, 0, 1⟩, [true, false, false, false, false, false, false, true], [true, false, false, false, false, false, true, false]))
              (.node
                (.leaf (⟨1, -6, 0, 0, 1, 0, 0, 0, 1⟩, [false, false, true, false, false, true, true, false], [true, true, true, false, true, false, true, false]))
                (.leaf (⟨10, 6, 3, 0, 1, 0, 3, 0, 1⟩, [true, false, false, true, false, false, true, true, true], [true, true, true, true, false, false, false, true]))))
            (.node
              (.leaf (⟨1, -3, 0, 9, -17, -3, -3, 6, 1⟩, [true, true, true, false, true, true, true, true, false], [true, true, true, true, false, false, true, false]))
              (.node
                (.leaf (⟨1, 0, 0, 0, 1, 0, 6, 3, 1⟩, [false, true, false, false, true, true, false, true, false], [true, true, true, false, true, true, false, false]))
                (.leaf (⟨1, -3, 0, -9, -8, 3, -3, -3, 1⟩, [false, false, false, false, true, true, true, false], [true, false, false, false, true, false, true, true, false])))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf (⟨19, -15, -6, 9, -8, -3, -3, 3, 1⟩, [false, false, false, false, false, true, true, true, false], [false, true, true, true, true, true, true, true, true]))
              (.leaf (⟨1, 0, 0, -6, 10, -3, 3, -3, 1⟩, [false, false, true, false, false, true, false, true, false], [false, true, false, false, true, false, false, false])))
            (.node
              (.leaf (⟨1, 0, 0, -3, 1, 6, 0, 0, 1⟩, [false, false, true, false, true, true, true, true, true], [false, true, false, true, false, false, true, true, true]))
              (.node
                (.leaf (⟨1, 0, 0, -3, 1, 0, -6, 3, 1⟩, [false, true, false, true, false, false, false, false], [true, true, true, false, false, true, false, true, true]))
                (.leaf (⟨-17, 0, 6, 0, 1, 0, -3, 0, 1⟩, [false, false, false, true, true, false, false, false], [true, false, true, true, false, false, true, false])))))
          (.node
            (.node
              (.leaf (⟨10, -6, -3, 0, 1, 0, -3, 0, 1⟩, [false, false, false, true, true, true, false, true, false], [true, true, true, false, true, false, true, false]))
              (.node
                (.leaf (⟨-8, 0, -3, 15, 1, 6, 3, 0, 1⟩, [false, false, true, false, false, false, true, true, false], [true, false, false, false, false, false, true, true, true]))
                (.leaf (⟨1, 3, 0, 0, 1, 0, 6, 3, 1⟩, [false, true, false, false, true, true, false, true, false], [true, false, false, true, false, false, true, true, true]))))
            (.node
              (.leaf (⟨1, -3, 0, -9, -8, -3, 3, 3, 1⟩, [false, true, false, true, true, true, true, true, true], [true, false, true, false, false, true, true, true, true]))
              (.node
                (.leaf (⟨1, 3, 0, 0, 1, 0, 3, 3, 1⟩, [false, false, false, false, false, true, false, false], [true, false, false, false, false, false, true, true, false]))
                (.leaf (⟨1, -6, 0, 0, 1, -3, 0, 0, 1⟩, [false, true, false, false, false, false, false, true], [true, false, true, true, true, true, false, true, true]))))))
        (.node
          (.node
            (.node
              (.leaf (⟨1, -6, 0, 0, 1, 3, 0, 0, 1⟩, [false, false, true, false, true, true, true, true, false], [true, false, false, true, false, true, false, true, true]))
              (.leaf (⟨-17, -9, 3, -15, -8, 3, -6, -3, 1⟩, [true, false, true, true, true, true, false, false], [true, true, true, true, false, true, false, false])))
            (.node
              (.leaf (⟨1, -6, -3, 0, 10, 3, 0, 3, 1⟩, [false, false, false, false, true, true, true, true, false], [true, false, true, false, true, true, true, true, false]))
              (.node
                (.leaf (⟨1, 3, -3, 0, -8, 3, 0, -3, 1⟩, [false, false, true, true, false, true, false, true, false], [true, false, true, false, true, true, false, true, true]))
                (.leaf (⟨1, 0, 0, 12, 10, 3, 3, 3, 1⟩, [false, false, true, true, false, true, true, true, true], [true, false, false, false, false, true, true, true, true])))))
          (.node
            (.node
              (.leaf (⟨1, 0, 0, 0, 1, 0, -6, -3, 1⟩, [false, true, false, false, true, true, true, false], [true, true, true, false, true, false, true, true, false]))
              (.node
                (.leaf (⟨1, 3, 3, 0, 10, 3, 0, 3, 1⟩, [false, false, false, false, true, true, true, true, false], [false, true, true, true, false, false, false, true]))
                (.leaf (⟨-17, 9, 3, 15, -8, -3, -6, 3, 1⟩, [false, true, false, true, true, true, true, true, false], [false, true, true, false, false, true, false, true, false]))))
            (.node
              (.leaf (⟨1, 0, 0, 3, 10, 3, 3, 3, 1⟩, [false, true, false, true, false, true, true, true, true], [true, true, false, false, true, true, true, true, false]))
              (.node
                (.leaf (⟨1, -6, 0, 9, 10, -3, -3, -3, 1⟩, [false, false, false, true, true, true, false, true, true], [true, true, true, true, false, false, true, true, false]))
                (.leaf (⟨19, 3, 6, 0, 1, 0, 3, 0, 1⟩, [false, false, false, false, true, false, false, false], [true, true, true, false, true, false, false, false]))))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf (⟨1, -6, 0, 0, -8, 3, 0, -3, 1⟩, [true, false, false, false, true, true, false, true, true], [true, true, true, true, false, true, false, false]))
              (.leaf (⟨-8, 9, 3, 3, 1, 0, -3, 3, 1⟩, [true, false, true, false, false, false, false, true], [true, true, false, true, true, true, false, true, true])))
            (.node
              (.leaf (⟨1, -6, 3, 0, 10, -3, 0, -3, 1⟩, [false, false, false, false, false, true, true, true, true], [false, true, false, true, true, true, false, true, true]))
              (.node
                (.leaf (⟨1, 0, 0, -3, 1, -3, 3, 0, 1⟩, [false, true, true, false, false, false, false, true], [false, true, true, true, false, true, false, false]))
                (.leaf (⟨19, 0, 3, -15, 1, -3, 6, 0, 1⟩, [false, true, false, true, true, true, true, false], [false, true, true, false, false, false, true, true, false])))))
          (.node
            (.node
              (.leaf (⟨1, 0, 0, 12, 10, -3, -3, -3, 1⟩, [false, true, true, false, false, true, false, true, true], [true, true, true, false, false, false, true, true, false]))
              (.node
                (.leaf (⟨-8, 15, 3, -9, 19, 3, -3, 6, 1⟩, [false, false, true, true, false, false, true, false], [true, true, false, true, true, true, false, true, false]))
                (.leaf (⟨1, 0, 0, -6, 1, 0, 0, 0, 1⟩, [false, false, true, false, true, true, true, true, true], [true, false, false, true, true, false, true, false]))))
            (.node
              (.leaf (⟨10, 9, 3, -6, 1, 0, 3, 3, 1⟩, [false, false, true, true, false, true, false, false], [false, true, true, false, false, true, false, false]))
              (.node
                (.leaf (⟨1, 0, -3, 0, 1, -6, 0, 0, 1⟩, [false, true, false, false, false, false, false, false], [true, false, true, true, false, true, false, false]))
                (.leaf (⟨10, 0, -3, -3, 1, 3, -3, 0, 1⟩, [false, false, true, false, true, true, false, false], [false, true, false, true, false, true, false, false]))))))
        (.node
          (.node
            (.node
              (.leaf (⟨1, 0, 0, 9, 1, 3, 3, 0, 1⟩, [false, false, false, true, false, false, true, false], [false, false, true, true, true, false, false, true]))
              (.leaf (⟨-8, -3, 3, -9, 1, 3, -3, 0, 1⟩, [false, false, false, false, true, true, false, true, false], [false, false, true, true, true, false, true, true, false])))
            (.node
              (.leaf (⟨1, -6, 0, 0, 1, 0, -3, -3, 1⟩, [false, false, false, true, false, true, true, true, true], [true, true, false, true, false, true, false, false]))
              (.node
                (.leaf (⟨1, 0, 0, 0, 1, 0, -3, -6, 1⟩, [true, false, false, true, true, true, true, false], [true, true, true, true, true, true, false, true, true]))
                (.leaf (⟨-8, 3, 3, 0, 1, 0, -3, 3, 1⟩, [false, false, true, true, false, true, true, true, false], [true, true, false, true, false, false, true, true, true])))))
          (.node
            (.node
              (.leaf (⟨1, 0, 0, 0, 1, 0, 3, 6, 1⟩, [false, false, false, true, true, false, true, false], [true, false, false, true, false, false, true, false]))
              (.node
                (.leaf (⟨1, 0, 0, 3, -8, -3, 0, 3, 1⟩, [false, true, true, false, true, true, false, true, true], [true, false, false, false, false, true, true, true, false]))
                (.leaf (⟨1, 0, 0, -3, 1, -6, 0, 0, 1⟩, [false, true, false, true, true, false, true, false], [true, false, false, true, true, false, true, false]))))
            (.node
              (.leaf (⟨10, 9, -3, -6, -8, 3, -3, -3, 1⟩, [false, false, false, true, false, true, false, true, true], [true, true, true, true, true, false, false, true]))
              (.node
                (.leaf (⟨1, -6, 0, 0, -8, -3, 0, 3, 1⟩, [true, false, false, false, false, true, false, true, true], [true, false, true, true, true, true, true, true, false]))
                (.leaf (⟨1, -9, -3, 0, 1, 0, 0, 3, 1⟩, [false, true, false, false, false, false, false, true], [true, false, true, true, false, true, true, true, false])))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf (⟨1, 3, 0, 0, 1, 0, -3, -3, 1⟩, [false, false, false, false, false, true, false, false], [false, true, false, false, true, true, true, true, false]))
              (.leaf (⟨19, 15, 6, 0, 1, 0, 3, 3, 1⟩, [false, true, true, false, false, false, true, true, false], [true, false, true, false, false, true, true, false])))
            (.node
              (.leaf (⟨1, 0, 0, 18, 1, -3, -6, 0, 1⟩, [false, true, true, false, true, false, false, false], [true, true, true, false, true, true, false, true, false]))
              (.node
                (.leaf (⟨10, -6, -3, 9, 1, -3, -3, 0, 1⟩, [true, true, false, true, false, false, false, false], [true, true, false, true, true, true, true, true, false]))
                (.leaf (⟨10, -6, 3, 0, 1, 0, 3, 0, 1⟩, [false, false, false, true, false, true, true, false], [false, false, true, false, false, true, true, false])))))
          (.node
            (.node
              (.leaf (⟨1, -18, 3, 0, -17, 3, 0, -6, 1⟩, [false, true, false, false, true, false, true, true, true], [true, true, true, false, true, false, false, true]))
              (.node
                (.leaf (⟨1, 0, 0, -9, 1, -3, 3, 0, 1⟩, [false, false, false, true, false, true, true, true, false], [true, true, true, false, false, true, false, false]))
                (.leaf (⟨1, -3, -3, 0, 10, 3, 0, 3, 1⟩, [false, false, false, true, true, false, false, true], [true, false, true, false, true, true, true, true, false]))))
            (.node
              (.leaf (⟨1, 3, 0, 0, 1, 0, -3, -6, 1⟩, [false, false, false, false, false, true, false, false], [true, true, false, true, true, true, false, false]))
              (.node
                (.leaf (⟨10, -9, 3, 6, 1, 0, 3, -3, 1⟩, [false, true, false, true, true, true, true, false], [true, false, false, false, false, false, false, false]))
                (.leaf (⟨1, 0, 0, 3, 1, 3, 3, 0, 1⟩, [false, false, true, true, true, true, false, true, false], [false, true, false, false, false, false, true, true, true]))))))
        (.node
          (.node
            (.node
              (.leaf (⟨1, 0, 0, 6, 1, 0, 0, 3, 1⟩, [false, true, true, false, true, true, false, true, true], [true, true, false, true, true, false, true, true, true]))
              (.leaf (⟨1, 9, -3, 3, -8, 3, 0, -3, 1⟩, [true, false, false, false, false, false, true, true, true], [true, true, true, true, true, false, true, true, false])))
            (.node
              (.leaf (⟨1, 6, 0, -9, 10, 3, -3, 3, 1⟩, [false, false, false, false, false, false, true, false], [true, true, true, false, false, true, false, true, false]))
              (.node
                (.leaf (⟨10, 9, -3, 0, 1, 0, -3, -3, 1⟩, [true, false, true, false, false, false, true, true, true], [true, true, true, true, false, false, false, false]))
                (.leaf (⟨1, 0, 3, 3, 1, 6, 0, 0, 1⟩, [false, false, false, true, false, false, false, false], [false, true, true, true, false, false, false, true])))))
          (.node
            (.node
              (.leaf (⟨10, -9, -3, 6, 1, 0, -3, 3, 1⟩, [false, true, true, true, false, true, true, false], [true, true, false, false, false, true, false, true, true]))
              (.node
                (.leaf (⟨1, 6, 0, 0, -8, -3, 0, 3, 1⟩, [false, false, true, false, false, false, true, false], [false, true, true, false, false, true, false, true, false]))
                (.leaf (⟨1, 3, 0, 0, 1, 0, 0, -6, 1⟩, [false, true, false, false, true, true, false, true, true], [true, false, false, true, false, false, true, true, true]))))
            (.node
              (.leaf (⟨1, 0, 0, 18, 1, 3, 6, 0, 1⟩, [false, false, false, true, false, false, true, false], [false, false, true, true, true, false, false, false]))
              (.node
                (.leaf (⟨1, -9, 3, 0, 1, 0, 0, -3, 1⟩, [false, false, true, false, true, true, true, true, false], [false, true, false, true, true, true, false, true, true]))
                (.leaf (⟨1, 0, -3, 3, 1, -6, 0, 0, 1⟩, [false, false, false, true, false, false, false, false], [false, true, true, true, true, false, false, true])))))))))

/-- Balanced binary tree containing all 352 ravel witnesses in `Γ(3)`. -/
def ravelTree : BTree Entry :=
  .node (.node ravelQ0 ravelQ1) (.node ravelQ2 ravelQ3)

theorem ravelQ0_ok : checkTree ravelTree ravelQ0 = true := by decide +kernel
theorem ravelQ1_ok : checkTree ravelTree ravelQ1 = true := by decide +kernel
theorem ravelQ2_ok : checkTree ravelTree ravelQ2 = true := by decide +kernel
theorem ravelQ3_ok : checkTree ravelTree ravelQ3 = true := by decide +kernel

theorem ravelTree_check : checkTree ravelTree ravelTree = true := by
  change (checkTree ravelTree ravelQ0 && checkTree ravelTree ravelQ1) &&
    (checkTree ravelTree ravelQ2 && checkTree ravelTree ravelQ3) = true
  rw [ravelQ0_ok, ravelQ1_ok, ravelQ2_ok, ravelQ3_ok]
  rfl

theorem ravelTree_nonempty : ravelTree.isNonempty = true := by decide +kernel

end HigherRank.Ravel
end
