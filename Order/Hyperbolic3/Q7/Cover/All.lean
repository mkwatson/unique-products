/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverSound
public import Order.Hyperbolic3.Q7.ReduceC

import Order.Hyperbolic3.Q7.Cover.S00
import Order.Hyperbolic3.Q7.Cover.S01
import Order.Hyperbolic3.Q7.Cover.S02
import Order.Hyperbolic3.Q7.Cover.S03
import Order.Hyperbolic3.Q7.Cover.S04
import Order.Hyperbolic3.Q7.Cover.S05
import Order.Hyperbolic3.Q7.Cover.S06
import Order.Hyperbolic3.Q7.Cover.S07
import Order.Hyperbolic3.Q7.Cover.S08
import Order.Hyperbolic3.Q7.Cover.S09
import Order.Hyperbolic3.Q7.Cover.S10
import Order.Hyperbolic3.Q7.Cover.S11
import Order.Hyperbolic3.Q7.Cover.S12
import Order.Hyperbolic3.Q7.Cover.S13
import Order.Hyperbolic3.Q7.Cover.S14
import Order.Hyperbolic3.Q7.Cover.S15
import Order.Hyperbolic3.Q7.Cover.S16
import Order.Hyperbolic3.Q7.Cover.S17
import Order.Hyperbolic3.Q7.Cover.S18
import Order.Hyperbolic3.Q7.Cover.S19
import Order.Hyperbolic3.Q7.Cover.S20
import Order.Hyperbolic3.Q7.Cover.S21
import Order.Hyperbolic3.Q7.Cover.S22
import Order.Hyperbolic3.Q7.Cover.S23
import Order.Hyperbolic3.Q7.Cover.S24
import Order.Hyperbolic3.Q7.Cover.S25
import Order.Hyperbolic3.Q7.Cover.S26
import Order.Hyperbolic3.Q7.Cover.S27
import Order.Hyperbolic3.Q7.Cover.S28
import Order.Hyperbolic3.Q7.Cover.S29
import Order.Hyperbolic3.Q7.Cover.S30
import Order.Hyperbolic3.Q7.Cover.S31
import Order.Hyperbolic3.Q7.Cover.S32
import Order.Hyperbolic3.Q7.Cover.S33
import Order.Hyperbolic3.Q7.Cover.S34
import Order.Hyperbolic3.Q7.Cover.S35
import Order.Hyperbolic3.Q7.Cover.S36
import Order.Hyperbolic3.Q7.Cover.S37
import Order.Hyperbolic3.Q7.Cover.S38
import Order.Hyperbolic3.Q7.Cover.S39
import Order.Hyperbolic3.Q7.Cover.S40
import Order.Hyperbolic3.Q7.Cover.S41
import Order.Hyperbolic3.Q7.Cover.S42
import Order.Hyperbolic3.Q7.Cover.S43
import Order.Hyperbolic3.Q7.Cover.S44
import Order.Hyperbolic3.Q7.Cover.S45
import Order.Hyperbolic3.Q7.Cover.S46
import Order.Hyperbolic3.Q7.Cover.S47
import Order.Hyperbolic3.Q7.Cover.S48
import Order.Hyperbolic3.Q7.Cover.S49
import Order.Hyperbolic3.Q7.Cover.S50
import Order.Hyperbolic3.Q7.Cover.S51
import Order.Hyperbolic3.Q7.Cover.S52
import Order.Hyperbolic3.Q7.Cover.S53
import Order.Hyperbolic3.Q7.Cover.S54
import Order.Hyperbolic3.Q7.Cover.S55
import Order.Hyperbolic3.Q7.Cover.S56
import Order.Hyperbolic3.Q7.Cover.S57
import Order.Hyperbolic3.Q7.Cover.S58
import Order.Hyperbolic3.Q7.Cover.S59
import Order.Hyperbolic3.Q7.Cover.S60
import Order.Hyperbolic3.Q7.Cover.S61
import Order.Hyperbolic3.Q7.Cover.S62
import Order.Hyperbolic3.Q7.Cover.S63

/-!
# Assembly of the 64-shard depth-2 cover certificate at `g = C`

Combines all `64` kernel-verified shards `Depth1.Cover.S00 .. S63` (`815` subtrees,
`5459` verified leaves: `1173` depth-1, `4286` depth-2, `2389` pruned) to prove
`Depth1.Cover.All.rootBox_closed`.
-/

@[expose] public section

namespace Depth1.Cover.All

open Complex UPMech UPMech.SL2 Depth1 Depth1.Orbit Depth1.CoverCheck Depth1.CoverSound
  Depth1.ReduceC
open Depth1.Approx (S)

private abbrev BoxClosed (b : Box4) : Prop :=
  letI := Classical.decEq q7Group
  ∀ (w : ℂ) (r s : ℝ), b.Mem w r s → ReducedBad w r s →
    PeakClosedDepth (sl2Pairing q7Group)
      (1, (r : ℂ) * weierU s) (w / ((r : ℂ) * weierU s), 1) 2 {1, gC} {1, gC}

private lemma ofCheck {b : Box4} {t : CoverTree} (h : checkTree b t = true) : BoxClosed b :=
  fun _ _ _ hmem hred ↦ checkTree_sound h hmem hred

private lemma sp0 {wrl wrh wil wih rl rh sl sh : ℤ} (mid : ℤ)
    (hl : BoxClosed ⟨wrl, mid, wil, wih, rl, rh, sl, sh⟩)
    (hr : BoxClosed ⟨mid, wrh, wil, wih, rl, rh, sl, sh⟩) :
    BoxClosed ⟨wrl, wrh, wil, wih, rl, rh, sl, sh⟩ := by
  intro w r s hmem hred
  by_cases h : (S : ℝ) * w.re ≤ (mid : ℝ)
  · exact hl w r s ⟨hmem.1, h, hmem.2.2⟩ hred
  · exact hr w r s ⟨le_of_not_ge h, hmem.2.1, hmem.2.2⟩ hred

private lemma sp1 {wrl wrh wil wih rl rh sl sh : ℤ} (mid : ℤ)
    (hl : BoxClosed ⟨wrl, wrh, wil, mid, rl, rh, sl, sh⟩)
    (hr : BoxClosed ⟨wrl, wrh, mid, wih, rl, rh, sl, sh⟩) :
    BoxClosed ⟨wrl, wrh, wil, wih, rl, rh, sl, sh⟩ := by
  intro w r s hmem hred
  by_cases h : (S : ℝ) * w.im ≤ (mid : ℝ)
  · exact hl w r s ⟨hmem.1, hmem.2.1, hmem.2.2.1, h, hmem.2.2.2.2⟩ hred
  · exact hr w r s ⟨hmem.1, hmem.2.1, le_of_not_ge h, hmem.2.2.2.1, hmem.2.2.2.2⟩ hred

private lemma sp2 {wrl wrh wil wih rl rh sl sh : ℤ} (mid : ℤ)
    (hl : BoxClosed ⟨wrl, wrh, wil, wih, rl, mid, sl, sh⟩)
    (hr : BoxClosed ⟨wrl, wrh, wil, wih, mid, rh, sl, sh⟩) :
    BoxClosed ⟨wrl, wrh, wil, wih, rl, rh, sl, sh⟩ := by
  intro w r s hmem hred
  by_cases h : (S : ℝ) * r ≤ (mid : ℝ)
  · exact hl w r s ⟨hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.1,
      hmem.2.2.2.2.1, h, hmem.2.2.2.2.2.2⟩ hred
  · exact hr w r s ⟨hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.1,
      le_of_not_ge h, hmem.2.2.2.2.2.1, hmem.2.2.2.2.2.2⟩ hred

private lemma sp3 {wrl wrh wil wih rl rh sl sh : ℤ} (mid : ℤ)
    (hl : BoxClosed ⟨wrl, wrh, wil, wih, rl, rh, sl, mid⟩)
    (hr : BoxClosed ⟨wrl, wrh, wil, wih, rl, rh, mid, sh⟩) :
    BoxClosed ⟨wrl, wrh, wil, wih, rl, rh, sl, sh⟩ := by
  intro w r s hmem hred
  by_cases h : (S : ℝ) * s ≤ (mid : ℝ)
  · exact hl w r s ⟨hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.1,
      hmem.2.2.2.2.1, hmem.2.2.2.2.2.1, hmem.2.2.2.2.2.2.1, h⟩ hred
  · exact hr w r s ⟨hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.1,
      hmem.2.2.2.2.1, hmem.2.2.2.2.2.1, le_of_not_ge h, hmem.2.2.2.2.2.2.2⟩ hred

private lemma k_0 :
    BoxClosed ⟨-1000000, -500000, -1000000, -500000, 690000, 1035000, -1000000, 0⟩ :=
  (sp3 (-500000)
    (sp2 (862500)
      (ofCheck S53.sub_9)
      (sp0 (-750000)
        (ofCheck S26.sub_10)
        (sp1 (-750000)
          (ofCheck S52.sub_11)
          (sp3 (-750000) (ofCheck S05.sub_12) (ofCheck S48.sub_13)))))
    (sp2 (862500)
      (ofCheck S04.sub_14)
      (sp0 (-750000)
        (sp1 (-750000)
          (ofCheck S20.sub_15)
          (sp3 (-250000) (ofCheck S19.sub_16) (ofCheck S36.sub_17)))
        (sp1 (-750000)
          (ofCheck S26.sub_18)
          (sp3 (-250000)
            (sp2 (948750) (ofCheck S06.sub_19) (ofCheck S41.sub_20))
            (sp2 (948750)
              (ofCheck S63.sub_21)
              (sp0 (-625000) (ofCheck S49.sub_22) (ofCheck S56.sub_23))))))))

private lemma k_1 :
    BoxClosed ⟨-1000000, -500000, -500000, 0, 690000, 1035000, -1000000, -500000⟩ :=
  (sp2 (862500)
    (sp0 (-750000)
      (ofCheck S35.sub_24)
      (sp1 (-250000)
        (ofCheck S59.sub_25)
        (sp3 (-750000)
          (ofCheck S23.sub_26)
          (sp2 (776250) (ofCheck S51.sub_27) (ofCheck S41.sub_28)))))
    (sp0 (-750000)
      (sp1 (-250000)
        (sp3 (-750000)
          (ofCheck S17.sub_29)
          (sp2 (948750) (ofCheck S50.sub_30) (ofCheck S33.sub_31)))
        (sp3 (-750000)
          (ofCheck S42.sub_32)
          (sp2 (948750) (ofCheck S30.sub_33) (ofCheck S25.sub_34))))
      (sp1 (-250000)
        (sp3 (-750000) (ofCheck S14.sub_35) (ofCheck S52.sub_36))
        (sp3 (-750000)
          (ofCheck S22.sub_37)
          (sp2 (948750)
            (ofCheck S50.sub_38)
            (sp0 (-625000) (ofCheck S27.sub_39) (ofCheck S33.sub_40)))))))

private lemma k_2 : BoxClosed ⟨-750000, -500000, -250000, 0, 690000, 862500, -500000, 0⟩ :=
  (sp3 (-250000)
    (sp2 (776250)
      (sp0 (-625000)
        (ofCheck S24.sub_48)
        (sp1 (-125000) (ofCheck S31.sub_49) (ofCheck S38.sub_50)))
      (sp0 (-625000)
        (sp1 (-125000) (ofCheck S32.sub_51) (ofCheck S62.sub_52))
        (sp1 (-125000) (ofCheck S63.sub_53) (ofCheck S25.sub_54))))
    (sp2 (776250)
      (sp0 (-625000)
        (ofCheck S16.sub_55)
        (sp1 (-125000) (ofCheck S05.sub_56) (ofCheck S41.sub_57)))
      (sp0 (-625000)
        (sp1 (-125000) (ofCheck S46.sub_58) (ofCheck S57.sub_59))
        (sp1 (-125000)
          (sp3 (-125000) (ofCheck S34.sub_60) (ofCheck S39.sub_61))
          (ofCheck S42.sub_62)))))

private lemma k_3 : BoxClosed ⟨-750000, -500000, -500000, 0, 690000, 862500, -500000, 0⟩ :=
  (sp1 (-250000)
    (sp3 (-250000)
      (sp2 (776250) (ofCheck S59.sub_42) (ofCheck S23.sub_43))
      (sp2 (776250)
        (ofCheck S11.sub_44)
        (sp0 (-625000)
          (ofCheck S49.sub_45)
          (sp1 (-375000) (ofCheck S38.sub_46) (ofCheck S26.sub_47)))))
    k_2)

private lemma k_4 : BoxClosed ⟨-1000000, -500000, -500000, 0, 690000, 862500, -500000, 0⟩ :=
  (sp0 (-750000) (ofCheck S62.sub_41) k_3)

private lemma k_5 : BoxClosed ⟨-1000000, -750000, -500000, 0, 862500, 1035000, -500000, 0⟩ :=
  (sp1 (-250000)
    (sp3 (-250000)
      (sp2 (948750)
        (ofCheck S02.sub_63)
        (sp0 (-875000)
          (ofCheck S58.sub_64)
          (sp1 (-375000) (ofCheck S40.sub_65) (ofCheck S07.sub_66))))
      (sp2 (948750)
        (sp0 (-875000) (ofCheck S53.sub_67) (ofCheck S54.sub_68))
        (sp0 (-875000)
          (ofCheck S59.sub_69)
          (sp1 (-375000) (ofCheck S53.sub_70) (ofCheck S08.sub_71)))))
    (sp3 (-250000)
      (sp2 (948750)
        (sp0 (-875000)
          (ofCheck S45.sub_72)
          (sp1 (-125000) (ofCheck S38.sub_73) (ofCheck S41.sub_74)))
        (sp0 (-875000)
          (ofCheck S47.sub_75)
          (sp1 (-125000) (ofCheck S39.sub_76) (ofCheck S54.sub_77))))
      (sp2 (948750)
        (sp0 (-875000) (ofCheck S12.sub_78) (ofCheck S41.sub_79))
        (sp0 (-875000)
          (ofCheck S61.sub_80)
          (sp1 (-125000) (ofCheck S60.sub_81) (ofCheck S15.sub_82))))))

private lemma k_6 : BoxClosed ⟨-750000, -500000, -500000, 0, 862500, 1035000, -500000, 0⟩ :=
  (sp1 (-250000)
    (sp3 (-250000)
      (sp2 (948750)
        (sp0 (-625000) (ofCheck S27.sub_83) (ofCheck S14.sub_84))
        (sp0 (-625000) (ofCheck S62.sub_85) (ofCheck S62.sub_86)))
      (sp2 (948750)
        (sp0 (-625000)
          (sp1 (-375000) (ofCheck S61.sub_87) (ofCheck S28.sub_88))
          (ofCheck S63.sub_89))
        (sp0 (-625000) (ofCheck S52.sub_90) (ofCheck S16.sub_91))))
    (sp3 (-250000)
      (sp2 (948750)
        (sp0 (-625000)
          (sp1 (-125000) (ofCheck S40.sub_92) (ofCheck S48.sub_93))
          (ofCheck S60.sub_94))
        (sp0 (-625000) (ofCheck S17.sub_95) (ofCheck S24.sub_96)))
      (sp2 (948750)
        (sp0 (-625000)
          (sp1 (-125000) (ofCheck S49.sub_97) (ofCheck S16.sub_98))
          (ofCheck S25.sub_99))
        (sp0 (-625000) (ofCheck S25.sub_100) (ofCheck S05.sub_101)))))

private lemma k_7 : BoxClosed ⟨-1000000, -500000, -500000, 0, 862500, 1035000, -500000, 0⟩ :=
  (sp0 (-750000) k_5 k_6)

private lemma k_8 : BoxClosed ⟨-1000000, -500000, -500000, 0, 690000, 1035000, -500000, 0⟩ :=
  (sp2 (862500) k_4 k_7)

private lemma k_9 : BoxClosed ⟨-1000000, -500000, -500000, 0, 690000, 1035000, -1000000, 0⟩ :=
  (sp3 (-500000) k_1 k_8)

private lemma k_10 : BoxClosed ⟨-1000000, -500000, -1000000, 0, 690000, 1035000, -1000000, 0⟩ :=
  (sp1 (-500000) k_0 k_9)

private lemma k_11 : BoxClosed ⟨-1000000, 0, -1000000, 0, 690000, 1035000, -1000000, 0⟩ :=
  (sp0 (-500000)
    k_10
    (sp1 (-500000)
      (sp3 (-500000)
        (ofCheck S21.sub_102)
        (sp2 (862500)
          (ofCheck S08.sub_103)
          (sp0 (-250000)
            (sp1 (-750000)
              (ofCheck S34.sub_104)
              (sp3 (-250000) (ofCheck S57.sub_105) (ofCheck S06.sub_106)))
            (ofCheck S25.sub_107))))
      (sp3 (-500000)
        (sp2 (862500) (ofCheck S56.sub_108) (ofCheck S36.sub_109))
        (sp2 (862500) (ofCheck S11.sub_110) (ofCheck S49.sub_111)))))

private lemma k_12 :
    BoxClosed ⟨-1000000, -500000, -1000000, -500000, 1035000, 1207500, -500000, 0⟩ :=
  (sp0 (-750000)
    (sp1 (-750000)
      (ofCheck S21.sub_116)
      (sp3 (-250000)
        (ofCheck S33.sub_117)
        (sp2 (1121250)
          (ofCheck S44.sub_118)
          (sp0 (-875000)
            (ofCheck S21.sub_119)
            (sp1 (-625000)
              (ofCheck S15.sub_120)
              (sp3 (-125000) (ofCheck S30.sub_121) (ofCheck S04.sub_122)))))))
    (sp1 (-750000)
      (ofCheck S62.sub_123)
      (sp3 (-250000)
        (sp2 (1121250) (ofCheck S50.sub_124) (ofCheck S62.sub_125))
        (sp2 (1121250)
          (sp0 (-625000) (ofCheck S60.sub_126) (ofCheck S17.sub_127))
          (sp0 (-625000) (ofCheck S53.sub_128) (ofCheck S18.sub_129))))))

private lemma k_13 :
    BoxClosed ⟨-1000000, -500000, -1000000, -500000, 1207500, 1380000, -500000, 0⟩ :=
  (sp0 (-750000)
    (sp1 (-750000)
      (ofCheck S22.sub_130)
      (sp3 (-250000)
        (sp2 (1293750) (ofCheck S32.sub_131) (ofCheck S07.sub_132))
        (sp2 (1293750)
          (sp0 (-875000)
            (ofCheck S22.sub_133)
            (sp1 (-625000) (ofCheck S13.sub_134) (ofCheck S19.sub_135)))
          (sp0 (-875000)
            (ofCheck S20.sub_136)
            (sp1 (-625000) (ofCheck S57.sub_137) (ofCheck S63.sub_138))))))
    (sp1 (-750000)
      (sp3 (-250000)
        (ofCheck S02.sub_139)
        (sp2 (1293750) (ofCheck S17.sub_140) (ofCheck S60.sub_141)))
      (sp3 (-250000)
        (sp2 (1293750) (ofCheck S42.sub_142) (ofCheck S50.sub_143))
        (sp2 (1293750)
          (sp0 (-625000) (ofCheck S20.sub_144) (ofCheck S00.sub_145))
          (ofCheck S15.sub_146)))))

private lemma k_14 :
    BoxClosed ⟨-1000000, -500000, -1000000, -500000, 1035000, 1380000, -500000, 0⟩ :=
  (sp2 (1207500) k_12 k_13)

private lemma k_15 :
    BoxClosed ⟨-1000000, -500000, -1000000, -500000, 1035000, 1380000, -1000000, 0⟩ :=
  (sp3 (-500000)
    (sp2 (1207500)
      (sp0 (-750000) (ofCheck S12.sub_112) (ofCheck S55.sub_113))
      (sp0 (-750000) (ofCheck S26.sub_114) (ofCheck S60.sub_115)))
    k_14)

private lemma k_16 :
    BoxClosed ⟨-1000000, -500000, -500000, 0, 1035000, 1207500, -1000000, -500000⟩ :=
  (sp0 (-750000)
    (sp1 (-250000)
      (sp3 (-750000)
        (ofCheck S55.sub_147)
        (sp2 (1121250)
          (ofCheck S09.sub_148)
          (sp0 (-875000) (ofCheck S41.sub_149) (ofCheck S55.sub_150))))
      (sp3 (-750000)
        (sp2 (1121250) (ofCheck S00.sub_151) (ofCheck S43.sub_152))
        (sp2 (1121250)
          (sp0 (-875000) (ofCheck S18.sub_153) (ofCheck S42.sub_154))
          (sp0 (-875000) (ofCheck S39.sub_155) (ofCheck S18.sub_156)))))
    (sp1 (-250000)
      (sp3 (-750000) (ofCheck S34.sub_157) (ofCheck S38.sub_158))
      (sp3 (-750000)
        (sp2 (1121250) (ofCheck S37.sub_159) (ofCheck S58.sub_160))
        (sp2 (1121250)
          (sp0 (-625000) (ofCheck S22.sub_161) (ofCheck S15.sub_162))
          (ofCheck S58.sub_163)))))

private lemma k_17 :
    BoxClosed ⟨-1000000, -750000, -500000, 0, 1207500, 1380000, -1000000, -500000⟩ :=
  (sp1 (-250000)
    (sp3 (-750000)
      (sp2 (1293750) (ofCheck S16.sub_164) (ofCheck S39.sub_165))
      (sp2 (1293750)
        (sp0 (-875000) (ofCheck S52.sub_166) (ofCheck S07.sub_167))
        (sp0 (-875000) (ofCheck S18.sub_168) (ofCheck S30.sub_169))))
    (sp3 (-750000)
      (sp2 (1293750)
        (sp0 (-875000) (ofCheck S47.sub_170) (ofCheck S08.sub_171))
        (ofCheck S00.sub_172))
      (sp2 (1293750)
        (sp0 (-875000) (ofCheck S01.sub_173) (ofCheck S23.sub_174))
        (sp0 (-875000) (ofCheck S06.sub_175) (ofCheck S15.sub_176)))))

private lemma k_18 :
    BoxClosed ⟨-1000000, -500000, -500000, 0, 1207500, 1380000, -1000000, -500000⟩ :=
  (sp0 (-750000)
    k_17
    (sp1 (-250000)
      (sp3 (-750000) (ofCheck S44.sub_177) (ofCheck S59.sub_178))
      (ofCheck S52.sub_179)))

private lemma k_19 :
    BoxClosed ⟨-1000000, -500000, -500000, 0, 1035000, 1380000, -1000000, -500000⟩ :=
  (sp2 (1207500) k_16 k_18)

private lemma k_20 :
    BoxClosed ⟨-1000000, -750000, -500000, -250000, 1035000, 1207500, -250000, 0⟩ :=
  (sp2 (1121250)
    (sp0 (-875000)
      (sp1 (-375000)
        (ofCheck S21.sub_186)
        (sp3 (-125000) (ofCheck S62.sub_187) (ofCheck S63.sub_188)))
      (sp1 (-375000)
        (sp3 (-125000) (ofCheck S44.sub_189) (ofCheck S51.sub_190))
        (ofCheck S36.sub_191)))
    (sp0 (-875000)
      (sp1 (-375000)
        (sp3 (-125000) (ofCheck S53.sub_192) (ofCheck S06.sub_193))
        (sp3 (-125000)
          (sp2 (1164375) (ofCheck S52.sub_194) (ofCheck S34.sub_195))
          (ofCheck S57.sub_196)))
      (sp1 (-375000) (ofCheck S21.sub_197) (ofCheck S59.sub_198))))

private lemma k_21 :
    BoxClosed ⟨-1000000, -750000, -500000, -250000, 1035000, 1207500, -500000, 0⟩ :=
  (sp3 (-250000)
    (sp2 (1121250)
      (sp0 (-875000) (ofCheck S10.sub_180) (ofCheck S53.sub_181))
      (sp0 (-875000)
        (sp1 (-375000)
          (ofCheck S43.sub_182)
          (sp3 (-375000) (ofCheck S42.sub_183) (ofCheck S43.sub_184)))
        (ofCheck S07.sub_185)))
    k_20)

private lemma k_22 :
    BoxClosed ⟨-1000000, -750000, -250000, 0, 1035000, 1207500, -500000, -250000⟩ :=
  (sp2 (1121250)
    (sp0 (-875000)
      (sp1 (-125000)
        (ofCheck S11.sub_199)
        (sp3 (-375000) (ofCheck S56.sub_200) (ofCheck S53.sub_201)))
      (sp1 (-125000)
        (sp3 (-375000) (ofCheck S31.sub_202) (ofCheck S45.sub_203))
        (ofCheck S57.sub_204)))
    (sp0 (-875000)
      (sp1 (-125000)
        (sp3 (-375000)
          (ofCheck S12.sub_205)
          (sp2 (1164375) (ofCheck S57.sub_206) (ofCheck S46.sub_207)))
        (sp3 (-375000)
          (ofCheck S13.sub_208)
          (sp2 (1164375) (ofCheck S00.sub_209) (ofCheck S47.sub_210))))
      (ofCheck S27.sub_211)))

private lemma k_23 : BoxClosed ⟨-1000000, -750000, -250000, 0, 1035000, 1207500, -500000, 0⟩ :=
  (sp3 (-250000)
    k_22
    (sp2 (1121250)
      (sp0 (-875000)
        (sp1 (-125000) (ofCheck S44.sub_212) (ofCheck S53.sub_213))
        (ofCheck S46.sub_214))
      (sp0 (-875000)
        (sp1 (-125000)
          (sp3 (-125000)
            (sp2 (1164375) (ofCheck S31.sub_215) (ofCheck S24.sub_216))
            (ofCheck S21.sub_217))
          (ofCheck S60.sub_218))
        (ofCheck S26.sub_219))))

private lemma k_24 : BoxClosed ⟨-1000000, -750000, -500000, 0, 1035000, 1207500, -500000, 0⟩ :=
  (sp1 (-250000) k_21 k_23)

private lemma k_25 : BoxClosed ⟨-750000, -500000, -500000, 0, 1035000, 1207500, -500000, 0⟩ :=
  (sp1 (-250000)
    (sp3 (-250000)
      (sp2 (1121250)
        (sp0 (-625000) (ofCheck S02.sub_220) (ofCheck S61.sub_221))
        (sp0 (-625000) (ofCheck S05.sub_222) (ofCheck S44.sub_223)))
      (sp2 (1121250)
        (sp0 (-625000) (ofCheck S22.sub_224) (ofCheck S23.sub_225))
        (sp0 (-625000) (ofCheck S24.sub_226) (ofCheck S03.sub_227))))
    (sp3 (-250000)
      (sp2 (1121250)
        (sp0 (-625000) (ofCheck S25.sub_228) (ofCheck S27.sub_229))
        (ofCheck S14.sub_230))
      (sp2 (1121250)
        (sp0 (-625000) (ofCheck S27.sub_231) (ofCheck S50.sub_232))
        (ofCheck S03.sub_233))))

private lemma k_26 : BoxClosed ⟨-1000000, -500000, -500000, 0, 1035000, 1207500, -500000, 0⟩ :=
  (sp0 (-750000) k_24 k_25)

private lemma k_27 :
    BoxClosed ⟨-1000000, -750000, -500000, -250000, 1207500, 1380000, -500000, 0⟩ :=
  (sp3 (-250000)
    (sp2 (1293750)
      (sp0 (-875000)
        (sp1 (-375000)
          (ofCheck S58.sub_234)
          (sp3 (-375000) (ofCheck S38.sub_235) (ofCheck S19.sub_236)))
        (ofCheck S26.sub_237))
      (sp0 (-875000)
        (sp1 (-375000)
          (ofCheck S53.sub_238)
          (sp3 (-375000) (ofCheck S62.sub_239) (ofCheck S27.sub_240)))
        (ofCheck S35.sub_241)))
    (sp2 (1293750)
      (sp0 (-875000)
        (sp1 (-375000) (ofCheck S51.sub_242) (ofCheck S40.sub_243))
        (ofCheck S28.sub_244))
      (sp0 (-875000)
        (sp1 (-375000)
          (ofCheck S19.sub_245)
          (sp3 (-125000) (ofCheck S28.sub_246) (ofCheck S37.sub_247)))
        (ofCheck S36.sub_248))))

private lemma k_28 : BoxClosed ⟨-1000000, -750000, -250000, 0, 1207500, 1380000, -500000, 0⟩ :=
  (sp3 (-250000)
    (sp2 (1293750)
      (sp0 (-875000)
        (sp1 (-125000)
          (sp3 (-375000)
            (sp2 (1250625) (ofCheck S32.sub_249) (ofCheck S33.sub_250))
            (sp2 (1250625) (ofCheck S34.sub_251) (ofCheck S63.sub_252)))
          (sp3 (-375000)
            (sp2 (1250625) (ofCheck S06.sub_253) (ofCheck S35.sub_254))
            (ofCheck S07.sub_255)))
        (ofCheck S29.sub_256))
      (sp0 (-875000)
        (sp1 (-125000)
          (ofCheck S38.sub_257)
          (sp3 (-375000) (ofCheck S35.sub_258) (ofCheck S00.sub_259)))
        (ofCheck S01.sub_260)))
    (sp2 (1293750)
      (sp0 (-875000)
        (sp1 (-125000)
          (ofCheck S25.sub_261)
          (sp3 (-125000) (ofCheck S39.sub_262) (ofCheck S22.sub_263)))
        (ofCheck S30.sub_264))
      (sp0 (-875000)
        (sp1 (-125000)
          (sp3 (-125000) (ofCheck S31.sub_265) (ofCheck S28.sub_266))
          (sp3 (-125000)
            (sp2 (1336875) (ofCheck S36.sub_267) (ofCheck S36.sub_268))
            (ofCheck S32.sub_269)))
        (ofCheck S04.sub_270))))

private lemma k_29 : BoxClosed ⟨-1000000, -750000, -500000, 0, 1207500, 1380000, -500000, 0⟩ :=
  (sp1 (-250000) k_27 k_28)

private lemma k_30 : BoxClosed ⟨-1000000, -500000, -500000, 0, 1207500, 1380000, -500000, 0⟩ :=
  (sp0 (-750000)
    k_29
    (sp1 (-250000)
      (sp3 (-250000)
        (ofCheck S08.sub_271)
        (sp2 (1293750) (ofCheck S38.sub_272) (ofCheck S60.sub_273)))
      (ofCheck S47.sub_274)))

private lemma k_31 : BoxClosed ⟨-1000000, -500000, -500000, 0, 1035000, 1380000, -500000, 0⟩ :=
  (sp2 (1207500) k_26 k_30)

private lemma k_32 : BoxClosed ⟨-1000000, -500000, -500000, 0, 1035000, 1380000, -1000000, 0⟩ :=
  (sp3 (-500000) k_19 k_31)

private lemma k_33 : BoxClosed ⟨-1000000, -500000, -1000000, 0, 1035000, 1380000, -1000000, 0⟩ :=
  (sp1 (-500000) k_15 k_32)

private lemma k_34 : BoxClosed ⟨-500000, 0, -1000000, -500000, 1035000, 1380000, -1000000, 0⟩ :=
  (sp3 (-500000)
    (sp2 (1207500)
      (sp0 (-250000)
        (sp1 (-750000)
          (ofCheck S25.sub_275)
          (sp3 (-750000) (ofCheck S29.sub_276) (ofCheck S08.sub_277)))
        (ofCheck S50.sub_278))
      (ofCheck S27.sub_279))
    (sp2 (1207500)
      (sp0 (-250000)
        (sp1 (-750000)
          (ofCheck S61.sub_280)
          (sp3 (-250000)
            (ofCheck S02.sub_281)
            (sp2 (1121250) (ofCheck S35.sub_282) (ofCheck S36.sub_283))))
        (ofCheck S55.sub_284))
      (sp0 (-250000)
        (sp1 (-750000)
          (ofCheck S17.sub_285)
          (sp3 (-250000) (ofCheck S45.sub_286) (ofCheck S42.sub_287)))
        (ofCheck S23.sub_288))))

private lemma k_35 : BoxClosed ⟨-500000, 0, -1000000, 0, 1035000, 1380000, -1000000, 0⟩ :=
  (sp1 (-500000) k_34 (sp3 (-500000) (ofCheck S58.sub_289) (ofCheck S35.sub_290)))

private lemma k_36 : BoxClosed ⟨-1000000, 0, -1000000, 0, 1035000, 1380000, -1000000, 0⟩ :=
  (sp0 (-500000) k_33 k_35)

private lemma k_37 : BoxClosed ⟨-1000000, 0, -1000000, 0, 690000, 1380000, -1000000, 0⟩ :=
  (sp2 (1035000) k_11 k_36)

private lemma k_38 :
    BoxClosed ⟨-1000000, -500000, -1000000, -500000, 690000, 1035000, 0, 1000000⟩ :=
  (sp3 (500000)
    (sp2 (862500)
      (ofCheck S39.sub_291)
      (sp0 (-750000)
        (sp1 (-750000)
          (ofCheck S20.sub_292)
          (sp3 (250000) (ofCheck S19.sub_293) (ofCheck S46.sub_294)))
        (sp1 (-750000)
          (ofCheck S46.sub_295)
          (sp3 (250000)
            (sp2 (948750) (ofCheck S48.sub_296) (ofCheck S01.sub_297))
            (sp2 (948750) (ofCheck S21.sub_298) (ofCheck S01.sub_299))))))
    (sp2 (862500)
      (ofCheck S58.sub_300)
      (sp0 (-750000)
        (ofCheck S11.sub_301)
        (sp1 (-750000)
          (ofCheck S54.sub_302)
          (sp3 (750000) (ofCheck S37.sub_303) (ofCheck S20.sub_304))))))

private lemma k_39 : BoxClosed ⟨-750000, -500000, -500000, 0, 690000, 862500, 0, 500000⟩ :=
  (sp1 (-250000)
    (sp3 (250000)
      (sp2 (776250)
        (ofCheck S58.sub_306)
        (sp0 (-625000) (ofCheck S51.sub_307) (ofCheck S47.sub_308)))
      (sp2 (776250)
        (ofCheck S12.sub_309)
        (sp0 (-625000) (ofCheck S47.sub_310) (ofCheck S01.sub_311))))
    (sp3 (250000)
      (sp2 (776250)
        (sp0 (-625000)
          (ofCheck S17.sub_312)
          (sp1 (-125000) (ofCheck S35.sub_313) (ofCheck S03.sub_314)))
        (sp0 (-625000) (ofCheck S25.sub_315) (ofCheck S09.sub_316)))
      (sp2 (776250)
        (sp0 (-625000) (ofCheck S56.sub_317) (ofCheck S00.sub_318))
        (sp0 (-625000) (ofCheck S51.sub_319) (ofCheck S35.sub_320)))))

private lemma k_40 : BoxClosed ⟨-1000000, -500000, -500000, 0, 690000, 862500, 0, 500000⟩ :=
  (sp0 (-750000) (ofCheck S63.sub_305) k_39)

private lemma k_41 : BoxClosed ⟨-1000000, -500000, -500000, 0, 862500, 1035000, 0, 500000⟩ :=
  (sp0 (-750000)
    (sp1 (-250000)
      (sp3 (250000)
        (sp2 (948750)
          (ofCheck S05.sub_321)
          (sp0 (-875000) (ofCheck S16.sub_322) (ofCheck S25.sub_323)))
        (sp2 (948750) (ofCheck S49.sub_324) (ofCheck S10.sub_325)))
      (sp3 (250000)
        (sp2 (948750)
          (sp0 (-875000) (ofCheck S37.sub_326) (ofCheck S26.sub_327))
          (sp0 (-875000) (ofCheck S27.sub_328) (ofCheck S28.sub_329)))
        (sp2 (948750)
          (sp0 (-875000) (ofCheck S14.sub_330) (ofCheck S45.sub_331))
          (ofCheck S58.sub_332))))
    (sp1 (-250000)
      (sp3 (250000)
        (sp2 (948750)
          (sp0 (-625000) (ofCheck S54.sub_333) (ofCheck S04.sub_334))
          (sp0 (-625000) (ofCheck S45.sub_335) (ofCheck S46.sub_336)))
        (sp2 (948750)
          (ofCheck S54.sub_337)
          (sp0 (-625000) (ofCheck S29.sub_338) (ofCheck S05.sub_339))))
      (sp3 (250000)
        (sp2 (948750)
          (sp0 (-625000) (ofCheck S30.sub_340) (ofCheck S43.sub_341))
          (ofCheck S22.sub_342))
        (sp2 (948750) (ofCheck S04.sub_343) (ofCheck S06.sub_344)))))

private lemma k_42 : BoxClosed ⟨-1000000, -500000, -500000, 0, 690000, 1035000, 0, 500000⟩ :=
  (sp2 (862500) k_40 k_41)

private lemma k_43 : BoxClosed ⟨-750000, -500000, -500000, 0, 690000, 862500, 500000, 1000000⟩ :=
  (sp1 (-250000)
    (sp3 (750000)
      (sp2 (776250)
        (ofCheck S44.sub_346)
        (sp0 (-625000)
          (ofCheck S40.sub_347)
          (sp1 (-375000) (ofCheck S54.sub_348) (ofCheck S02.sub_349))))
      (ofCheck S03.sub_350))
    (sp3 (750000)
      (sp2 (776250)
        (sp0 (-625000)
          (ofCheck S57.sub_351)
          (sp1 (-125000) (ofCheck S06.sub_352) (ofCheck S40.sub_353)))
        (sp0 (-625000)
          (sp1 (-125000) (ofCheck S21.sub_354) (ofCheck S55.sub_355))
          (sp1 (-125000) (ofCheck S11.sub_356) (ofCheck S08.sub_357))))
      (ofCheck S45.sub_358)))

private lemma k_44 : BoxClosed ⟨-1000000, -500000, -500000, 0, 690000, 862500, 500000, 1000000⟩ :=
  (sp0 (-750000) (ofCheck S03.sub_345) k_43)

private lemma k_45 :
    BoxClosed ⟨-1000000, -500000, -500000, 0, 862500, 1035000, 500000, 1000000⟩ :=
  (sp0 (-750000)
    (sp1 (-250000)
      (sp3 (750000)
        (sp2 (948750) (ofCheck S43.sub_359) (ofCheck S03.sub_360))
        (ofCheck S24.sub_361))
      (sp3 (750000)
        (sp2 (948750)
          (sp0 (-875000) (ofCheck S10.sub_362) (ofCheck S12.sub_363))
          (ofCheck S13.sub_364))
        (ofCheck S30.sub_365)))
    (sp1 (-250000)
      (sp3 (750000)
        (sp2 (948750) (ofCheck S61.sub_366) (ofCheck S56.sub_367))
        (ofCheck S20.sub_368))
      (sp3 (750000)
        (sp2 (948750) (ofCheck S58.sub_369) (ofCheck S32.sub_370))
        (ofCheck S19.sub_371))))

private lemma k_46 :
    BoxClosed ⟨-1000000, -500000, -500000, 0, 690000, 1035000, 500000, 1000000⟩ :=
  (sp2 (862500) k_44 k_45)

private lemma k_47 : BoxClosed ⟨-1000000, -500000, -500000, 0, 690000, 1035000, 0, 1000000⟩ :=
  (sp3 (500000) k_42 k_46)

private lemma k_48 : BoxClosed ⟨-1000000, -500000, -1000000, 0, 690000, 1035000, 0, 1000000⟩ :=
  (sp1 (-500000) k_38 k_47)

private lemma k_49 : BoxClosed ⟨-500000, 0, -1000000, 0, 690000, 1035000, 0, 1000000⟩ :=
  (sp1 (-500000)
    (sp3 (500000)
      (sp2 (862500)
        (ofCheck S47.sub_372)
        (sp0 (-250000)
          (sp1 (-750000)
            (ofCheck S19.sub_373)
            (sp3 (250000) (ofCheck S57.sub_374) (ofCheck S51.sub_375)))
          (ofCheck S52.sub_376)))
      (sp2 (862500) (ofCheck S43.sub_377) (ofCheck S14.sub_378)))
    (sp3 (500000)
      (sp2 (862500)
        (sp0 (-250000)
          (sp1 (-250000)
            (sp3 (250000) (ofCheck S05.sub_379) (ofCheck S12.sub_380))
            (ofCheck S21.sub_381))
          (ofCheck S22.sub_382))
        (ofCheck S02.sub_383))
      (sp2 (862500)
        (sp0 (-250000)
          (sp1 (-250000) (ofCheck S48.sub_384) (ofCheck S20.sub_385))
          (ofCheck S21.sub_386))
        (ofCheck S61.sub_387))))

private lemma k_50 : BoxClosed ⟨-1000000, 0, -1000000, 0, 690000, 1035000, 0, 1000000⟩ :=
  (sp0 (-500000) k_48 k_49)

private lemma k_51 :
    BoxClosed ⟨-1000000, -500000, -1000000, -500000, 1035000, 1380000, 0, 500000⟩ :=
  (sp2 (1207500)
    (sp0 (-750000)
      (sp1 (-750000)
        (ofCheck S22.sub_388)
        (sp3 (250000) (ofCheck S26.sub_389) (ofCheck S34.sub_390)))
      (sp1 (-750000)
        (sp3 (250000) (ofCheck S54.sub_391) (ofCheck S17.sub_392))
        (sp3 (250000)
          (sp2 (1121250) (ofCheck S14.sub_393) (ofCheck S15.sub_394))
          (ofCheck S27.sub_395))))
    (sp0 (-750000)
      (sp1 (-750000)
        (ofCheck S20.sub_396)
        (sp3 (250000) (ofCheck S06.sub_397) (ofCheck S54.sub_398)))
      (sp1 (-750000)
        (ofCheck S28.sub_399)
        (sp3 (250000)
          (sp2 (1293750) (ofCheck S52.sub_400) (ofCheck S21.sub_401))
          (ofCheck S51.sub_402)))))

private lemma k_52 :
    BoxClosed ⟨-1000000, -500000, -1000000, -500000, 1035000, 1380000, 0, 1000000⟩ :=
  (sp3 (500000)
    k_51
    (sp2 (1207500)
      (sp0 (-750000) (ofCheck S09.sub_403) (ofCheck S31.sub_404))
      (ofCheck S59.sub_405)))

private lemma k_53 : BoxClosed ⟨-1000000, -750000, -500000, 0, 1035000, 1207500, 0, 500000⟩ :=
  (sp1 (-250000)
    (sp3 (250000)
      (sp2 (1121250)
        (sp0 (-875000) (ofCheck S46.sub_406) (ofCheck S47.sub_407))
        (sp0 (-875000) (ofCheck S04.sub_408) (ofCheck S54.sub_409)))
      (sp2 (1121250)
        (sp0 (-875000) (ofCheck S01.sub_410) (ofCheck S58.sub_411))
        (sp0 (-875000) (ofCheck S09.sub_412) (ofCheck S16.sub_413))))
    (sp3 (250000)
      (sp2 (1121250)
        (sp0 (-875000) (ofCheck S06.sub_414) (ofCheck S28.sub_415))
        (sp0 (-875000)
          (sp1 (-125000) (ofCheck S08.sub_416) (ofCheck S19.sub_417))
          (ofCheck S41.sub_418)))
      (sp2 (1121250)
        (sp0 (-875000) (ofCheck S31.sub_419) (ofCheck S39.sub_420))
        (sp0 (-875000)
          (sp1 (-125000) (ofCheck S20.sub_421) (ofCheck S07.sub_422))
          (ofCheck S11.sub_423)))))

private lemma k_54 : BoxClosed ⟨-1000000, -500000, -500000, 0, 1035000, 1207500, 0, 500000⟩ :=
  (sp0 (-750000)
    k_53
    (sp1 (-250000)
      (sp3 (250000)
        (sp2 (1121250) (ofCheck S59.sub_424) (ofCheck S60.sub_425))
        (sp2 (1121250) (ofCheck S17.sub_426) (ofCheck S53.sub_427)))
      (sp3 (250000)
        (sp2 (1121250) (ofCheck S52.sub_428) (ofCheck S02.sub_429))
        (ofCheck S01.sub_430))))

private lemma k_55 : BoxClosed ⟨-1000000, -750000, -250000, 0, 1207500, 1380000, 0, 500000⟩ :=
  (sp3 (250000)
    (sp2 (1293750)
      (sp0 (-875000)
        (sp1 (-125000)
          (sp3 (125000) (ofCheck S58.sub_439) (ofCheck S59.sub_440))
          (sp3 (125000) (ofCheck S59.sub_441) (ofCheck S26.sub_442)))
        (ofCheck S32.sub_443))
      (sp0 (-875000)
        (sp1 (-125000)
          (sp3 (125000) (ofCheck S35.sub_444) (ofCheck S09.sub_445))
          (sp3 (125000) (ofCheck S40.sub_446) (ofCheck S08.sub_447)))
        (ofCheck S50.sub_448)))
    (sp2 (1293750)
      (sp0 (-875000)
        (sp1 (-125000) (ofCheck S51.sub_449) (ofCheck S53.sub_450))
        (ofCheck S54.sub_451))
      (sp0 (-875000)
        (sp1 (-125000) (ofCheck S21.sub_452) (ofCheck S37.sub_453))
        (ofCheck S37.sub_454))))

private lemma k_56 : BoxClosed ⟨-1000000, -750000, -500000, 0, 1207500, 1380000, 0, 500000⟩ :=
  (sp1 (-250000)
    (sp3 (250000)
      (sp2 (1293750)
        (sp0 (-875000) (ofCheck S10.sub_431) (ofCheck S23.sub_432))
        (sp0 (-875000)
          (sp1 (-375000) (ofCheck S47.sub_433) (ofCheck S38.sub_434))
          (ofCheck S48.sub_435)))
      (sp2 (1293750)
        (sp0 (-875000) (ofCheck S46.sub_436) (ofCheck S50.sub_437))
        (ofCheck S02.sub_438)))
    k_55)

private lemma k_57 : BoxClosed ⟨-1000000, -500000, -500000, 0, 1207500, 1380000, 0, 500000⟩ :=
  (sp0 (-750000) k_56 (sp1 (-250000) (ofCheck S57.sub_455) (ofCheck S28.sub_456)))

private lemma k_58 : BoxClosed ⟨-1000000, -500000, -500000, 0, 1035000, 1380000, 0, 500000⟩ :=
  (sp2 (1207500) k_54 k_57)

private lemma k_59 :
    BoxClosed ⟨-1000000, -500000, -500000, 0, 1035000, 1380000, 500000, 1000000⟩ :=
  (sp2 (1207500)
    (sp0 (-750000)
      (sp1 (-250000)
        (sp3 (750000) (ofCheck S15.sub_457) (ofCheck S47.sub_458))
        (sp3 (750000)
          (sp2 (1121250) (ofCheck S22.sub_459) (ofCheck S55.sub_460))
          (sp2 (1121250) (ofCheck S55.sub_461) (ofCheck S54.sub_462))))
      (sp1 (-250000)
        (sp3 (750000)
          (sp2 (1121250) (ofCheck S10.sub_463) (ofCheck S10.sub_464))
          (ofCheck S16.sub_465))
        (sp3 (750000)
          (sp2 (1121250) (ofCheck S42.sub_466) (ofCheck S52.sub_467))
          (ofCheck S03.sub_468))))
    (sp0 (-750000)
      (sp1 (-250000)
        (sp3 (750000)
          (sp2 (1293750) (ofCheck S12.sub_469) (ofCheck S43.sub_470))
          (sp2 (1293750) (ofCheck S55.sub_471) (ofCheck S62.sub_472)))
        (sp3 (750000)
          (sp2 (1293750) (ofCheck S49.sub_473) (ofCheck S11.sub_474))
          (sp2 (1293750) (ofCheck S50.sub_475) (ofCheck S12.sub_476))))
      (sp1 (-250000)
        (sp3 (750000) (ofCheck S00.sub_477) (ofCheck S60.sub_478))
        (ofCheck S29.sub_479))))

private lemma k_60 : BoxClosed ⟨-1000000, -500000, -500000, 0, 1035000, 1380000, 0, 1000000⟩ :=
  (sp3 (500000) k_58 k_59)

private lemma k_61 : BoxClosed ⟨-1000000, -500000, -1000000, 0, 1035000, 1380000, 0, 1000000⟩ :=
  (sp1 (-500000) k_52 k_60)

private lemma k_62 : BoxClosed ⟨-1000000, 0, -1000000, 0, 1035000, 1380000, 0, 1000000⟩ :=
  (sp0 (-500000)
    k_61
    (sp1 (-500000)
      (sp3 (500000)
        (sp2 (1207500)
          (sp0 (-250000)
            (sp1 (-750000)
              (ofCheck S50.sub_480)
              (sp3 (250000) (ofCheck S28.sub_481) (ofCheck S04.sub_482)))
            (ofCheck S47.sub_483))
          (sp0 (-250000)
            (sp1 (-750000) (ofCheck S24.sub_484) (ofCheck S14.sub_485))
            (ofCheck S60.sub_486)))
        (sp2 (1207500) (ofCheck S09.sub_487) (ofCheck S11.sub_488)))
      (sp3 (500000) (ofCheck S30.sub_489) (ofCheck S37.sub_490))))

private lemma k_63 : BoxClosed ⟨-1000000, 0, -1000000, 0, 690000, 1380000, 0, 1000000⟩ :=
  (sp2 (1035000) k_50 k_62)

private lemma k_64 : BoxClosed ⟨-1000000, 0, -1000000, 0, 690000, 1380000, -1000000, 1000000⟩ :=
  (sp3 (0) k_37 k_63)

private lemma k_65 :
    BoxClosed ⟨-1000000, -500000, 0, 500000, 862500, 1035000, -1000000, -500000⟩ :=
  (sp0 (-750000)
    (sp1 (250000)
      (sp3 (-750000)
        (ofCheck S18.sub_498)
        (sp2 (948750) (ofCheck S23.sub_499) (ofCheck S18.sub_500)))
      (sp3 (-750000)
        (ofCheck S61.sub_501)
        (sp2 (948750) (ofCheck S53.sub_502) (ofCheck S05.sub_503))))
    (sp1 (250000)
      (sp3 (-750000)
        (ofCheck S13.sub_504)
        (sp2 (948750)
          (sp0 (-625000) (ofCheck S60.sub_505) (ofCheck S30.sub_506))
          (sp0 (-625000) (ofCheck S33.sub_507) (ofCheck S63.sub_508))))
      (sp3 (-750000)
        (ofCheck S24.sub_509)
        (sp2 (948750) (ofCheck S55.sub_510) (ofCheck S20.sub_511)))))

private lemma k_66 :
    BoxClosed ⟨-1000000, -500000, 0, 500000, 690000, 1035000, -1000000, -500000⟩ :=
  (sp2 (862500)
    (sp0 (-750000)
      (ofCheck S13.sub_491)
      (sp1 (250000)
        (sp3 (-750000)
          (ofCheck S10.sub_492)
          (sp2 (776250)
            (ofCheck S29.sub_493)
            (sp0 (-625000) (ofCheck S57.sub_494) (ofCheck S39.sub_495))))
        (sp3 (-750000) (ofCheck S50.sub_496) (ofCheck S09.sub_497))))
    k_65)

private lemma k_67 : BoxClosed ⟨-750000, -500000, 0, 500000, 862500, 1035000, -500000, 0⟩ :=
  (sp1 (250000)
    (sp3 (-250000)
      (sp2 (948750)
        (sp0 (-625000) (ofCheck S08.sub_536) (ofCheck S30.sub_537))
        (sp0 (-625000) (ofCheck S61.sub_538) (ofCheck S31.sub_539)))
      (sp2 (948750)
        (sp0 (-625000) (ofCheck S32.sub_540) (ofCheck S00.sub_541))
        (sp0 (-625000) (ofCheck S13.sub_542) (ofCheck S31.sub_543))))
    (sp3 (-250000)
      (sp2 (948750)
        (sp0 (-625000) (ofCheck S23.sub_544) (ofCheck S62.sub_545))
        (sp0 (-625000) (ofCheck S63.sub_546) (ofCheck S00.sub_547)))
      (sp2 (948750) (ofCheck S19.sub_548) (ofCheck S27.sub_549))))

private lemma k_68 : BoxClosed ⟨-1000000, -500000, 0, 500000, 862500, 1035000, -500000, 0⟩ :=
  (sp0 (-750000)
    (sp1 (250000)
      (sp3 (-250000)
        (sp2 (948750)
          (ofCheck S29.sub_524)
          (sp0 (-875000) (ofCheck S48.sub_525) (ofCheck S09.sub_526)))
        (sp2 (948750)
          (sp0 (-875000) (ofCheck S34.sub_527) (ofCheck S39.sub_528))
          (sp0 (-875000) (ofCheck S35.sub_529) (ofCheck S60.sub_530))))
      (sp3 (-250000)
        (sp2 (948750) (ofCheck S54.sub_531) (ofCheck S13.sub_532))
        (sp2 (948750)
          (ofCheck S37.sub_533)
          (sp0 (-875000) (ofCheck S22.sub_534) (ofCheck S12.sub_535)))))
    k_67)

private lemma k_69 : BoxClosed ⟨-1000000, -500000, 0, 500000, 690000, 1035000, -500000, 0⟩ :=
  (sp2 (862500)
    (sp0 (-750000)
      (ofCheck S00.sub_512)
      (sp1 (250000)
        (sp3 (-250000)
          (sp2 (776250)
            (ofCheck S51.sub_513)
            (sp0 (-625000) (ofCheck S06.sub_514) (ofCheck S63.sub_515)))
          (sp2 (776250)
            (sp0 (-625000) (ofCheck S18.sub_516) (ofCheck S13.sub_517))
            (sp0 (-625000) (ofCheck S38.sub_518) (ofCheck S56.sub_519))))
        (sp3 (-250000)
          (ofCheck S29.sub_520)
          (sp2 (776250)
            (ofCheck S55.sub_521)
            (sp0 (-625000) (ofCheck S18.sub_522) (ofCheck S11.sub_523))))))
    k_68)

private lemma k_70 : BoxClosed ⟨-1000000, -500000, 0, 500000, 690000, 1035000, -1000000, 0⟩ :=
  (sp3 (-500000) k_66 k_69)

private lemma k_71 :
    BoxClosed ⟨-1000000, -500000, 500000, 1000000, 690000, 1035000, -1000000, 0⟩ :=
  (sp3 (-500000)
    (sp2 (862500)
      (ofCheck S51.sub_550)
      (sp0 (-750000)
        (ofCheck S44.sub_551)
        (sp1 (750000)
          (sp3 (-750000)
            (ofCheck S35.sub_552)
            (sp2 (948750) (ofCheck S24.sub_553) (ofCheck S40.sub_554)))
          (ofCheck S48.sub_555))))
    (sp2 (862500)
      (ofCheck S24.sub_556)
      (sp0 (-750000)
        (sp1 (750000)
          (sp3 (-250000) (ofCheck S49.sub_557) (ofCheck S20.sub_558))
          (ofCheck S21.sub_559))
        (sp1 (750000)
          (sp3 (-250000)
            (sp2 (948750) (ofCheck S09.sub_560) (ofCheck S37.sub_561))
            (sp2 (948750) (ofCheck S49.sub_562) (ofCheck S01.sub_563)))
          (ofCheck S62.sub_564)))))

private lemma k_72 : BoxClosed ⟨-1000000, -500000, 0, 1000000, 690000, 1035000, -1000000, 0⟩ :=
  (sp1 (500000) k_70 k_71)

private lemma k_73 : BoxClosed ⟨-1000000, 0, 0, 1000000, 690000, 1035000, -1000000, 0⟩ :=
  (sp0 (-500000) k_72 (ofCheck S20.sub_565))

private lemma k_74 :
    BoxClosed ⟨-1000000, -500000, 0, 500000, 1035000, 1207500, -1000000, -500000⟩ :=
  (sp0 (-750000)
    (sp1 (250000)
      (sp3 (-750000)
        (sp2 (1121250) (ofCheck S28.sub_566) (ofCheck S00.sub_567))
        (sp2 (1121250)
          (ofCheck S32.sub_568)
          (sp0 (-875000) (ofCheck S14.sub_569) (ofCheck S36.sub_570))))
      (sp3 (-750000)
        (sp2 (1121250) (ofCheck S26.sub_571) (ofCheck S19.sub_572))
        (sp2 (1121250)
          (ofCheck S20.sub_573)
          (sp0 (-875000) (ofCheck S07.sub_574) (ofCheck S10.sub_575)))))
    (sp1 (250000)
      (sp3 (-750000)
        (ofCheck S23.sub_576)
        (sp2 (1121250)
          (sp0 (-625000) (ofCheck S37.sub_577) (ofCheck S02.sub_578))
          (ofCheck S37.sub_579)))
      (sp3 (-750000)
        (sp2 (1121250) (ofCheck S38.sub_580) (ofCheck S27.sub_581))
        (sp2 (1121250)
          (sp0 (-625000) (ofCheck S38.sub_582) (ofCheck S02.sub_583))
          (sp0 (-625000) (ofCheck S03.sub_584) (ofCheck S04.sub_585))))))

private lemma k_75 :
    BoxClosed ⟨-1000000, -750000, 0, 500000, 1207500, 1380000, -1000000, -500000⟩ :=
  (sp1 (250000)
    (sp3 (-750000)
      (sp2 (1293750) (ofCheck S28.sub_586) (ofCheck S05.sub_587))
      (sp2 (1293750)
        (sp0 (-875000)
          (sp1 (125000) (ofCheck S29.sub_588) (ofCheck S56.sub_589))
          (ofCheck S11.sub_590))
        (sp0 (-875000) (ofCheck S20.sub_591) (ofCheck S15.sub_592))))
    (sp3 (-750000)
      (sp2 (1293750) (ofCheck S25.sub_593) (ofCheck S21.sub_594))
      (sp2 (1293750)
        (sp0 (-875000)
          (sp1 (375000) (ofCheck S36.sub_595) (ofCheck S18.sub_596))
          (sp1 (375000) (ofCheck S02.sub_597) (ofCheck S14.sub_598)))
        (sp0 (-875000)
          (sp1 (375000)
            (sp3 (-625000) (ofCheck S19.sub_599) (ofCheck S59.sub_600))
            (ofCheck S31.sub_601))
          (ofCheck S41.sub_602)))))

private lemma k_76 :
    BoxClosed ⟨-1000000, -500000, 0, 500000, 1207500, 1380000, -1000000, -500000⟩ :=
  (sp0 (-750000)
    k_75
    (sp1 (250000)
      (ofCheck S32.sub_603)
      (sp3 (-750000)
        (ofCheck S09.sub_604)
        (sp2 (1293750) (ofCheck S35.sub_605) (ofCheck S61.sub_606)))))

private lemma k_77 :
    BoxClosed ⟨-1000000, -500000, 0, 500000, 1035000, 1380000, -1000000, -500000⟩ :=
  (sp2 (1207500) k_74 k_76)

private lemma k_78 : BoxClosed ⟨-1000000, -750000, 0, 250000, 1035000, 1207500, -500000, 0⟩ :=
  (sp3 (-250000)
    (sp2 (1121250)
      (sp0 (-875000)
        (sp1 (125000) (ofCheck S22.sub_607) (ofCheck S29.sub_608))
        (sp1 (125000) (ofCheck S42.sub_609) (ofCheck S03.sub_610)))
      (sp0 (-875000)
        (sp1 (125000)
          (sp3 (-375000)
            (ofCheck S06.sub_611)
            (sp2 (1164375) (ofCheck S39.sub_612) (ofCheck S39.sub_613)))
          (sp3 (-375000) (ofCheck S02.sub_614) (ofCheck S14.sub_615)))
        (sp1 (125000) (ofCheck S55.sub_616) (ofCheck S12.sub_617))))
    (sp2 (1121250)
      (sp0 (-875000) (ofCheck S33.sub_618) (ofCheck S15.sub_619))
      (sp0 (-875000) (ofCheck S16.sub_620) (ofCheck S40.sub_621))))

private lemma k_79 : BoxClosed ⟨-1000000, -750000, 0, 500000, 1035000, 1207500, -500000, 0⟩ :=
  (sp1 (250000)
    k_78
    (sp3 (-250000)
      (sp2 (1121250)
        (sp0 (-875000) (ofCheck S10.sub_622) (ofCheck S13.sub_623))
        (sp0 (-875000)
          (sp1 (375000)
            (sp3 (-375000) (ofCheck S41.sub_624) (ofCheck S41.sub_625))
            (ofCheck S13.sub_626))
          (ofCheck S43.sub_627)))
      (sp2 (1121250)
        (sp0 (-875000) (ofCheck S14.sub_628) (ofCheck S25.sub_629))
        (ofCheck S37.sub_630))))

private lemma k_80 : BoxClosed ⟨-1000000, -500000, 0, 500000, 1035000, 1207500, -500000, 0⟩ :=
  (sp0 (-750000)
    k_79
    (sp1 (250000)
      (sp3 (-250000)
        (sp2 (1121250)
          (sp0 (-625000) (ofCheck S15.sub_631) (ofCheck S33.sub_632))
          (ofCheck S17.sub_633))
        (sp2 (1121250)
          (sp0 (-625000) (ofCheck S42.sub_634) (ofCheck S43.sub_635))
          (ofCheck S29.sub_636)))
      (sp3 (-250000)
        (sp2 (1121250)
          (sp0 (-625000) (ofCheck S16.sub_637) (ofCheck S43.sub_638))
          (sp0 (-625000) (ofCheck S17.sub_639) (ofCheck S49.sub_640)))
        (sp2 (1121250) (ofCheck S40.sub_641) (ofCheck S56.sub_642)))))

private lemma k_81 :
    BoxClosed ⟨-1000000, -750000, 0, 250000, 1207500, 1380000, -500000, -250000⟩ :=
  (sp2 (1293750)
    (sp0 (-875000)
      (sp1 (125000)
        (sp3 (-375000)
          (sp2 (1250625) (ofCheck S29.sub_643) (ofCheck S41.sub_644))
          (ofCheck S34.sub_645))
        (sp3 (-375000)
          (sp2 (1250625) (ofCheck S30.sub_646) (ofCheck S31.sub_647))
          (ofCheck S44.sub_648)))
      (sp1 (125000) (ofCheck S18.sub_649) (ofCheck S19.sub_650)))
    (sp0 (-875000)
      (sp1 (125000)
        (sp3 (-375000)
          (sp2 (1336875) (ofCheck S17.sub_651) (ofCheck S04.sub_652))
          (sp2 (1336875) (ofCheck S20.sub_653) (ofCheck S21.sub_654)))
        (sp3 (-375000)
          (sp2 (1336875) (ofCheck S56.sub_655) (ofCheck S05.sub_656))
          (ofCheck S45.sub_657)))
      (ofCheck S03.sub_658)))

private lemma k_82 : BoxClosed ⟨-1000000, -750000, 0, 250000, 1207500, 1380000, -500000, 0⟩ :=
  (sp3 (-250000)
    k_81
    (sp2 (1293750)
      (sp0 (-875000) (ofCheck S42.sub_659) (ofCheck S33.sub_660))
      (sp0 (-875000)
        (sp1 (125000) (ofCheck S01.sub_661) (ofCheck S42.sub_662))
        (ofCheck S43.sub_663))))

private lemma k_83 :
    BoxClosed ⟨-1000000, -750000, 250000, 500000, 1207500, 1380000, -500000, 0⟩ :=
  (sp3 (-250000)
    (sp2 (1293750)
      (sp0 (-875000)
        (sp1 (375000)
          (sp3 (-375000)
            (sp2 (1250625) (ofCheck S32.sub_664) (ofCheck S22.sub_665))
            (ofCheck S62.sub_666))
          (ofCheck S57.sub_667))
        (ofCheck S23.sub_668))
      (sp0 (-875000)
        (sp1 (375000)
          (sp3 (-375000)
            (sp2 (1336875) (ofCheck S09.sub_669) (ofCheck S06.sub_670))
            (ofCheck S63.sub_671))
          (ofCheck S56.sub_672))
        (ofCheck S44.sub_673)))
    (sp2 (1293750)
      (ofCheck S15.sub_674)
      (sp0 (-875000) (ofCheck S23.sub_675) (ofCheck S16.sub_676))))

private lemma k_84 : BoxClosed ⟨-1000000, -750000, 0, 500000, 1207500, 1380000, -500000, 0⟩ :=
  (sp1 (250000) k_82 k_83)

private lemma k_85 : BoxClosed ⟨-1000000, -500000, 0, 500000, 1207500, 1380000, -500000, 0⟩ :=
  (sp0 (-750000)
    k_84
    (sp1 (250000)
      (ofCheck S04.sub_677)
      (sp3 (-250000) (ofCheck S17.sub_678) (ofCheck S10.sub_679))))

private lemma k_86 : BoxClosed ⟨-1000000, -500000, 0, 500000, 1035000, 1380000, -500000, 0⟩ :=
  (sp2 (1207500) k_80 k_85)

private lemma k_87 : BoxClosed ⟨-1000000, -500000, 0, 500000, 1035000, 1380000, -1000000, 0⟩ :=
  (sp3 (-500000) k_77 k_86)

private lemma k_88 :
    BoxClosed ⟨-1000000, -500000, 500000, 1000000, 1207500, 1380000, -1000000, -500000⟩ :=
  (sp0 (-750000)
    (sp1 (750000)
      (sp3 (-750000)
        (ofCheck S40.sub_688)
        (sp2 (1293750)
          (ofCheck S52.sub_689)
          (sp0 (-875000)
            (ofCheck S21.sub_690)
            (sp1 (625000) (ofCheck S46.sub_691) (ofCheck S07.sub_692)))))
      (ofCheck S20.sub_693))
    (sp1 (750000)
      (sp3 (-750000)
        (sp2 (1293750) (ofCheck S57.sub_694) (ofCheck S33.sub_695))
        (sp2 (1293750)
          (sp0 (-625000) (ofCheck S24.sub_696) (ofCheck S25.sub_697))
          (ofCheck S36.sub_698)))
      (sp3 (-750000) (ofCheck S27.sub_699) (ofCheck S55.sub_700))))

private lemma k_89 :
    BoxClosed ⟨-1000000, -500000, 500000, 1000000, 1035000, 1380000, -1000000, -500000⟩ :=
  (sp2 (1207500)
    (sp0 (-750000)
      (sp1 (750000)
        (sp3 (-750000) (ofCheck S20.sub_680) (ofCheck S56.sub_681))
        (ofCheck S22.sub_682))
      (sp1 (750000)
        (sp3 (-750000)
          (ofCheck S45.sub_683)
          (sp2 (1121250)
            (ofCheck S33.sub_684)
            (sp0 (-625000) (ofCheck S45.sub_685) (ofCheck S18.sub_686))))
        (ofCheck S40.sub_687)))
    k_88)

private lemma k_90 :
    BoxClosed ⟨-1000000, -500000, 500000, 1000000, 1035000, 1380000, -500000, 0⟩ :=
  (sp2 (1207500)
    (sp0 (-750000)
      (sp1 (750000)
        (sp3 (-250000)
          (sp2 (1121250) (ofCheck S34.sub_701) (ofCheck S51.sub_702))
          (ofCheck S22.sub_703))
        (ofCheck S21.sub_704))
      (sp1 (750000)
        (sp3 (-250000)
          (sp2 (1121250)
            (sp0 (-625000) (ofCheck S34.sub_705) (ofCheck S30.sub_706))
            (ofCheck S43.sub_707))
          (ofCheck S57.sub_708))
        (sp3 (-250000) (ofCheck S41.sub_709) (ofCheck S12.sub_710))))
    (sp0 (-750000)
      (sp1 (750000)
        (sp3 (-250000)
          (sp2 (1293750) (ofCheck S61.sub_711) (ofCheck S14.sub_712))
          (ofCheck S10.sub_713))
        (ofCheck S22.sub_714))
      (sp1 (750000)
        (sp3 (-250000)
          (sp2 (1293750) (ofCheck S44.sub_715) (ofCheck S51.sub_716))
          (ofCheck S20.sub_717))
        (ofCheck S07.sub_718))))

private lemma k_91 :
    BoxClosed ⟨-1000000, -500000, 500000, 1000000, 1035000, 1380000, -1000000, 0⟩ :=
  (sp3 (-500000) k_89 k_90)

private lemma k_92 : BoxClosed ⟨-1000000, -500000, 0, 1000000, 1035000, 1380000, -1000000, 0⟩ :=
  (sp1 (500000) k_87 k_91)

private lemma k_93 : BoxClosed ⟨-1000000, 0, 0, 1000000, 1035000, 1380000, -1000000, 0⟩ :=
  (sp0 (-500000) k_92 (ofCheck S21.sub_719))

private lemma k_94 : BoxClosed ⟨-1000000, 0, 0, 1000000, 690000, 1380000, -1000000, 0⟩ :=
  (sp2 (1035000) k_73 k_93)

private lemma k_95 : BoxClosed ⟨-1000000, -500000, 0, 500000, 862500, 1035000, 0, 500000⟩ :=
  (sp0 (-750000)
    (sp1 (250000)
      (sp3 (250000)
        (sp2 (948750) (ofCheck S60.sub_727) (ofCheck S15.sub_728))
        (sp2 (948750) (ofCheck S45.sub_729) (ofCheck S24.sub_730)))
      (sp3 (250000)
        (sp2 (948750) (ofCheck S55.sub_731) (ofCheck S03.sub_732))
        (sp2 (948750) (ofCheck S52.sub_733) (ofCheck S07.sub_734))))
    (sp1 (250000)
      (sp3 (250000)
        (ofCheck S16.sub_735)
        (sp2 (948750) (ofCheck S48.sub_736) (ofCheck S49.sub_737)))
      (sp3 (250000) (ofCheck S44.sub_738) (ofCheck S11.sub_739))))

private lemma k_96 : BoxClosed ⟨-1000000, -500000, 0, 500000, 690000, 1035000, 0, 500000⟩ :=
  (sp2 (862500)
    (sp0 (-750000)
      (ofCheck S01.sub_720)
      (sp1 (250000)
        (sp3 (250000)
          (sp2 (776250) (ofCheck S32.sub_721) (ofCheck S08.sub_722))
          (sp2 (776250) (ofCheck S51.sub_723) (ofCheck S53.sub_724)))
        (sp3 (250000) (ofCheck S54.sub_725) (ofCheck S61.sub_726))))
    k_95)

private lemma k_97 : BoxClosed ⟨-1000000, -500000, 0, 500000, 690000, 1035000, 500000, 1000000⟩ :=
  (sp2 (862500)
    (sp0 (-750000)
      (ofCheck S10.sub_740)
      (sp1 (250000)
        (sp3 (750000)
          (sp2 (776250)
            (ofCheck S50.sub_741)
            (sp0 (-625000) (ofCheck S22.sub_742) (ofCheck S28.sub_743)))
          (ofCheck S00.sub_744))
        (ofCheck S30.sub_745)))
    (sp0 (-750000)
      (sp1 (250000)
        (sp3 (750000)
          (sp2 (948750)
            (sp0 (-875000) (ofCheck S36.sub_746) (ofCheck S26.sub_747))
            (ofCheck S16.sub_748))
          (ofCheck S12.sub_749))
        (sp3 (750000)
          (sp2 (948750) (ofCheck S21.sub_750) (ofCheck S13.sub_751))
          (ofCheck S21.sub_752)))
      (sp1 (250000)
        (sp3 (750000)
          (sp2 (948750) (ofCheck S49.sub_753) (ofCheck S26.sub_754))
          (ofCheck S09.sub_755))
        (sp3 (750000) (ofCheck S04.sub_756) (ofCheck S46.sub_757)))))

private lemma k_98 : BoxClosed ⟨-1000000, -500000, 0, 500000, 690000, 1035000, 0, 1000000⟩ :=
  (sp3 (500000) k_96 k_97)

private lemma k_99 : BoxClosed ⟨-1000000, -500000, 0, 1000000, 690000, 1035000, 0, 1000000⟩ :=
  (sp1 (500000)
    k_98
    (sp3 (500000)
      (sp2 (862500)
        (ofCheck S59.sub_758)
        (sp0 (-750000)
          (ofCheck S31.sub_759)
          (sp1 (750000)
            (sp3 (250000) (ofCheck S34.sub_760) (ofCheck S58.sub_761))
            (ofCheck S05.sub_762))))
      (sp2 (862500)
        (ofCheck S52.sub_763)
        (sp0 (-750000) (ofCheck S45.sub_764) (ofCheck S48.sub_765)))))

private lemma k_100 : BoxClosed ⟨-1000000, 0, 0, 1000000, 690000, 1035000, 0, 1000000⟩ :=
  (sp0 (-500000) k_99 (ofCheck S22.sub_766))

private lemma k_101 : BoxClosed ⟨-1000000, -500000, 0, 500000, 1207500, 1380000, 0, 500000⟩ :=
  (sp0 (-750000)
    (sp1 (250000)
      (sp3 (250000)
        (sp2 (1293750)
          (sp0 (-875000)
            (sp1 (125000) (ofCheck S34.sub_777) (ofCheck S01.sub_778))
            (ofCheck S42.sub_779))
          (sp0 (-875000)
            (sp1 (125000)
              (sp3 (125000) (ofCheck S39.sub_780) (ofCheck S47.sub_781))
              (ofCheck S11.sub_782))
            (ofCheck S33.sub_783)))
        (sp2 (1293750) (ofCheck S44.sub_784) (ofCheck S07.sub_785)))
      (sp3 (250000)
        (sp2 (1293750) (ofCheck S31.sub_786) (ofCheck S48.sub_787))
        (ofCheck S22.sub_788)))
    (sp1 (250000) (ofCheck S29.sub_789) (ofCheck S13.sub_790)))

private lemma k_102 : BoxClosed ⟨-1000000, -500000, 0, 500000, 1035000, 1380000, 0, 500000⟩ :=
  (sp2 (1207500)
    (sp0 (-750000)
      (sp1 (250000)
        (sp3 (250000)
          (sp2 (1121250)
            (ofCheck S46.sub_767)
            (sp0 (-875000) (ofCheck S38.sub_768) (ofCheck S08.sub_769)))
          (sp2 (1121250) (ofCheck S23.sub_770) (ofCheck S63.sub_771)))
        (sp3 (250000) (ofCheck S05.sub_772) (ofCheck S56.sub_773)))
      (sp1 (250000)
        (sp3 (250000) (ofCheck S03.sub_774) (ofCheck S18.sub_775))
        (ofCheck S36.sub_776)))
    k_101)

private lemma k_103 :
    BoxClosed ⟨-1000000, -500000, 0, 500000, 1035000, 1380000, 500000, 1000000⟩ :=
  (sp2 (1207500)
    (sp0 (-750000)
      (sp1 (250000)
        (sp3 (750000)
          (ofCheck S48.sub_791)
          (sp2 (1121250) (ofCheck S48.sub_792) (ofCheck S24.sub_793)))
        (sp3 (750000) (ofCheck S45.sub_794) (ofCheck S58.sub_795)))
      (sp1 (250000)
        (ofCheck S59.sub_796)
        (sp3 (750000) (ofCheck S59.sub_797) (ofCheck S49.sub_798))))
    (sp0 (-750000)
      (sp1 (250000)
        (sp3 (750000) (ofCheck S46.sub_799) (ofCheck S04.sub_800))
        (sp3 (750000) (ofCheck S07.sub_801) (ofCheck S50.sub_802)))
      (ofCheck S01.sub_803)))

private lemma k_104 : BoxClosed ⟨-1000000, -500000, 0, 500000, 1035000, 1380000, 0, 1000000⟩ :=
  (sp3 (500000) k_102 k_103)

private lemma k_105 : BoxClosed ⟨-1000000, -500000, 0, 1000000, 1035000, 1380000, 0, 1000000⟩ :=
  (sp1 (500000)
    k_104
    (sp3 (500000)
      (sp2 (1207500)
        (sp0 (-750000)
          (ofCheck S40.sub_804)
          (sp1 (750000) (ofCheck S08.sub_805) (ofCheck S33.sub_806)))
        (ofCheck S61.sub_807))
      (sp2 (1207500)
        (sp0 (-750000)
          (ofCheck S20.sub_808)
          (sp1 (750000) (ofCheck S24.sub_809) (ofCheck S32.sub_810)))
        (sp0 (-750000) (ofCheck S23.sub_811) (ofCheck S56.sub_812)))))

private lemma k_106 : BoxClosed ⟨-1000000, 0, 0, 1000000, 1035000, 1380000, 0, 1000000⟩ :=
  (sp0 (-500000) k_105 (ofCheck S20.sub_813))

private lemma k_107 : BoxClosed ⟨-1000000, 0, 0, 1000000, 690000, 1380000, 0, 1000000⟩ :=
  (sp2 (1035000) k_100 k_106)

private lemma k_108 : BoxClosed ⟨-1000000, 0, 0, 1000000, 690000, 1380000, -1000000, 1000000⟩ :=
  (sp3 (0) k_94 k_107)

private lemma k_109 :
    BoxClosed ⟨-1000000, 0, -1000000, 1000000, 690000, 1380000, -1000000, 1000000⟩ :=
  (sp1 (0) k_64 k_108)

private lemma k_110 :
    BoxClosed ⟨-1000000, 1000000, -1000000, 1000000, 690000, 1380000, -1000000, 1000000⟩ :=
  (sp0 (0) k_109 (ofCheck S22.sub_814))

/-- **Complete depth-2 cover of `rootBox` at `g = C`**: every reduced bad triple inside
`rootBox` closes at depth `2` from `{1, gC}` in `q7Group`. -/
theorem rootBox_closed :
    letI := Classical.decEq q7Group
    ∀ (w : ℂ) (r s : ℝ), rootBox.Mem w r s → ReducedBad w r s →
      PeakClosedDepth (sl2Pairing q7Group)
        (1, (r : ℂ) * weierU s) (w / ((r : ℂ) * weierU s), 1) 2 {1, gC} {1, gC} :=
  (sp2 (690000)
    (sp0 (0)
      (sp1 (0)
        (sp3 (0)
          (sp2 (345000)
            (ofCheck S21.sub_0)
            (sp0 (-500000) (ofCheck S21.sub_1) (ofCheck S20.sub_2)))
          (sp2 (345000)
            (ofCheck S22.sub_3)
            (sp0 (-500000) (ofCheck S22.sub_4) (ofCheck S21.sub_5))))
        (sp3 (0) (ofCheck S22.sub_6) (ofCheck S20.sub_7)))
      (ofCheck S20.sub_8))
    k_110)

end Depth1.Cover.All
end
