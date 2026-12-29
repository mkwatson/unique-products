/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.HypUnit.Statement
import Order.Hyperbolic3.HypUnit.WitnessChecker
import Order.Hyperbolic3.HypUnit.DoubleFibre

/-!
# Certified Exclusions for `m016(-2, 3)` (`M46Pres`, Theorem 12 Part 2 and Theorem 13)

This module proves:
* the `M46Pres` half of
  `HypUnit.Proved.m159_and_m46_witness_no_exact_twoSided_unit_all_translates` (Theorem 12),
* `HypUnit.Proved.m46_witness_no_onesided_unit_or_zd_over_real_fields` (Theorem 13) via four
  mod-2 odd-weight double-fibre syzygies with empty common product intersection and one 34-edge
  mod-8 odd-weight double-fibre syzygy.
-/

@[expose] public section

namespace HypUnit.WitnessM46

open HypUnit HypUnit.Proved HypUnit.WitnessChecker

private def m46Rep : SL2ModRep :=
  ⟨500000041,
   ⟨0, 500000040, 1, 4512257⟩,
   ⟨1, 302607997, 374966765, 393849282⟩⟩

private def m46Entries : List (Mat2Mod × ℕ × ℕ) := [
  (⟨0, 500000040, 1, 4512257⟩, 0, 0),
  (⟨1, 0, 0, 1⟩, 3, 0),
  (⟨1, 302607997, 374966765, 393849282⟩, 0, 0),
  (⟨3327892, 217647263, 414906369, 129064358⟩, 0, 0),
  (⟨4512257, 1, 500000040, 0⟩, 0, 0),
  (⟨14721135, 56615807, 133255922, 198412431⟩, 0, 0),
  (⟨18251597, 244985006, 393849285, 375597686⟩, 0, 0),
  (⟨20255218, 61349110, 204461366, 364438285⟩, 0, 0),
  (⟨20811748, 201904301, 177138497, 377549792⟩, 0, 0),
  (⟨37878984, 413403948, 447325534, 54735003⟩, 0, 0),
  (⟨44951390, 226671778, 19116769, 167350126⟩, 3, 0),
  (⟨46903496, 308187997, 197392043, 267036521⟩, 0, 0),
  (⟨49167765, 228876528, 74531922, 220219203⟩, 0, 0),
  (⟨52470734, 167074604, 7479194, 216577849⟩, 0, 0),
  (⟨52805772, 138121909, 337162174, 408758754⟩, 0, 0),
  (⟨56687109, 52805772, 346256321, 337162174⟩, 0, 0),
  (⟨56687111, 234892751, 19318743, 328137658⟩, 0, 0),
  (⟨57552283, 56687111, 298047312, 19318743⟩, 0, 0),
  (⟨57755926, 106150756, 138749740, 250066552⟩, 0, 0),
  (⟨59247262, 191812045, 302607997, 334602021⟩, 3, 0),
  (⟨63202989, 289800374, 188161874, 359926029⟩, 0, 0),
  (⟨66895989, 291508557, 152574666, 26550048⟩, 0, 0),
  (⟨73411866, 330880547, 421188700, 130697186⟩, 0, 0),
  (⟨73935239, 129339876, 152030781, 118580701⟩, 0, 0),
  (⟨76871024, 97126244, 402873797, 38435513⟩, 0, 0),
  (⟨77198061, 250737029, 95989466, 135935505⟩, 0, 0),
  (⟨80826751, 116008761, 149799081, 233113266⟩, 0, 0),
  (⟨82523402, 298824886, 424037858, 109992538⟩, 0, 0),
  (⟨91035629, 134189056, 321490515, 320862682⟩, 0, 0),
  (⟨91854886, 496424262, 254944325, 332748146⟩, 0, 0),
  (⟨97126244, 461564528, 38435513, 495487784⟩, 0, 0),
  (⟨105725493, 226437523, 477172883, 79502481⟩, 0, 0),
  (⟨106150757, 158956532, 163468788, 106150759⟩, 8, 0),
  (⟨108861963, 287698522, 365575065, 165299791⟩, 0, 0),
  (⟨112666636, 380415501, 105145244, 201273381⟩, 0, 0),
  (⟨121526533, 385250033, 206006686, 224731461⟩, 0, 0),
  (⟨122450249, 125033276, 254009522, 271399034⟩, 0, 0),
  (⟨124463988, 135561756, 273959184, 452407078⟩, 7, 0),
  (⟨125033277, 398361541, 479188293, 298095740⟩, 1, 0),
  (⟨127454725, 88000540, 82885703, 291804000⟩, 0, 0),
  (⟨129339876, 139068504, 118580701, 402245964⟩, 0, 0),
  (⟨129372915, 485629779, 115308210, 464073163⟩, 0, 0),
  (⟨134189056, 366573173, 320862682, 442682011⟩, 3, 0),
  (⟨135561756, 307820806, 452407078, 63202989⟩, 3, 0),
  (⟨139068504, 149857627, 402245964, 399367054⟩, 0, 0),
  (⟨144586272, 18251597, 171862382, 393849285⟩, 8, 0),
  (⟨145155560, 285563639, 372579234, 277973458⟩, 0, 0),
  (⟨149857627, 431917604, 399367054, 234967142⟩, 0, 0),
  (⟨158325611, 393849282, 182787532, 434288417⟩, 0, 0),
  (⟨158956532, 59247262, 106150759, 302607997⟩, 0, 0),
  (⟨161653504, 414104502, 472660624, 452689759⟩, 0, 0),
  (⟨162901168, 19725612, 489430206, 298663353⟩, 0, 0),
  (⟨174625103, 359926026, 273328266, 99536651⟩, 0, 0),
  (⟨178144011, 97401764, 327679357, 168113983⟩, 0, 0),
  (⟨179137359, 57318030, 398361541, 205687410⟩, 0, 0),
  (⟨182016269, 298399625, 465855738, 10161291⟩, 0, 0),
  (⟨188161874, 436797052, 196457240, 316350424⟩, 0, 0),
  (⟨190572281, 76871024, 423129017, 402873797⟩, 0, 0),
  (⟨195385337, 103974515, 360128003, 477137957⟩, 0, 0),
  (⟨196204594, 466209721, 293581813, 489023421⟩, 0, 0),
  (⟨201904301, 1, 377549792, 374966765⟩, 7, 0),
  (⟨202037234, 178659270, 184107919, 297962801⟩, 0, 0),
  (⟨215574010, 271399034, 227823430, 245990519⟩, 0, 0),
  (⟨222026585, 387202140, 270940733, 354844484⟩, 0, 0),
  (⟨225868235, 341398909, 378785670, 235696291⟩, 0, 0),
  (⟨226671778, 188161874, 167350126, 196457240⟩, 0, 0),
  (⟨226799955, 412731798, 119584546, 432186568⟩, 0, 0),
  (⟨227416644, 486332006, 380413825, 386926619⟩, 0, 0),
  (⟨230614748, 56687109, 42947769, 346256321⟩, 0, 0),
  (⟨231184037, 319486894, 248176878, 191944983⟩, 0, 0),
  (⟨232195778, 283287582, 152372694, 51822540⟩, 0, 0),
  (⟨234892751, 316350424, 328137658, 303542801⟩, 0, 0),
  (⟨244985006, 199321275, 375597686, 255015032⟩, 0, 0),
  (⟨245786877, 471348144, 139263401, 446390729⟩, 0, 0),
  (⟨245990517, 334751765, 166025853, 254009521⟩, 1, 0),
  (⟨245990519, 228601007, 272176611, 215574010⟩, 0, 0),
  (⟨254009522, 377549792, 121672672, 322861544⟩, 0, 0),
  (⟨256020550, 11506224, 339433554, 90237450⟩, 0, 0),
  (⟨258653042, 108285646, 488671108, 433524559⟩, 0, 0),
  (⟨272176611, 254009522, 498059725, 121672672⟩, 0, 0),
  (⟨274263069, 156373506, 9024515, 379479023⟩, 0, 0),
  (⟨280016760, 433221274, 451401564, 144586272⟩, 0, 0),
  (⟨280475062, 332822536, 336329279, 131423249⟩, 0, 0),
  (⟨283287582, 37878984, 51822540, 447325534⟩, 0, 0),
  (⟨289375109, 283755553, 375534383, 289702148⟩, 0, 0),
  (⟨293887367, 163234535, 173630081, 391340648⟩, 0, 0),
  (⟨298095739, 106150757, 16299491, 163468788⟩, 7, 0),
  (⟨298095740, 101638500, 20811748, 125033277⟩, 1, 0),
  (⟨298665028, 368950542, 221528600, 9157450⟩, 0, 0),
  (⟨301602484, 411473047, 497270357, 198397554⟩, 0, 0),
  (⟨302607995, 46903496, 287698524, 197392043⟩, 0, 0),
  (⟨302607997, 440752779, 393849282, 158956532⟩, 0, 0),
  (⟨302607998, 232963520, 101638500, 120521019⟩, 0, 0),
  (⟨305322289, 182787529, 198397557, 88526994⟩, 3, 0),
  (⟨307751175, 298329994, 364805472, 104147136⟩, 3, 0),
  (⟨314974638, 427071985, 66911707, 163296168⟩, 0, 0),
  (⟨316350424, 63202989, 303542801, 188161874⟩, 0, 0),
  (⟨317210840, 384824770, 492725064, 374966767⟩, 0, 0),
  (⟨318218024, 488840639, 414202730, 104910996⟩, 0, 0),
  (⟨318779309, 337701984, 133419465, 212806531⟩, 0, 0),
  (⟨319486894, 124463988, 191944983, 273959184⟩, 0, 0),
  (⟨321640259, 360160282, 315272192, 390661298⟩, 0, 0),
  (⟨330880547, 368525278, 130697186, 322861545⟩, 0, 0),
  (⟨334751765, 125033277, 254009521, 479188293⟩, 0, 0),
  (⟨346186687, 144586272, 278776996, 171862382⟩, 0, 0),
  (⟨347630690, 199288235, 379086468, 421756314⟩, 0, 0),
  (⟨348439592, 214770468, 432486770, 244174436⟩, 0, 0),
  (⟨359926026, 422501183, 99536651, 140074012⟩, 0, 0),
  (⟨368514189, 91986152, 371543728, 131485849⟩, 0, 0),
  (⟨368525278, 298095739, 322861545, 16299491⟩, 0, 0),
  (⟨368950542, 230614748, 9157450, 42947769⟩, 0, 0),
  (⟨375099697, 381936270, 225731415, 124900338⟩, 0, 0),
  (⟨377549792, 298095740, 322861544, 20811748⟩, 0, 0),
  (⟨379408312, 463797645, 465855739, 389640312⟩, 0, 0),
  (⟨380046641, 22665628, 180330367, 273695456⟩, 0, 0),
  (⟨380048311, 97401765, 205229108, 43080706⟩, 0, 0),
  (⟨384215413, 231184037, 71221988, 248176878⟩, 0, 0),
  (⟨384366468, 403006733, 490039052, 300861547⟩, 0, 0),
  (⟨384824770, 302607995, 374966767, 287698524⟩, 0, 0),
  (⟨385250033, 394083535, 224731461, 318859060⟩, 0, 0),
  (⟨385250034, 196691492, 99698184, 208196044⟩, 0, 0),
  (⟨394083535, 158325611, 318859060, 182787532⟩, 0, 0),
  (⟨398361541, 379479022, 298095740, 500000040⟩, 3, 3),
  (⟨404246499, 22763853, 289800374, 18882519⟩, 0, 0),
  (⟨404815785, 497865154, 282727967, 441442245⟩, 0, 0),
  (⟨408890154, 469521816, 465758395, 437367887⟩, 0, 0),
  (⟨413403948, 167350123, 54735003, 432854082⟩, 0, 0),
  (⟨418849340, 174625103, 180886897, 273328266⟩, 0, 0),
  (⟨420357652, 220084594, 348829933, 363660707⟩, 0, 0),
  (⟨420824598, 317882988, 389572948, 402972024⟩, 0, 0),
  (⟨422501183, 404246499, 140074012, 289800374⟩, 0, 0),
  (⟨424110812, 195989270, 334592605, 399685810⟩, 0, 0),
  (⟨427071985, 80826751, 163296168, 149799081⟩, 0, 0),
  (⟨434236902, 230380493, 467213564, 459612422⟩, 0, 0),
  (⟨436797052, 205687410, 316350424, 101638500⟩, 4, 0),
  (⟨440752779, 346623508, 158956532, 271548778⟩, 0, 0),
  (⟨444497295, 85895540, 27339416, 148948783⟩, 0, 0),
  (⟨454339023, 470295045, 12589661, 276274093⟩, 0, 0),
  (⟨461564528, 4512257, 495487784, 500000040⟩, 0, 7),
  (⟨461695794, 495120592, 202909815, 423129016⟩, 0, 0),
  (⟨465069606, 421158434, 265499844, 188672491⟩, 0, 0),
  (⟨468017104, 217441607, 441478843, 70418454⟩, 0, 0),
  (⟨470720308, 468211673, 341674430, 106150759⟩, 8, 0),
  (⟨471523850, 314974638, 130238886, 66911707⟩, 3, 0),
  (⟨471727493, 364438283, 470941355, 297659516⟩, 0, 0),
  (⟨480679629, 283186270, 471913316, 211497978⟩, 0, 0),
  (⟨483399752, 188906743, 145522744, 260487604⟩, 0, 0),
  (⟨483700550, 336531253, 284426031, 228601007⟩, 0, 0),
  (⟨486332006, 91035629, 386926619, 321490515⟩, 0, 0),
  (⟨486685966, 67013025, 90542401, 257201390⟩, 0, 0),
  (⟨487337517, 226466119, 177354786, 320485004⟩, 0, 0),
  (⟨489837078, 427772540, 236847945, 125469500⟩, 0, 0),
  (⟨489837080, 321621782, 342998703, 87033989⟩, 7, 0),
  (⟨490842591, 457052272, 133426870, 86028478⟩, 7, 0),
  (⟨490975526, 120521018, 201904302, 393849284⟩, 0, 0),
  (⟨491904158, 209821984, 334355018, 47394836⟩, 0, 0)
]

private def m46Map : MatMap := MatMap.ofSorted m46Entries
private def m46As : List Mat2Mod := m46WitnessAWords.map (evalMat m46Rep)
private def m46Ais : List Mat2Mod := m46As.map (matInvMod m46Rep.modulus)
private def m46Bs : List Mat2Mod := m46WitnessBWords.map (evalMat m46Rep)

private theorem m46Rep_ok : checkRep relsM46 m46Rep = true := by
  decide +kernel

private theorem m46Prods_ok :
    checkAllProductsInMap m46Rep.modulus m46As m46Bs m46Map = true := by
  decide +kernel

private theorem m46Map_ok :
    m46Map.all (checkTranslate m46Rep.modulus m46As m46Ais m46Bs) = true := by
  decide +kernel

/-- All-translate exclusion of exact two-sided units on `m016(-2, 3)` (`M46Pres`). -/
theorem m46_witness_no_exact_twoSided_unit_all_translates
    {R : Type*} [Semiring R] [Nontrivial R] [NoZeroDivisors R] :
    ∀ (g₀ : M46Pres) (u : (MonoidAlgebra R M46Pres)ˣ),
      (u : MonoidAlgebra R M46Pres).coeff.support =
        m46WitnessA.map ⟨(g₀⁻¹ * ·), mul_right_injective g₀⁻¹⟩ →
      ((u⁻¹ : (MonoidAlgebra R M46Pres)ˣ) : MonoidAlgebra R M46Pres).coeff.support =
        m46WitnessB → False :=
  no_twoSided_unit_of_matMap relsM46 m46Rep m46WitnessAWords m46WitnessBWords m46Map
    m46Rep_ok m46Prods_ok m46Map_ok

private def m46Dict : List (Word2 × List RewriteStep) := [
  (parseWord2 "", []),
  (parseWord2 "AbAAbAAbAAAbAAbAAAbAAbAAbAAbAAbAAAbAAbAAAbAAbAAbAAAbAAbAAAbAAbAA",
    [
      ri 1 0 8, ri 14 0 8, ri 33 0 8, ri 7 0 8, rf 1 1 11, ri 3 0 8,
      ri 8 0 8, rf 0 1 8, ri 5 0 8, rf 0 1 10, ri 0 0 2
    ]),
  (parseWord2 "BBaaBaaBBA", [rf 0 0 0]),
  (parseWord2 "aBBaaBaaBBBaaBaaaBaaBaaaBaaBaaBaaaBaaBaaaBaaBaaBaaBaaBaaaBaaBaaaBaaBaaBa",
    [
      rf 1 0 0, rf 63 0 2, rf 46 0 2, rf 23 0 2, rf 45 0 2, ri 49 1 3,
      rf 33 0 2, rf 26 0 2, ri 32 1 6, rf 13 0 2, ri 16 1 4, rf 10 0 8
    ])
]

private def m46Mod2Fam0 : List EdgeCert := [
  ⟨0, 0, 18, 18, 3, 0, false, 1⟩, ⟨0, 4, 1, 3, 0, 0, false, 1⟩,
  ⟨0, 5, 18, 4, 1, 0, true, 1⟩, ⟨0, 6, 1, 5, 0, 0, false, 1⟩,
  ⟨0, 10, 18, 9, 1, 0, true, 1⟩, ⟨0, 11, 1, 10, 0, 0, false, 1⟩,
  ⟨0, 12, 18, 11, 1, 0, true, 1⟩, ⟨0, 16, 1, 15, 0, 0, false, 1⟩,
  ⟨0, 17, 18, 16, 1, 0, true, 1⟩, ⟨0, 18, 1, 17, 0, 0, false, 1⟩,
  ⟨1, 9, 2, 8, 0, 0, false, 1⟩, ⟨2, 14, 3, 15, 0, 0, false, 1⟩,
  ⟨3, 1, 4, 0, 0, 0, false, 1⟩, ⟨3, 7, 4, 6, 0, 0, false, 1⟩,
  ⟨3, 8, 4, 7, 0, 0, false, 1⟩, ⟨3, 13, 4, 12, 0, 0, false, 1⟩,
  ⟨3, 14, 4, 13, 0, 0, false, 1⟩, ⟨4, 2, 5, 3, 0, 0, false, 1⟩,
  ⟨5, 1, 6, 0, 0, 0, false, 1⟩, ⟨6, 4, 7, 3, 0, 0, false, 1⟩,
  ⟨7, 4, 8, 3, 0, 0, false, 1⟩, ⟨8, 2, 9, 1, 0, 0, false, 1⟩,
  ⟨9, 2, 10, 3, 0, 0, false, 1⟩, ⟨10, 1, 11, 0, 0, 0, false, 1⟩,
  ⟨11, 2, 12, 3, 0, 0, false, 1⟩, ⟨12, 4, 13, 3, 0, 0, false, 1⟩,
  ⟨13, 4, 14, 3, 0, 0, false, 1⟩, ⟨14, 2, 15, 3, 0, 0, false, 1⟩,
  ⟨15, 1, 16, 0, 0, 0, false, 1⟩, ⟨16, 2, 17, 3, 0, 0, false, 1⟩,
  ⟨17, 1, 18, 0, 0, 0, false, 1⟩
]

private def m46Mod2Fam1 : List EdgeCert := [
  ⟨0, 17, 18, 16, 1, 0, true, 1⟩, ⟨0, 18, 1, 17, 0, 0, false, 1⟩,
  ⟨1, 2, 2, 1, 0, 0, false, 1⟩, ⟨1, 4, 2, 3, 0, 0, false, 1⟩,
  ⟨1, 9, 2, 8, 0, 0, false, 1⟩, ⟨1, 11, 2, 10, 0, 0, false, 1⟩,
  ⟨1, 16, 2, 15, 0, 0, false, 1⟩, ⟨2, 2, 3, 3, 0, 0, false, 1⟩,
  ⟨2, 4, 3, 5, 0, 0, false, 1⟩, ⟨2, 9, 3, 10, 0, 0, false, 1⟩,
  ⟨2, 11, 3, 12, 0, 0, false, 1⟩, ⟨2, 14, 3, 15, 0, 0, false, 1⟩,
  ⟨3, 1, 4, 0, 0, 0, false, 1⟩, ⟨3, 2, 4, 1, 0, 0, false, 1⟩,
  ⟨3, 6, 4, 5, 0, 0, false, 1⟩, ⟨3, 7, 4, 6, 0, 0, false, 1⟩,
  ⟨3, 8, 4, 7, 0, 0, false, 1⟩, ⟨3, 13, 4, 12, 0, 0, false, 1⟩,
  ⟨3, 14, 4, 13, 0, 0, false, 1⟩, ⟨4, 18, 5, 0, 2, 1, true, 1⟩,
  ⟨5, 1, 6, 0, 0, 0, false, 1⟩, ⟨6, 4, 7, 3, 0, 0, false, 1⟩,
  ⟨7, 4, 8, 3, 0, 0, false, 1⟩, ⟨8, 2, 9, 1, 0, 0, false, 1⟩,
  ⟨9, 2, 10, 3, 0, 0, false, 1⟩, ⟨10, 1, 11, 0, 0, 0, false, 1⟩,
  ⟨11, 2, 12, 3, 0, 0, false, 1⟩, ⟨12, 4, 13, 3, 0, 0, false, 1⟩,
  ⟨13, 4, 14, 3, 0, 0, false, 1⟩, ⟨14, 2, 15, 3, 0, 0, false, 1⟩,
  ⟨15, 1, 16, 0, 0, 0, false, 1⟩, ⟨16, 2, 17, 3, 0, 0, false, 1⟩,
  ⟨17, 1, 18, 0, 0, 0, false, 1⟩
]

private def m46Mod2Fam2 : List EdgeCert := [
  ⟨0, 0, 18, 18, 3, 0, false, 1⟩, ⟨0, 4, 1, 3, 0, 0, false, 1⟩,
  ⟨0, 10, 18, 9, 1, 0, true, 1⟩, ⟨0, 11, 1, 10, 0, 0, false, 1⟩,
  ⟨0, 12, 18, 11, 1, 0, true, 1⟩, ⟨0, 16, 1, 15, 0, 0, false, 1⟩,
  ⟨1, 18, 2, 17, 0, 0, false, 1⟩, ⟨2, 2, 3, 3, 0, 0, false, 1⟩,
  ⟨2, 4, 3, 5, 0, 0, false, 1⟩, ⟨2, 16, 3, 17, 0, 0, false, 1⟩,
  ⟨3, 2, 4, 1, 0, 0, false, 1⟩, ⟨4, 14, 5, 15, 0, 0, false, 1⟩,
  ⟨5, 13, 6, 12, 0, 0, false, 1⟩, ⟨6, 11, 7, 10, 0, 0, false, 1⟩,
  ⟨7, 11, 8, 10, 0, 0, false, 1⟩, ⟨8, 14, 9, 13, 0, 0, false, 1⟩,
  ⟨9, 4, 10, 5, 0, 0, false, 1⟩, ⟨10, 2, 11, 1, 0, 0, false, 1⟩,
  ⟨10, 7, 11, 6, 0, 0, false, 1⟩, ⟨10, 8, 11, 7, 0, 0, false, 1⟩,
  ⟨11, 4, 12, 5, 0, 0, false, 1⟩, ⟨12, 6, 13, 5, 0, 0, false, 1⟩,
  ⟨13, 9, 14, 8, 0, 0, false, 1⟩, ⟨14, 4, 15, 5, 0, 0, false, 1⟩,
  ⟨15, 2, 16, 1, 0, 0, false, 1⟩, ⟨16, 4, 17, 5, 0, 0, false, 1⟩,
  ⟨17, 1, 18, 0, 0, 0, false, 1⟩
]

private def m46Mod2Fam3 : List EdgeCert := [
  ⟨0, 0, 18, 18, 3, 0, false, 1⟩, ⟨0, 4, 1, 3, 0, 0, false, 1⟩,
  ⟨0, 5, 18, 4, 1, 0, true, 1⟩, ⟨0, 6, 1, 5, 0, 0, false, 1⟩,
  ⟨0, 10, 18, 9, 1, 0, true, 1⟩, ⟨0, 11, 1, 10, 0, 0, false, 1⟩,
  ⟨0, 12, 18, 11, 1, 0, true, 1⟩, ⟨0, 16, 1, 15, 0, 0, false, 1⟩,
  ⟨0, 17, 18, 16, 1, 0, true, 1⟩, ⟨0, 18, 1, 17, 0, 0, false, 1⟩,
  ⟨1, 9, 2, 8, 0, 0, false, 1⟩, ⟨2, 14, 3, 15, 0, 0, false, 1⟩,
  ⟨3, 2, 4, 1, 0, 0, false, 1⟩, ⟨3, 7, 4, 6, 0, 0, false, 1⟩,
  ⟨3, 8, 4, 7, 0, 0, false, 1⟩, ⟨3, 13, 4, 12, 0, 0, false, 1⟩,
  ⟨3, 14, 4, 13, 0, 0, false, 1⟩, ⟨4, 2, 5, 3, 0, 0, false, 1⟩,
  ⟨5, 1, 6, 0, 0, 0, false, 1⟩, ⟨6, 4, 7, 3, 0, 0, false, 1⟩,
  ⟨7, 4, 8, 3, 0, 0, false, 1⟩, ⟨8, 2, 9, 1, 0, 0, false, 1⟩,
  ⟨9, 2, 10, 3, 0, 0, false, 1⟩, ⟨10, 1, 11, 0, 0, 0, false, 1⟩,
  ⟨11, 2, 12, 3, 0, 0, false, 1⟩, ⟨12, 4, 13, 3, 0, 0, false, 1⟩,
  ⟨13, 4, 14, 3, 0, 0, false, 1⟩, ⟨14, 2, 15, 3, 0, 0, false, 1⟩,
  ⟨15, 1, 16, 0, 0, 0, false, 1⟩, ⟨16, 2, 17, 3, 0, 0, false, 1⟩,
  ⟨17, 2, 18, 1, 0, 0, false, 1⟩
]

private def m46Mod2Families : List (List EdgeCert) :=
  [m46Mod2Fam0, m46Mod2Fam1, m46Mod2Fam2, m46Mod2Fam3]

private def m46Mod8Certs : List EdgeCert := [
  ⟨0, 0, 18, 18, 3, 0, false, -1⟩, ⟨0, 4, 1, 3, 0, 0, false, 1⟩,
  ⟨1, 2, 2, 1, 0, 0, false, 1⟩, ⟨2, 2, 3, 3, 0, 0, false, -3⟩,
  ⟨2, 9, 3, 10, 0, 0, false, 1⟩, ⟨2, 11, 3, 12, 0, 0, false, 1⟩,
  ⟨2, 14, 3, 15, 0, 0, false, 1⟩, ⟨2, 16, 3, 17, 0, 0, false, 1⟩,
  ⟨3, 1, 4, 0, 0, 0, false, 3⟩, ⟨3, 2, 4, 1, 0, 0, false, -3⟩,
  ⟨3, 4, 4, 3, 0, 0, false, 2⟩, ⟨3, 6, 4, 5, 0, 0, false, -1⟩,
  ⟨3, 7, 4, 6, 0, 0, false, -1⟩, ⟨3, 8, 4, 7, 0, 0, false, -1⟩,
  ⟨3, 9, 4, 8, 0, 0, false, -1⟩, ⟨3, 11, 4, 10, 0, 0, false, -1⟩,
  ⟨3, 13, 4, 12, 0, 0, false, -1⟩, ⟨3, 14, 4, 13, 0, 0, false, -1⟩,
  ⟨3, 16, 4, 15, 0, 0, false, -1⟩, ⟨3, 18, 4, 17, 0, 0, false, -1⟩,
  ⟨4, 4, 5, 5, 0, 0, false, 1⟩, ⟨5, 1, 6, 0, 0, 0, false, 1⟩,
  ⟨6, 4, 7, 3, 0, 0, false, 1⟩, ⟨7, 4, 8, 3, 0, 0, false, 1⟩,
  ⟨8, 2, 9, 1, 0, 0, false, 1⟩, ⟨9, 2, 10, 3, 0, 0, false, 1⟩,
  ⟨10, 1, 11, 0, 0, 0, false, 1⟩, ⟨11, 2, 12, 3, 0, 0, false, 1⟩,
  ⟨12, 4, 13, 3, 0, 0, false, 1⟩, ⟨13, 4, 14, 3, 0, 0, false, 1⟩,
  ⟨14, 2, 15, 3, 0, 0, false, 1⟩, ⟨15, 1, 16, 0, 0, 0, false, 1⟩,
  ⟨16, 2, 17, 3, 0, 0, false, 1⟩, ⟨17, 1, 18, 0, 0, 0, false, 1⟩
]

private theorem m46Mod2Fam0_ok :
    checkSyzygy relsM46 m46Rep m46WitnessAWords m46WitnessBWords
      m46Dict 2 m46Mod2Fam0 = true := by
  decide +kernel

private theorem m46Mod2Fam1_ok :
    checkSyzygy relsM46 m46Rep m46WitnessAWords m46WitnessBWords
      m46Dict 2 m46Mod2Fam1 = true := by
  decide +kernel

private theorem m46Mod2Fam2_ok :
    checkSyzygy relsM46 m46Rep m46WitnessAWords m46WitnessBWords
      m46Dict 2 m46Mod2Fam2 = true := by
  decide +kernel

private theorem m46Mod2Fam3_ok :
    checkSyzygy relsM46 m46Rep m46WitnessAWords m46WitnessBWords
      m46Dict 2 m46Mod2Fam3 = true := by
  decide +kernel

private theorem m46Mod2EmptyInter_ok :
    checkEmptyIntersection m46Rep m46WitnessAWords m46WitnessBWords
      m46Mod2Families = true := by
  decide +kernel

private theorem m46Mod8_ok :
    checkSyzygy relsM46 m46Rep m46WitnessAWords m46WitnessBWords
      m46Dict 8 m46Mod8Certs = true := by
  decide +kernel

/-- **Theorem 13 (Proved): Double-fibre exclusion on `m016(-2, 3)` (`M46Pres`) over real and small
cyclotomic fields.** -/
theorem m46_witness_no_onesided_unit_or_zd_over_real_fields
    {K : Type*} [Field K] :
    ((¬ IsSquare (-1 : K)) →
      ∀ u v : MonoidAlgebra K M46Pres,
        u.coeff.support = m46WitnessA → v.coeff.support = m46WitnessB →
        (u * v = 0 ∨ ∃ g₀ : M46Pres, u * v = MonoidAlgebra.single g₀ 1) → False) ∧
    (∀ u v : MonoidAlgebra K M46Pres,
      u.coeff.support = m46WitnessA → v.coeff.support = m46WitnessB →
      u * v = 0 → ∃ ζ : K, ζ ^ 8 = -1) := by
  classical
  constructor
  · intro hnosq u v hA hB heq
    have hA' : u.coeff.support = (m46WitnessAWords.map (evalPres2 relsM46)).toFinset := by
      rw [hA]; unfold m46WitnessA; congr 1
    have hB' : v.coeff.support = (m46WitnessBWords.map (evalPres2 relsM46)).toFinset := by
      rw [hB]; unfold m46WitnessB; congr 1
    have hrun : ∀ certs : List EdgeCert,
        checkSyzygy relsM46 m46Rep m46WitnessAWords m46WitnessBWords
          m46Dict 2 certs = true →
        (u * v = 0 ∨ ∃ g₀ : M46Pres, u * v = MonoidAlgebra.single g₀ 1 ∧
          ∀ p ∈ certs.map (edgeCertToEdge relsM46 m46WitnessAWords m46WitnessBWords),
            p.1.prod ≠ g₀) → False := by
      intro certs hchk hcond
      have hs := checkSyzygy_sound relsM46 m46Rep m46WitnessAWords m46WitnessBWords m46Dict 2
        certs hchk
      rcases hs with ⟨hvalid, hdegA, hdegB, hodd, _⟩
      have hroot : ∃ ζ : K, ζ ^ 2 = -1 :=
        HypUnit.Proved.doubleFibre_leftOnly_forces_root_neg_one 2 u v
          (certs.map (edgeCertToEdge relsM46 m46WitnessAWords m46WitnessBWords))
          (by rwa [hA', hB']) (by rwa [hA']) (by rwa [hB']) hodd hcond
      obtain ⟨ζ, hζ⟩ := hroot
      exact hnosq ⟨ζ, by rw [← hζ, sq]⟩
    rcases heq with h0 | ⟨g₀, h1⟩
    · exact hrun m46Mod2Fam0 m46Mod2Fam0_ok (Or.inl h0)
    · obtain ⟨certs, hmem, havoid⟩ := exists_avoiding_syzygy relsM46 m46Rep
        m46WitnessAWords m46WitnessBWords m46Mod2Families m46Rep_ok m46Mod2EmptyInter_ok g₀
      simp only [m46Mod2Families, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact hrun m46Mod2Fam0 m46Mod2Fam0_ok (Or.inr ⟨g₀, h1, havoid⟩)
      · exact hrun m46Mod2Fam1 m46Mod2Fam1_ok (Or.inr ⟨g₀, h1, havoid⟩)
      · exact hrun m46Mod2Fam2 m46Mod2Fam2_ok (Or.inr ⟨g₀, h1, havoid⟩)
      · exact hrun m46Mod2Fam3 m46Mod2Fam3_ok (Or.inr ⟨g₀, h1, havoid⟩)
  · intro u v hA hB h0
    have hA' : u.coeff.support = (m46WitnessAWords.map (evalPres2 relsM46)).toFinset := by
      rw [hA]; unfold m46WitnessA; congr 1
    have hB' : v.coeff.support = (m46WitnessBWords.map (evalPres2 relsM46)).toFinset := by
      rw [hB]; unfold m46WitnessB; congr 1
    have hs := checkSyzygy_sound relsM46 m46Rep m46WitnessAWords m46WitnessBWords m46Dict 8
      m46Mod8Certs m46Mod8_ok
    rcases hs with ⟨hvalid, hdegA, hdegB, hodd, _⟩
    exact HypUnit.Proved.doubleFibre_leftOnly_forces_root_neg_one 8 u v
      (m46Mod8Certs.map (edgeCertToEdge relsM46 m46WitnessAWords m46WitnessBWords))
      (by rwa [hA', hB']) (by rwa [hA']) (by rwa [hB']) hodd (Or.inl h0)

end HypUnit.WitnessM46
