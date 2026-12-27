/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Units.CharZero.H4ProofA

/-!
# `H4.h4Ball 2` Balanced `TreeAction` LRAT Proof Shard `H4ProofC`

Balanced `BinTree TreeAction` shard of the trimmed `724`-step pure-RUP LRAT
certificate for `H4.h4Ball 2`.
-/

@[expose] public section

namespace Units0.Proved.H4Data

open Units0.Proved.KernelLRAT

/-- Proof subtree `0`. -/
def h4Ball2ProofTreeCP0 : BinTree TreeAction :=
  let a0 : TreeAction := .addRup 4559
      [(55, false), (32, false)]
      (.node (n4 (l8 4553 4557 4556 328 4558 3704 1086 1090) (l8 1150 1081 2887 4214 425 4542
        1525 3802) (l8 2960 1608 1663 4525 1999 1528 2957 3779) (l8 2304 2365 1111 3177 1636
        3229 1329 285)) (l4 2199 1267 3746 2125))
  let a1 : TreeAction := .addRup 4560
      [(14, true), (32, false)]
      (.node (.node (n4 (l8 4559 284 4553 4557 4556 328 4558 3704) (l8 1086 1090 1150 1081
        2887 4214 1904 4054) (l8 1382 425 243 851 764 1102 1099 1075) (l8 249 1814 4032 1292
        74 298 216 4542)) (n4 (l8 1525 3802 2960 1608 1642 4050 2955 3773) (l8 2043 2080 3259
        1552 3219 1549 4016 1528) (l8 3820 2966 1695 1732 4068 2957 3779 2304) (l8 2338 3241
        4525 1993 4072 1249 1255 1267))) (n4 (l8 2702 2889 3749 246 71 506 1202 3507) (l4 2943
        2690 1434 386) (l2 1471 213) (.leaf 4211)))
  let a2 : TreeAction := .addRup 4561
      [(32, false)]
      (.node (n4 (l8 4254 4321 4525 1993 4072 4542 1525 3802) (l8 2960 1608 1642 1546 4553 216
        4556 328) (l8 4557 4558 249 3704 1118 1205 1292 1814) (l8 1086 3959 3992 4032 1081
        1090 1099 1102)) (n4 (l8 1147 1150 3180 2887 243 4214 764 1904) (l8 4054 4560 1290
        4450 71 245 1163 2892) (l2 2690 1257) (.leaf 386)))
  let a3 : TreeAction := .addRup 4562
      [(61, false)]
      (l2 4561 41)
  let a4 : TreeAction := .addRup 4563
      [(90, false)]
      (l2 4561 128)
  let a5 : TreeAction := .addRup 4564
      [(119, false)]
      (l2 4561 215)
  let a6 : TreeAction := .addRup 4565
      [(148, false)]
      (l2 4561 302)
  let a7 : TreeAction := .addRup 4566
      [(177, false)]
      (l2 4561 389)
  let a8 : TreeAction := .addRup 4567
      [(206, false)]
      (l2 4561 476)
  let a9 : TreeAction := .addRup 4568
      [(235, false)]
      (l2 4561 563)
  let a10 : TreeAction := .addRup 4569
      [(293, false)]
      (l2 4561 737)
  let a11 : TreeAction := .addRup 4570
      [(322, false)]
      (l2 4561 824)
  let a12 : TreeAction := .addRup 4571
      [(351, false)]
      (l2 4561 911)
  let a13 : TreeAction := .addRup 4572
      [(409, false)]
      (l2 4561 1085)
  let a14 : TreeAction := .addRup 4573
      [(438, false)]
      (l2 4561 1172)
  let a15 : TreeAction := .addRup 4574
      [(467, false)]
      (l2 4561 1259)
  let t0 := (.node (.node (.leaf a0) (.leaf a1)) (.node (.leaf a2) (.leaf a3)))
  let t1 := (.node (.node (.leaf a4) (.leaf a5)) (.node (.leaf a6) (.leaf a7)))
  let t2 := (.node (.node (.leaf a8) (.leaf a9)) (.node (.leaf a10) (.leaf a11)))
  let t3 := (.node (.node (.leaf a12) (.leaf a13)) (.node (.leaf a14) (.leaf a15)))
  (.node (.node t0 t1) (.node t2 t3))

/-- Proof subtree `1`. -/
def h4Ball2ProofTreeCP1 : BinTree TreeAction :=
  let a0 : TreeAction := .addRup 4575
      [(496, false)]
      (l2 4561 1346)
  let a1 : TreeAction := .addRup 4576
      [(525, false)]
      (l2 4561 1433)
  let a2 : TreeAction := .addRup 4577
      [(554, false)]
      (l2 4561 1520)
  let a3 : TreeAction := .addRup 4578
      [(583, false)]
      (l2 4561 1607)
  let a4 : TreeAction := .addRup 4579
      [(612, false)]
      (l2 4561 1694)
  let a5 : TreeAction := .addRup 4580
      [(641, false)]
      (l2 4561 1781)
  let a6 : TreeAction := .addRup 4581
      [(670, false)]
      (l2 4561 1868)
  let a7 : TreeAction := .addRup 4582
      [(699, false)]
      (l2 4561 1955)
  let a8 : TreeAction := .addRup 4583
      [(728, false)]
      (l2 4561 2042)
  let a9 : TreeAction := .addRup 4584
      [(757, false)]
      (l2 4561 2129)
  let a10 : TreeAction := .addRup 4585
      [(786, false)]
      (l2 4561 2216)
  let a11 : TreeAction := .addRup 4586
      [(815, false)]
      (l2 4561 2303)
  let a12 : TreeAction := .addRup 4587
      [(873, false)]
      (l2 4561 2477)
  let a13 : TreeAction := .addRup 4588
      [(162, false)]
      (l2 4577 2953)
  let a14 : TreeAction := .addRup 4589
      [(168, false)]
      (l2 4578 2959)
  let a15 : TreeAction := .addRup 4590
      [(220, false)]
      (l2 4578 3768)
  let t0 := (.node (.node (.leaf a0) (.leaf a1)) (.node (.leaf a2) (.leaf a3)))
  let t1 := (.node (.node (.leaf a4) (.leaf a5)) (.node (.leaf a6) (.leaf a7)))
  let t2 := (.node (.node (.leaf a8) (.leaf a9)) (.node (.leaf a10) (.leaf a11)))
  let t3 := (.node (.node (.leaf a12) (.leaf a13)) (.node (.leaf a14) (.leaf a15)))
  (.node (.node t0 t1) (.node t2 t3))

/-- Proof subtree `2`. -/
def h4Ball2ProofTreeCP2 : BinTree TreeAction :=
  let a0 : TreeAction := .addRup 4591
      [(171, false)]
      (l2 4579 2965)
  let a1 : TreeAction := .addRup 4592
      [(249, false)]
      (l2 4579 3770)
  let a2 : TreeAction := .addRup 4593
      [(197, false)]
      (l2 4581 2977)
  let a3 : TreeAction := .addRup 4594
      [(200, false)]
      (l2 4582 2983)
  let a4 : TreeAction := .addRup 4595
      [(163, false)]
      (l2 4583 3772)
  let a5 : TreeAction := .addRup 4596
      [(192, false)]
      (l2 4584 3774)
  let a6 : TreeAction := .addRup 4597
      [(226, false)]
      (l2 4585 3001)
  let a7 : TreeAction := .addRup 4598
      [(221, false)]
      (l2 4585 3776)
  let a8 : TreeAction := .addRup 4599
      [(164, false)]
      (l2 4586 3778)
  let a9 : TreeAction := .addRup 4600
      [(258, false)]
      (l2 4587 3019)
  let a10 : TreeAction := .addRup 4601
      [(251, false)]
      (l2 4587 3782)
  let a11 : TreeAction := .addRup 4602
      [(556, false)]
      (l2 4589 3803)
  let a12 : TreeAction := .addRup 4603
      [(557, false)]
      (l2 4591 3821)
  let a13 : TreeAction := .addRup 4604
      [(585, false)]
      (l2 4597 3805)
  let a14 : TreeAction := .addRup 4605
      [(730, false)]
      (l2 4598 2992)
  let a15 : TreeAction := .addRup 4606
      [(615, false)]
      (l2 4600 3825)
  let t0 := (.node (.node (.leaf a0) (.leaf a1)) (.node (.leaf a2) (.leaf a3)))
  let t1 := (.node (.node (.leaf a4) (.leaf a5)) (.node (.leaf a6) (.leaf a7)))
  let t2 := (.node (.node (.leaf a8) (.leaf a9)) (.node (.leaf a10) (.leaf a11)))
  let t3 := (.node (.node (.leaf a12) (.leaf a13)) (.node (.leaf a14) (.leaf a15)))
  (.node (.node t0 t1) (.node t2 t3))

/-- Proof subtree `3`. -/
def h4Ball2ProofTreeCP3 : BinTree TreeAction :=
  let a0 : TreeAction := .addRup 4607
      [(818, false)]
      (l2 4601 3012)
  let a1 : TreeAction := .addRup 4608
      [(170, false)]
      (l2 4604 2963)
  let a2 : TreeAction := .addRup 4609
      [(173, false)]
      (l2 4606 2969)
  let a3 : TreeAction := .addRup 4610
      [(29, true), (533, true), (555, true), (294, true), (149, true), (747, true),
        (719, true), (633, true), (571, true), (773, true), (655, true), (191, true),
        (104, true), (75, true), (243, true), (607, true), (614, true), (237, true),
        (332, true), (303, true), (100, true), (333, true), (101, true), (321, true),
        (292, true), (89, true), (363, true), (35, true), (2, false), (14, false)]
      (.node (.node (n4 (l8 4430 4431 4151 4166 4565 4569 4302 4570) (l8 4356 4237 4562 4566
        4416 4365 4312 4247) (l8 4207 3806 2051 2993 920 485 1305 1217) (l8 3206 4052 1329 545
        3823 1478 3254 4060)) (n4 (l8 1335 2291 1937 608 3010 1314 2357 32) (l8 119 293 1511
        2740 1275 230 317 404) (l8 1187 2587 2842 1254 3665 35 209 1166) (l4 2557 3394 228
        234))) (.node (l2 1097 1277) (.leaf 2554)))
  let a4 : TreeAction := .addRup 4611
      [(29, false), (406, true), (430, true), (423, true), (478, true), (41, true),
        (14, false)]
      (.node (l8 4431 4572 1305 1130 1634 3183 1296 1643) (l4 1286 1077 4450 1102))
  let a5 : TreeAction := .addRup 4612
      [(31, true), (41, true), (157, true), (35, true), (2, false), (14, false)]
      (n4 (n4 (l8 4433 4430 4431 4572 4574 4404 4575 4238) (l8 4302 503 1305 1130 1634 3183
        1296 251) (l8 1094 590 3717 2899 1382 947 338 2156) (l8 1547 68 1181 311 1478 3254
        4060 1335)) (n4 (l8 1682 4138 1314 269 1326 194 125 212) (l8 734 821 1169 1256 1343
        1517 1691 1778) (l8 1865 2039 3702 2889 3710 2923 3742 249) (l8 246 255 1266 288 161
        335 422 509)) (n4 (l8 857 1205 1292 1466 1553 1727 158 593) (l8 767 854 1202 2159 863
        1472 569 917) (l8 1700 1679 3730 3734 3992 3191 3219 3225) (l8 2929 2684 4024 2874 258
        264 1311 1323)) (n4 (l8 276 1317 3697 83 170 431 1823 89) (l8 2177 266 1571 1757 2015
        2099 2919 1263) (l8 305 740 1523 4611 1685 4610 2754 1457) (.leaf 1284)))
  let a6 : TreeAction := .addRup 4613
      [(128, true), (157, true), (35, true), (2, false), (14, false)]
      (.node (l8 4572 2888 243 1547 4612 1083 1257 1126) (l4 2892 3180 245 1290))
  let a7 : TreeAction := .addRup 4614
      [(128, false), (756, true), (14, false)]
      (.node (n4 (l8 4431 4281 4338 1305 1217 3206 4052 1329) (l8 2198 4043 2000 242 2887 1287
        1081 1082) (l8 3146 1113 2127 1118 2158 2337 4024 2365) (l2 1317 3174)) (.leaf 1664))
  let a8 : TreeAction := .addRup 4615
      [(756, true), (189, true), (2, false), (14, false)]
      (.node (.node (l8 4431 1305 1217 3206 4052 1329 284 3748) (l4 1269 4614 243 4613))
        (.leaf 329))
  let a9 : TreeAction := .addRup 4616
      [(189, true), (2, false), (14, false)]
      (.node (l8 4431 1305 1217 3206 4052 1329 284 4615) (l4 2125 3749 4462 1268))
  let a10 : TreeAction := .addRup 4617
      [(189, false), (14, false)]
      (.node (l8 4433 4446 4375 4305 4410 1326 1238 3214) (l8 424 425 462 1992 1296 1157 1966
        3880))
  let a11 : TreeAction := .addRup 4618
      [(44, false), (433, true), (14, false)]
      (.node (.node (l8 4433 4375 4305 4410 1326 1238 3214 1992) (l2 1296 1966)) (.leaf 3880))
  let a12 : TreeAction := .addRup 4619
      [(12, false), (41, true), (24, true), (35, true), (4, true), (22, true), (56, true),
        (14, false)]
      (.node (n4 (n4 (l8 4430 4404 4431 4335 4284 4338 4281 4572) (l8 4573 4420 4437 4413 4432
        4564 4331 4319) (l8 4263 4367 4250 4566 4416 4365 4312 4247) (l8 4207 4617 4616 244
        329 2892 1257 299)) (n4 (l8 125 38 415 3708 1286 3145 1199 3970) (l8 1808 1547 851 764
        155 68 2167 3255) (l8 2176 2155 2119 1305 1478 3254 4060 1335) (l8 290 1442 1157 4618
        512 1355 3753 2950)) (n4 (l8 485 274 427 3760 1266 1352 569 418) (l8 394 385 1987 3211
        4065 3223 1317 1490) (l8 3260 2099 2014 1382 947 599 1679 217) (l8 211 208 205 2291
        1217 3206 4052 1329)) (n4 (l8 1937 1314 1400 3242 2357 1119 1116 1089) (l8 74 335 857
        1205 1292 1466 1553 71) (l8 767 1202 1811 131 305 1262 3387 3992) (l8 3185 3191 3219
        3203 1080 1128 1137 4005))) (.node (n4 (l8 1149 296 1823 788 1571 1299 104 1757) (l8
        3908 863 1472 3602 2684 1284 4611 1457) (l8 32 815 1163 1250 3506 3518 1101 1104) (l4
        1187 59 1277 2654)) (.node (l2 3367 1272) (.leaf 1097))))
  let a13 : TreeAction := .addRup 4620
      [(41, true), (24, true), (35, true), (4, true), (22, true), (56, true), (14, false)]
      (.node (.node (n4 (n4 (l8 4430 4363 4300 4404 4235 4301 4237 4431) (l8 4572 4568 4310
        4562 4155 4170 4303 4569) (l8 4356 4238 4566 4416 4365 4312 4247 4207) (l8 4331 4250
        4319 4263 4367 4307 4242 4354)) (n4 (l8 2161 4038 1308 89 2176 2155 1305 1478) (l8
        3254 4060 1335 203 920 3687 2884 200) (l8 746 3679 2880 485 311 4617 4616 274) (l8 427
        3760 1266 1700 3806 917 569 430)) (n4 (l8 403 391 1987 3211 4065 3223 1317 2099) (l8
        173 1948 3673 2014 1157 4618 947 1679) (l8 265 244 229 226 208 1314 1487 4031) (l8
        3245 1247 3218 3848 1682 4138 1217 3206)) (n4 (l8 4052 1329 545 3823 2291 1937 2522
        3325) (l8 2357 329 1547 2892 1257 125 821 1517) (l8 4619 1075 1096 1126 1147 4449 4611
        3180) (l8 4005 1293 32 119 293 815 1685 1772))) (.node (n4 (l8 1290 1299 335 770 857
        1553 1727 1814) (l8 3567 158 767 854 863 2919 3219 3225) (l8 4032 2754 1263 1311 1323
        1302 1284 131) (l8 305 827 1523 92 788 1571 1757 866)) (n4 (l8 1823 1457 2587 4188
        2761 3908 3928 1254) (l8 1275 35 122 296 752 1187 3371 2554) (l8 1277 1800 321 495 582
        1452 1191 4506) (l4 60 2646 1271 837)))) (.node (l2 54 841) (.leaf 2627)))
  let a14 : TreeAction := .addRup 4621
      [(41, false), (602, true), (824, true), (14, false)]
      (.node (.node (l8 4431 4281 4338 1305 1217 3206 4052 1329) (l8 2198 2000 1287 2331 3146
        2365 1117 3174)) (.leaf 1113))
  let a15 : TreeAction := .addRup 4622
      [(4, true), (22, true), (56, true), (14, false)]
      (.node (n4 (n4 (l8 4430 4306 4377 4572 4431 4404 4323 4326) (l8 3341 3343 4420 4437 4566
        4416 4365 4312) (l8 4247 4207 4617 1305 1217 3206 4052 1329) (l8 284 4616 244 1154
        1157 4618 1208 4012)) (n4 (l8 1987 3211 4065 3223 1317 1664 4621 329) (l8 2892 1257
        2126 3748 1269 485 125 1314) (l8 1139 1895 3078 2156 68 2099 4036 3252) (l8 2014 1382
        947 1679 274 211 208 2285)) (n4 (l8 4084 1478 3254 4060 1335 2291 1937 443) (l8 3793
        2357 394 427 3760 1266 569 4620) (l8 2133 2145 2154 2181 2193 2172 2160 2142) (l8 305
        1187 1283 1457 1571 104 1148 1757)) (.node (l8 1823 767 1202 1097 4005 1299 863 1472)
        (l8 3604 2121 32 1076 2686 1293 857 2162))) (l8 4038 1308 872 2177 3936 2554 2148
        1277))
  let t0 := (.node (.node (.leaf a0) (.leaf a1)) (.node (.leaf a2) (.leaf a3)))
  let t1 := (.node (.node (.leaf a4) (.leaf a5)) (.node (.leaf a6) (.leaf a7)))
  let t2 := (.node (.node (.leaf a8) (.leaf a9)) (.node (.leaf a10) (.leaf a11)))
  let t3 := (.node (.node (.leaf a12) (.leaf a13)) (.node (.leaf a14) (.leaf a15)))
  (.node (.node t0 t1) (.node t2 t3))

/-- Proof subtree `4`. -/
def h4Ball2ProofTreeCP4 : BinTree TreeAction :=
  let a0 : TreeAction := .addRup 4623
      [(22, true), (56, true), (14, false)]
      (.node (n4 (n4 (l8 4430 4431 4572 4235 4301 4422 4573 4574) (l8 4571 4562 4302 4356 4570
        4237 4358 4566) (l8 4416 4365 4312 4247 4207 1305 1217 3206) (l8 4052 1329 1154 1157
        4618 1208 4012 1382)) (n4 (l8 947 338 1679 200 4617 4616 286 265) (l8 262 256 244 229
        226 211 208 545) (l8 3823 1478 3254 4060 1335 2291 1937 284) (l8 1314 443 2974 3808
        2357 269 1987 2014)) (n4 (l8 3211 4065 3223 1317 1664 2099 4621 68) (l8 329 1547 2892
        1257 125 821 1517 1865) (l8 2039 2126 3748 1269 485 746 920 3679) (l8 2880 4622 1691
        1778 3744 438 4530 453)) (n4 (l8 2923 2906 3731 2914 176 2177 623 1148) (l8 1757 1266
        420 423 429 3671 2848 3807) (l8 569 158 767 854 1202 1289 335 857) (l8 1292 1553 1814
        1472 414 3179 2919 2684))) (.node (n4 (l8 3219 4032 587 1457 1263 4611 1311 1302) (l8
        305 392 740 1523 32 119 293 1772) (l8 92 1571 431 1823 2587 4188 1254 1275) (l8 35 818
        143 317 1187 2559 3641 408)) (l4 402 1277 1097 3367)))
  let a1 : TreeAction := .addRup 4624
      [(56, true), (14, false)]
      (n4 (n4 (l8 4430 4431 4410 4305 4375 4439 4442 4324) (l8 4330 4438 3329 3332 4155 4239
        4572 4566) (l8 4416 4365 4312 4247 4207 4617 4616 244) (l8 208 1305 1478 3254 4060
        1335 2291 1217)) (n4 (l8 3206 4052 1329 1937 1154 2522 3325 1314) (l8 2357 1157 1418
        1679 4051 4618 947 1208) (l8 1295 4012 3881 4623 1959 1965 1974 1980) (l8 2004 2007
        2013 2019 1998 1968 305 485)) (n4 (l8 1103 1277 1457 2177 1484 1571 1664 2099) (l8 626
        1148 1235 1757 1127 1823 923 1097) (l8 4021 4621 3813 3212 3040 329 1286 1547) (l8
        1962 1989 1320 2892 3180 569 857 1292)) (.node (l8 797 2015 1257 1290 4450 3101 125
        767) (l4 32 1971 2554 1187)))
  let a2 : TreeAction := .addRup 4625
      [(14, false)]
      (.node (.node (n4 (l8 4431 3300 3311 3365 4170 4447 4446 4262) (l8 4263 4448 4445 4362
        4402 1305 1130 1217) (l8 1478 3206 3254 4052 4060 1329 1335 1154) (l8 2117 3275 4617
        4616 4624 1767 1854 2550)) (n4 (l8 1941 636 462 810 984 1245 1593 1332) (l8 1696 2539
        1876 565 748 943 1207 1558) (l8 3231 2967 4122 3828 3845 4012 3223 1640) (l8 375 549
        1506 1317 4506 1664 114 4621))) (.node (l4 2807 1634 1363 3996) (.leaf 1380)))
  let a3 : TreeAction := .addRup 4626
      [(464, false)]
      (l2 4625 1249)
  let a4 : TreeAction := .addRup 4627
      [(465, false)]
      (l2 4625 1252)
  let a5 : TreeAction := .addRup 4628
      [(466, false)]
      (l2 4625 1255)
  let a6 : TreeAction := .addRup 4629
      [(468, false)]
      (l2 4625 1261)
  let a7 : TreeAction := .addRup 4630
      [(469, false)]
      (l2 4625 1264)
  let a8 : TreeAction := .addRup 4631
      [(470, false)]
      (l2 4625 1267)
  let a9 : TreeAction := .addRup 4632
      [(471, false)]
      (l2 4625 1270)
  let a10 : TreeAction := .addRup 4633
      [(472, false)]
      (l2 4625 1273)
  let a11 : TreeAction := .addRup 4634
      [(473, false)]
      (l2 4625 1276)
  let a12 : TreeAction := .addRup 4635
      [(475, false)]
      (l2 4625 1282)
  let a13 : TreeAction := .addRup 4636
      [(476, false)]
      (l2 4625 1285)
  let a14 : TreeAction := .addRup 4637
      [(477, false)]
      (l2 4625 1288)
  let a15 : TreeAction := .addRup 4638
      [(478, false)]
      (l2 4625 1291)
  let t0 := (.node (.node (.leaf a0) (.leaf a1)) (.node (.leaf a2) (.leaf a3)))
  let t1 := (.node (.node (.leaf a4) (.leaf a5)) (.node (.leaf a6) (.leaf a7)))
  let t2 := (.node (.node (.leaf a8) (.leaf a9)) (.node (.leaf a10) (.leaf a11)))
  let t3 := (.node (.node (.leaf a12) (.leaf a13)) (.node (.leaf a14) (.leaf a15)))
  (.node (.node t0 t1) (.node t2 t3))

/-- Proof subtree `5`. -/
def h4Ball2ProofTreeCP5 : BinTree TreeAction :=
  let a0 : TreeAction := .addRup 4639
      [(479, false)]
      (l2 4625 1294)
  let a1 : TreeAction := .addRup 4640
      [(480, false)]
      (l2 4625 1297)
  let a2 : TreeAction := .addRup 4641
      [(481, false)]
      (l2 4625 1300)
  let a3 : TreeAction := .addRup 4642
      [(483, false)]
      (l2 4625 1306)
  let a4 : TreeAction := .addRup 4643
      [(484, false)]
      (l2 4625 1309)
  let a5 : TreeAction := .addRup 4644
      [(486, false)]
      (l2 4625 1315)
  let a6 : TreeAction := .addRup 4645
      [(487, false)]
      (l2 4625 1318)
  let a7 : TreeAction := .addRup 4646
      [(488, false)]
      (l2 4625 1321)
  let a8 : TreeAction := .addRup 4647
      [(490, false)]
      (l2 4625 1327)
  let a9 : TreeAction := .addRup 4648
      [(491, false)]
      (l2 4625 1330)
  let a10 : TreeAction := .addRup 4649
      [(492, false)]
      (l2 4625 1333)
  let a11 : TreeAction := .addRup 4650
      [(420, false)]
      (l4 4636 4338 4281 3145)
  let a12 : TreeAction := .addRup 4651
      [(652, false)]
      (l2 4641 4033)
  let a13 : TreeAction := .addRup 4652
      [(768, false)]
      (l2 4642 4039)
  let a14 : TreeAction := .addRup 4653
      [(565, false)]
      (l2 4643 3220)
  let a15 : TreeAction := .addRup 4654
      [(567, false)]
      (l2 4644 3224)
  let t0 := (.node (.node (.leaf a0) (.leaf a1)) (.node (.leaf a2) (.leaf a3)))
  let t1 := (.node (.node (.leaf a4) (.leaf a5)) (.node (.leaf a6) (.leaf a7)))
  let t2 := (.node (.node (.leaf a8) (.leaf a9)) (.node (.leaf a10) (.leaf a11)))
  let t3 := (.node (.node (.leaf a12) (.leaf a13)) (.node (.leaf a14) (.leaf a15)))
  (.node (.node t0 t1) (.node t2 t3))

/-- Proof subtree `6`. -/
def h4Ball2ProofTreeCP6 : BinTree TreeAction :=
  let a0 : TreeAction := .addRup 4655
      [(767, false)]
      (l2 4644 4025)
  let a1 : TreeAction := .addRup 4656
      [(654, false)]
      (l2 4645 4071)
  let a2 : TreeAction := .addRup 4657
      [(623, false)]
      (l2 4646 3226)
  let a3 : TreeAction := .addRup 4658
      [(593, false)]
      (l2 4647 3230)
  let a4 : TreeAction := .addRup 4659
      [(653, false)]
      (l2 4647 4053)
  let a5 : TreeAction := .addRup 4660
      [(594, false)]
      (l2 4648 3232)
  let a6 : TreeAction := .addRup 4662
      [(769, false)]
      (l2 4649 4061)
  let a7 : TreeAction := .addRup 4663
      [(459, false)]
      (l2 4654 4064)
  let a8 : TreeAction := .addRup 4664
      [(539, false)]
      (l2 4655 3251)
  let a9 : TreeAction := .addRup 4665
      [(454, false)]
      (l2 4656 3207)
  let a10 : TreeAction := .addRup 4667
      [(453, false)]
      (l2 4659 3205)
  let a11 : TreeAction := .addRup 4669
      [(540, false)]
      (l2 4662 3253)
  let a12 : TreeAction := .addRup 4670
      [(710, false)]
      (l2 4663 3212)
  let a13 : TreeAction := .addRup 4673
      [(56, false)]
      (n4 (n4 (l8 3300 3311 3365 4170 4447 4446 4262 4263) (l8 4448 4435 4418 4361 4445 4362
        4410 4639) (l8 4305 4375 4402 4246 4324 4638 1767 1854) (l8 2550 1941 636 462 810 984
        1245 2028)) (n4 (l8 1696 1747 1849 2539 1876 1915 565 397) (l8 748 799 943 1180 1201
        1966 2967 3310) (l8 4122 3828 3028 3845 3879 375 549 2115) (l8 1506 1158 337 2038 1429
        1471 3742 288)) (.node (l4 4506 114 2807 3620) (l2 1363 860)) (.leaf 4210))
  let a14 : TreeAction := .addRup 4674
      [(85, false)]
      (l2 4673 113)
  let a15 : TreeAction := .addRup 4675
      [(114, false)]
      (l2 4673 200)
  let t0 := (.node (.node (.leaf a0) (.leaf a1)) (.node (.leaf a2) (.leaf a3)))
  let t1 := (.node (.node (.leaf a4) (.leaf a5)) (.node (.leaf a6) (.leaf a7)))
  let t2 := (.node (.node (.leaf a8) (.leaf a9)) (.node (.leaf a10) (.leaf a11)))
  let t3 := (.node (.node (.leaf a12) (.leaf a13)) (.node (.leaf a14) (.leaf a15)))
  (.node (.node t0 t1) (.node t2 t3))

/-- Proof subtree `7`. -/
def h4Ball2ProofTreeCP7 : BinTree TreeAction :=
  let a0 : TreeAction := .addRup 4676
      [(143, false)]
      (l2 4673 287)
  let a1 : TreeAction := .addRup 4677
      [(172, false)]
      (l2 4673 374)
  let a2 : TreeAction := .addRup 4678
      [(230, false)]
      (l2 4673 548)
  let a3 : TreeAction := .addRup 4679
      [(346, false)]
      (l2 4673 896)
  let a4 : TreeAction := .addRup 4680
      [(433, false)]
      (l2 4673 1157)
  let a5 : TreeAction := .addRup 4681
      [(520, false)]
      (l2 4673 1418)
  let a6 : TreeAction := .addRup 4682
      [(549, false)]
      (l2 4673 1505)
  let a7 : TreeAction := .addRup 4683
      [(578, false)]
      (l2 4673 1592)
  let a8 : TreeAction := .addRup 4684
      [(607, false)]
      (l2 4673 1679)
  let a9 : TreeAction := .addRup 4687
      [(810, false)]
      (l2 4673 2288)
  let a10 : TreeAction := .addRup 4689
      [(613, false)]
      (l2 4677 2968)
  let a11 : TreeAction := .addRup 4690
      [(673, false)]
      (l2 4678 3829)
  let a12 : TreeAction := .addRup 4691
      [(589, false)]
      (l2 4679 3131)
  let a13 : TreeAction := .addRup 4692
      [(703, false)]
      (.node (l4 4680 4375 4305 4410) (l2 4639 3881))
  let a14 : TreeAction := .addRup 4693
      [(595, false)]
      (l2 4681 4051)
  let a15 : TreeAction := .addRup 4695
      [(297, false)]
      (l4 4682 4445 4362 3844)
  let t0 := (.node (.node (.leaf a0) (.leaf a1)) (.node (.leaf a2) (.leaf a3)))
  let t1 := (.node (.node (.leaf a4) (.leaf a5)) (.node (.leaf a6) (.leaf a7)))
  let t2 := (.node (.node (.leaf a8) (.leaf a9)) (.node (.leaf a10) (.leaf a11)))
  let t3 := (.node (.node (.leaf a12) (.leaf a13)) (.node (.leaf a14) (.leaf a15)))
  (.node (.node t0 t1) (.node t2 t3))

/-- Proof subtree `8`. -/
def h4Ball2ProofTreeCP8 : BinTree TreeAction :=
  let a0 : TreeAction := .addRup 4696
      [(753, false)]
      (l2 4683 3276)
  let a1 : TreeAction := .addRup 4698
      [(745, false)]
      (l2 4687 4118)
  let a2 : TreeAction := .addRup 4702
      [(43, false), (41, true), (698, true)]
      (.node (n4 (l8 4637 4640 4443 4652 4653 4651 4650 4572) (l8 4574 4576 4575 4629 4413
        4432 4626 4564) (l8 2156 4004 3192 1547 3179 3993 851 329) (l8 1902 2163 1206 1554
        1467 1815 1119 1864)) (n4 (l8 2167 1168 1213 1516 1480 1777 1810 1102) (l8 3702 249
        256 259 262 265 3731 3739) (l8 3735 2918 423 597 510 336 385 4506) (l2 3514 75)))
  let a3 : TreeAction := .addRup 4703
      [(29, true), (361, true), (303, true), (693, true), (667, true), (89, true),
        (747, true), (237, true), (633, true), (207, true), (205, true), (600, true),
        (571, true), (0, false), (20, true), (149, true), (13, true), (16, true),
        (117, true), (413, true), (773, true), (175, true), (333, true), (360, true),
        (35, true), (719, true)]
      (.node (.node (n4 (l8 4330 4253 4318 4268 4563 4366 4648 4244) (l8 4660 4248 4311 4566
        4416 4684 4365 4312) (l8 4247 4207 4634 3283 1798 3927 1822 1240) (l8 3216 1186 1183
        1507 3266 1456 572 485)) (.node (l8 224 32 728 1337 2468 2634 3526 4195) (l8 57 78 117
        1361 947 2291 3578 3367))) (l2 96 2357))
  let a4 : TreeAction := .addRup 4704
      [(26, false), (501, true), (29, false), (361, true)]
      (l8 3354 4434 4415 4568 2373 2295 110 2804)
  let a5 : TreeAction := .addRup 4705
      [(25, false), (29, false), (208, true)]
      (.node (l8 3351 4101 4134 4248 4311 2283 2208 107) (.leaf 2799))
  let a6 : TreeAction := .addRup 4706
      [(19, false), (29, false), (573, true), (335, true), (151, true)]
      (.node (.node (l4 3293 4635 4139 1686) (l2 1743 2757)) (.leaf 89))
  let a7 : TreeAction := .addRup 4707
      [(28, false), (364, true), (29, false), (504, true), (238, true)]
      (.node (.node (l4 3366 4113 4146 2553) (l2 2469 116)) (.leaf 2820))
  let a8 : TreeAction := .addRup 4708
      [(18, false), (572, true), (29, false), (150, true), (334, true)]
      (.node (.node (l4 3279 4246 4127 1653) (l2 1599 86)) (.leaf 2749))
  let a9 : TreeAction := .addRup 4709
      [(8, true), (23, true), (10, true), (15, true), (9, true), (26, true), (18, true),
        (17, true), (28, true), (19, true), (29, false), (21, true), (294, true), (6, true),
        (5, true), (0, false), (20, true), (3, true), (13, true), (16, true), (2, true),
        (12, true), (24, true), (4, true), (354, true), (22, true)]
      (n4 (l8 4401 4625 4296 4353 4382 4302 4356 4570) (l8 4237 4307 4354 4242 841 481 4705
        586) (l8 316 226 406 751 2 141 120 53) (l4 2556 2628 35 123))
  let a10 : TreeAction := .addRup 4710
      [(8, false), (291, true), (328, true), (29, false), (647, true), (442, true),
        (175, true)]
      (.node (.node (l8 4695 4253 4268 4366 4330 4563 4318 4307) (l8 4242 4354 3927 750 729
        732 53 2638)) (l4 122 56 2630 753))
  let a11 : TreeAction := .addRup 4711
      [(23, false), (29, false), (530, true), (771, true)]
      (l8 3339 4567 4309 4085 2103 2034 101 2783)
  let a12 : TreeAction := .addRup 4712
      [(15, true), (8, true), (9, true), (26, true), (17, true), (28, true), (19, true),
        (29, false), (21, true), (294, true), (6, true), (5, true), (0, false), (20, true),
        (3, true), (13, true), (16, true), (2, true), (12, true), (24, true), (4, true),
        (35, true), (22, true)]
      (n4 (l8 4246 4674 4402 4334 4691 4679 4322 4232) (l8 4368 398 2203 3309 3622 307 1573
        4708) (l8 2170 1447 4711 1882 3108 469 920 137) (l4 1357 4709 3477 903))
  let a13 : TreeAction := .addRup 4713
      [(15, false), (29, false), (234, true), (508, true), (456, true), (547, true),
        (121, true), (360, true)]
      (.node (l8 4412 4431 4244 4029 4079 1383 1338 77) (.leaf 2720))
  let a14 : TreeAction := .addRup 4714
      [(9, true), (17, true), (26, true), (15, true), (28, true), (19, true), (29, false),
        (21, true), (294, true), (6, true), (5, true), (0, false), (20, true), (3, true),
        (13, true), (16, true), (2, true), (12, true), (24, true), (4, true), (35, true),
        (22, true)]
      (.node (.node (l8 4373 4358 1792 3059 1798 1183 400 382) (l4 841 4712 756 4710)) (l2 146
        2830))
  let a15 : TreeAction := .addRup 4715
      [(9, false), (29, false), (91, true), (310, true), (327, true), (3, true), (326, true)]
      (n4 (l8 4331 4250 4263 4367 4319 4632 4357 4307) (l8 4354 4242 3908 313 295 840 837 816)
        (l8 143 752 53 2651 2826 59 819 843) (l2 122 2631))
  let t0 := (.node (.node (.leaf a0) (.leaf a1)) (.node (.leaf a2) (.leaf a3)))
  let t1 := (.node (.node (.leaf a4) (.leaf a5)) (.node (.leaf a6) (.leaf a7)))
  let t2 := (.node (.node (.leaf a8) (.leaf a9)) (.node (.leaf a10) (.leaf a11)))
  let t3 := (.node (.node (.leaf a12) (.leaf a13)) (.node (.leaf a14) (.leaf a15)))
  (.node (.node t0 t1) (.node t2 t3))

/-- Proof subtree `9`. -/
def h4Ball2ProofTreeCP9 : BinTree TreeAction :=
  let a0 : TreeAction := .addRup 4716
      [(21, true), (294, true), (91, true), (89, true), (6, true), (5, true), (0, false),
        (20, true), (3, true), (13, true), (16, true), (2, true), (12, true), (24, true),
        (4, true), (41, true), (35, true), (22, true)]
      (n4 (n4 (l8 4638 4363 4373 4635 4437 4420 4310 4698) (l8 4687 4369 4309 4170 4155 4273
        4297 4257) (l8 4651 4641 4564 4101 4134 4311 4248 3267) (l8 4151 4166 4565 4633 2146
        469 1444 3935)) (n4 (l8 137 1189 1951 4702 770 391 1771 2758) (l8 93 1745 3295 1945
        1447 565 3585 99) (l8 794 3914 2670 66 1370 2099 1577 568) (l8 559 2119 1450 478 2786
        105 1757 394)) (n4 (l8 3601 481 472 1658 1571 788 4187 1792) (l8 3872 304 1486 4031
        3245 1246 3218 3848) (l8 68 1075 211 1471 1201 2687 1225 1162) (l8 1498 220 208 1099
        1096 2176 385 382)) (n4 (l8 857 938 764 572 311 1993 4072 2014) (l8 1858 1903 1936
        4054 2689 72 767 941) (l8 4703 4705 2206 2793 4192 4706 4707 4713) (l8 1360 4704 4715
        4714 1563 1512 83 2741)))
  let a1 : TreeAction := .addRup 4717
      [(29, false), (361, true), (21, false), (234, true), (207, true), (600, true),
        (508, true), (456, true), (547, true), (121, true), (360, true)]
      (l8 3318 1923 95 3283 1860 4713 3583 1360)
  let a2 : TreeAction := .addRup 4718
      [(6, true), (5, true), (0, false), (20, true), (3, true), (158, true), (13, true),
        (16, true), (2, true), (12, true), (24, true), (4, true), (41, true), (35, true),
        (22, true)]
      (n4 (n4 (l8 4638 4170 4155 4310 4698 4687 4309 4574) (l8 4690 4678 4580 3318 4434 4415
        4568 2119) (l8 1450 478 2786 105 1757 511 472 1189) (l8 1951 4702 770 391 1771 2758 93
        1745)) (n4 (l8 3295 1658 3283 1571 352 304 1240 3216) (l8 68 1075 211 1471 1201 2687
        1225 1174) (l8 1165 1498 1447 1438 232 220 208 205) (l8 1096 1078 2176 382 379 857 422
        161)) (n4 (l8 938 155 1355 1960 3812 2014 1945 559) (l8 565 568 601 3585 2567 99 39
        2099) (l8 125 734 2591 45 131 740 4716 1899) (l8 1923 767 941 95 4717 1859 2294 4703))
        (l4 3581 2800 1937 111))
  let a3 : TreeAction := .addRup 4719
      [(29, true), (350, true), (89, true), (243, true), (103, true), (294, true),
        (361, true), (303, true), (747, true), (693, true), (633, true), (208, true),
        (207, true), (205, true), (203, true), (600, true), (571, true), (0, false),
        (20, true), (3, true), (13, true), (16, true), (2, true), (413, true), (773, true),
        (4, true), (333, true), (360, true), (35, true), (719, true)]
      (.node (n4 (l8 4302 4356 4237 4570 4101 4134 4311 4248) (l8 4581 4593 364 2962 316 304
        238 226) (l8 208 406 382 2225 920 119 1859 2207) (l8 2555 4703 2793 36 569 108 1340
        48)) (l2 629 3416))
  let a4 : TreeAction := .addRup 4720
      [(5, true), (0, false), (20, true), (3, true), (158, true), (13, true), (16, true),
        (2, true), (12, true), (24, true), (4, true), (41, true), (35, true), (22, true)]
      (.node (n4 (n4 (l8 4630 4575 4404 4638 4170 4155 4687 4698) (l8 4310 4600 4426 4309 4652
        4642 4308 4257) (l8 4297 4273 4369 4574 4405 4422 1189 1951) (l8 4702 770 391 1771
        2758 93 1745 3295)) (n4 (l8 1658 1571 358 3797 1228 4023 68 1075) (l8 211 1471 1201
        2687 1225 1174 1498 1450) (l8 1447 1444 1438 1423 238 220 205 1108) (l8 1096 1078 2146
        3935 2176 2119 427 3758)) (n4 (l8 2930 857 422 938 155 2486 3023 1355) (l8 572 224 137
        50 2014 1945 466 469) (l8 472 478 481 511 550 2786 105 1757) (l8 4718 633 621 639 594
        1937 98 794)) (n4 (l8 2099 1421 767 941 3586 3914 4063 2725) (l8 567 2670 81 740 66
        167 602 950) (l8 587 1370 2567 39 125 560 908 4719) (l4 555 4713 4707 1339))) (l2 2482
        2621))
  let a5 : TreeAction := .addRup 4721
      [(783, true), (208, false), (29, false), (5, false)]
      (.node (l8 4101 4134 4248 4311 2208 2794 2221 107) (l2 3005 543))
  let a6 : TreeAction := .addRup 4722
      [(34, false), (29, false), (5, false)]
      (l8 3351 483 4721 2206 2283 2223 542 3819)
  let a7 : TreeAction := .addRup 4723
      [(29, false), (5, false), (166, true), (523, true), (144, true), (35, true)]
      (n4 (l8 4584 4596 4234 4299 3791 2225 1355 468) (l8 4722 47 482 2222 4705 3005 2212 543)
        (l4 3751 629 513 2608) (.leaf 164))
  let a8 : TreeAction := .addRup 4724
      [(44, true), (237, true), (811, true), (58, true), (747, true), (303, true),
        (693, true), (833, true), (633, true), (5, false), (571, true), (655, true),
        (149, true), (13, true), (533, true), (2, true), (413, true), (773, true),
        (333, true), (244, true), (209, true), (719, true)]
      (.node (.node (l8 4660 4566 4416 4684 4365 4312 4247 4207) (l8 4634 1240 1186 208 77 947
        4472 3367)) (.leaf 125))
  let a9 : TreeAction := .addRup 4725
      [(44, false), (798, true), (5, false), (144, true), (499, true)]
      (l4 2253 513 2212 3751)
  let a10 : TreeAction := .addRup 4726
      [(0, false), (20, true), (3, true), (158, true), (13, true), (16, true), (2, true),
        (12, true), (24, true), (4, true), (41, true), (35, true), (22, true)]
      (.node (.node (n4 (l8 4631 4576 4170 4155 4248 4311 4584 4299) (l8 4234 4596 3351 1189
        1951 4702 770 391) (l8 1771 2758 1822 355 3791 304 1456 1426) (l8 289 1096 2125 424
        3746 2942 2176 454)) (n4 (l8 3817 2997 2982 3810 857 590 2138 2999) (l8 1616 3822 2225
        1355 572 485 2014 93) (l8 1571 4720 540 531 546 507 534 1757) (l8 2357 1937 767 2099
        4723 32 467 2468))) (.node (l8 4195 117 1421 2291 4063 4725 164 4724) (l8 569 48 2603
        629 2283 543 2221 3818)))
  let a11 : TreeAction := .addRup 4727
      [(5, false), (0, true), (20, true), (3, true), (13, true), (16, true), (2, true),
        (413, true), (24, true), (4, true), (333, true), (244, true), (35, true), (719, true)]
      (.node (.node (n4 (l8 4631 4576 4660 4101 4134 4248 4311 106) (l8 76 31 1822 355 304
        1240 1456 1426) (l8 289 2125 424 3746 2942 2176 454 3817) (l8 2997 2982 3810 442 3793
        2995 2486 3023)) (n4 (l8 2138 2999 1616 3822 1355 485 528 540) (l8 531 4473 546 507
        534 4723 4472 1571) (l8 1757 2357 639 1937 767 2099 2207 2213) (l4 2291 2794 3751
        483))) (.node (l2 513 569) (.leaf 4724)))
  let a12 : TreeAction := .addRup 4728
      [(19, false), (34, false), (555, true), (321, true), (100, true), (145, true),
        (124, true), (191, true), (586, true)]
      (l8 4151 4627 4562 3822 1701 1755 2590 623)
  let a13 : TreeAction := .addRup 4729
      [(1, false), (88, true), (34, false), (348, true), (500, true), (311, true)]
      (.node (.node (l8 4332 4409 4232 4320 4428 4368 3922 135) (l2 123 2659)) (.leaf 557))
  let a14 : TreeAction := .addRup 4730
      [(26, false), (34, false)]
      (.node (l4 3353 2310 2349 3010) (.leaf 608))
  let a15 : TreeAction := .addRup 4731
      [(44, true), (103, true), (0, true), (20, true), (3, true), (13, true), (16, true),
        (2, true), (12, true), (24, true), (4, true), (41, true), (35, true), (22, true)]
      (.node (n4 (n4 (l8 4248 4311 4426 4368 4232 4384 4322 4679) (l8 4691 4600 4334 4630 4575
        4404 4580 4627) (l8 4407 4660 4648 4244 4431 4412 4425 4309) (l8 4423 4584 4234 4596
        4299 4573 4629 4566)) (n4 (l8 4416 4684 4365 4312 4247 4207 4634 4581) (l8 4593 4602
        4604 4605 4235 4301 4307 4354) (l8 4242 4236 4303 4569 4238 4356 4401 4625) (l8 4353
        4296 4405 4422 2014 590 1951 4702)) (n4 (l8 857 1096 4727 4506 1945 1447 615 1745) (l8
        97 618 2531 3586 567 1523 827 1498) (l8 4079 1225 4029 76 938 220 1507 224) (l8 1240
        3216 3266 472 3533 2715 561 908)) (n4 (l8 125 2138 43 352 2999 229 379 427) (l8 3758
        2930 594 158 3411 633 806 3109) (l8 576 1358 469 137 3477 767 1960 3812) (l8 627 1757
        2486 3023 639 2291 621 2099))) (n4 (n4 (l8 2357 791 182 1571 1937 541 3006 550) (l8
        514 499 466 572 115 4199 52 46) (l8 37 34 31 1822 364 2962 358 3797) (l8 355 3791 319
        304 292 1186 1456 1426)) (n4 (l8 238 226 208 205 1078 2176 454 2982) (l8 430 418 403
        335 155 2225 1616 1442) (l8 485 50 1948 164 599 947 2609 3390) (l8 3367 3424 569 1527
        1614 2049 1875 2223)) (n4 (l8 1353 4728 1687 2857 3661 831 579 841) (l8 752 2628 4729
        172 2845 744 4730 118) (l4 3378 918 8 2469) (l2 2484 554)) (.leaf 2626)))
  let t0 := (.node (.node (.leaf a0) (.leaf a1)) (.node (.leaf a2) (.leaf a3)))
  let t1 := (.node (.node (.leaf a4) (.leaf a5)) (.node (.leaf a6) (.leaf a7)))
  let t2 := (.node (.node (.leaf a8) (.leaf a9)) (.node (.leaf a10) (.leaf a11)))
  let t3 := (.node (.node (.leaf a12) (.leaf a13)) (.node (.leaf a14) (.leaf a15)))
  (.node (.node t0 t1) (.node t2 t3))

/-- Proof subtree `10`. -/
def h4Ball2ProofTreeCP10 : BinTree TreeAction :=
  let a0 : TreeAction := .addRup 4732
      [(20, true), (3, true), (158, true), (13, true), (16, true), (2, true), (12, true),
        (24, true), (4, true), (41, true), (35, true), (22, true)]
      (.node (.node (n4 (l8 4574 4324 4638 1201 1174 1471 1438 1094) (l8 590 250 3717 280 205
        1373 1120 3102) (l8 1096 1078 1951 4702 857 422 155 1355) (l8 2014 4726 37 4727 511
        4506 2573 3765)) (.node (l4 603 167 4731 4210) (l2 600 1351))) (.leaf 2938))
  let a1 : TreeAction := .addRup 4733
      [(3, true), (158, true), (13, true), (16, true), (2, true), (12, true), (24, true),
        (640, true), (4, true), (41, true), (35, true), (22, true)]
      (.node (.node (n4 (l8 3302 3303 3304 3307 3312 4659 4155 4170) (l8 4566 4416 4684 4365
        4312 4247 4207 4634) (l8 4565 3267 4590 4592 4370 4373 1213 3204) (l8 1189 1186 1456
        208 1096 2203 3309 2176)) (n4 (l8 442 2974 391 1951 4702 857 770 485) (l8 2014 304
        4732 1788 1833 1836 1839 1845) (l8 1857 1851 1818 1779 1812 569 92 1571) (l8 2357 2099
        1757 2291 1937 947 125 767))) (.node (l8 2762 1773 32 1511 3367 4180 1823 1563) (l8
        519 606 84 1531 4519 3047 1794 3873)))
  let a2 : TreeAction := .addRup 4734
      [(20, false), (237, true), (303, true), (363, true), (89, true), (655, true),
        (693, true), (811, true), (444, true), (443, true), (533, true), (117, true),
        (413, true), (773, true), (4, true), (43, true), (209, true), (719, true)]
      (.node (n4 (l8 3302 3303 3304 3307 4155 4170 4566 4416) (l8 4684 4365 4312 4247 4207
        4634 439 2972) (l8 391 857 770 1833 1836 1839 1845 1785) (l8 92 1571 2357 2099 1757
        305 2762 3367)) (l2 1773 32))
  let a3 : TreeAction := .addRup 4735
      [(149, true), (747, true), (571, true), (633, true), (237, true), (303, true),
        (363, true), (292, true), (89, true), (3, false), (443, true), (436, true),
        (533, true), (2, true), (413, true), (773, true), (191, true), (43, true),
        (35, true), (719, true)]
      (.node (.node (n4 (l8 4609 4591 4588 4595 4562 4566 4416 4684) (l8 4365 4312 4247 4207
        4634 348 608 3010) (l8 345 1823 372 1937 378 2291 232 208) (l8 857 161 2051 2993 485
        306 1523 2045)) (.node (l4 3395 3790 294 357) (l2 32 2357))) (.leaf 3367))
  let a4 : TreeAction := .addRup 4736
      [(36, false), (0, true), (18, true), (10, true), (26, true), (23, true), (17, true),
        (6, true), (5, true), (19, true), (15, true), (28, true), (25, true), (21, true),
        (20, true), (3, false), (13, true), (16, true), (2, true), (12, true), (24, true),
        (4, true), (22, true)]
      (.node (.node (l8 4363 4695 4382 4401 4625 4296 4353 1486) (l8 4031 3245 1246 3218 3848
        750 141 837)) (.leaf 5))
  let a5 : TreeAction := .addRup 4737
      [(8, true), (9, true), (0, true), (53, true), (26, true), (23, true), (17, true),
        (319, true), (6, true), (5, true), (15, true), (33, false), (20, true), (3, false),
        (13, true), (16, true), (2, true), (12, true), (24, true), (4, true), (22, true)]
      (.node (n4 (l8 4441 4689 4563 4275 4315 4588 4326 4259) (l8 4595 4300 4401 4625 4296
        4353 4307 4354) (l8 4242 4331 4250 4632 4319 4263 4367 841) (l8 52 365 2962 1611 2296
        1948 348 173)) (n4 (l8 3673 191 2869 915 1534 3907 345 779) (l8 3095 382 3459 1698
        2481 454 2982 3810) (l8 3004 2220 451 2980 1872 751 5 2628) (l4 132 123 2647 296)))
  let a6 : TreeAction := .addRup 4738
      [(9, true), (0, true), (107, true), (53, true), (26, true), (23, true), (17, true),
        (319, true), (87, true), (6, true), (5, true), (15, true), (33, false), (20, true),
        (243, true), (3, false), (13, true), (16, true), (2, true), (12, true), (24, true),
        (4, true), (354, true), (22, true)]
      (n4 (l8 4358 4302 4356 4570 4237 4307 4242 4354) (l8 52 34 1513 226 406 400 826 841) (l8
        2852 321 146 2830 4737 741 732 2563) (l4 122 317 2630 753))
  let a7 : TreeAction := .addRup 4739
      [(49, true), (53, true), (26, true), (23, true), (17, true), (319, true), (87, true),
        (6, true), (5, true), (15, true), (33, false), (20, true), (243, true), (292, true),
        (3, false), (13, true), (16, true), (2, true), (12, true), (24, true), (4, true),
        (101, true), (354, true), (22, true)]
      (.node (n4 (l8 4373 4441 4689 4595 4300 4690 4678 4580) (l8 4357 4307 4354 4242 365 2962
        1611 2296) (l8 1948 348 173 3673 191 2869 915 1513) (l8 1698 2481 454 2982 3810 3004
        2220 451)) (n4 (l8 2980 1872 1792 3872 1165 232 379 1960) (l8 3812 179 353 2591 45 52
        4736 314) (l8 4738 840 828 143 752 2853 2826 320) (l4 819 843 122 2631)))
  let a8 : TreeAction := .addRup 4740
      [(49, false), (78, true), (292, true), (3, false), (436, true), (125, true),
        (174, true), (101, true), (701, true)]
      (l8 4690 4678 4580 3812 93 354 43 2594)
  let a9 : TreeAction := .addRup 4741
      [(53, false), (3, false)]
      (.node (l4 3288 1671 366 1609) (.leaf 2961))
  let a10 : TreeAction := .addRup 4742
      [(23, false), (203, true), (33, false), (63, true), (102, true), (257, true),
        (523, true), (789, true)]
      (.node (l8 4134 4584 4299 4596 4234 2046 2097 2612) (.leaf 356))
  let a11 : TreeAction := .addRup 4743
      [(26, false), (494, true), (33, false), (232, true), (875, true), (103, true),
        (350, true), (231, true), (127, true), (64, true)]
      (.node (.node (l4 4146 4405 4422 2307) (l2 2361 2624)) (.leaf 359))
  let a12 : TreeAction := .addRup 4744
      [(17, true), (26, true), (23, true), (6, true), (15, true), (33, false), (49, true),
        (243, true), (20, true), (292, true), (3, false), (2, true), (12, true), (24, true),
        (4, true), (13, true), (16, true), (101, true), (35, true), (22, true)]
      (.node (.node (n4 (l8 4595 4568 4599 4609 4437 4635 4420 4310) (l8 4698 4687 4580 4678
        4690 4632 4563 4315) (l8 4367 4275 4588 4326 4259 4562 345 779) (l8 3095 382 1960 379
        1165 3812 232 353)) (n4 (l8 2591 45 58 3464 2119 1450 394 378) (l8 1682 4138 351 89
        311 1996 3326 3568) (l8 2753 3599 2787 480 4741 348 608 3010) (l8 430 2051 2993 920
        1522 4739 3395 119))) (.leaf 294))
  let a13 : TreeAction := .addRup 4745
      [(33, false), (236, true), (49, true), (243, true), (20, true), (875, true),
        (63, true), (103, true), (497, true), (551, true), (100, true), (102, true),
        (350, true), (321, true), (292, true), (3, false), (2, true), (12, true), (24, true),
        (4, true), (13, true), (16, true), (101, true), (35, true), (22, true)]
      (.node (.node (n4 (l8 4608 4589 4568 4599 4437 4635 4420 4310) (l8 4698 4687 4299 4234
        4594 4609 4689 4582) (l8 4677 4627 4562 50 378 551 1426 3434) (l8 2119 1450 394 1682
        4138 351 89 311)) (n4 (l8 1996 3326 3568 2753 3599 2787 363 623) (l8 3807 369 629 238
        229 430 1616 3822) (l8 2225 1350 480 567 1339 466 4742 4743) (l4 4744 1524 1512
        2588))) (.leaf 293))
  let a14 : TreeAction := .addRup 4746
      [(2, true), (12, true), (24, true), (4, true), (13, true), (16, true), (41, true),
        (35, true), (22, true)]
      (.node (n4 (n4 (l8 4676 4564 4432 4413 4576 4693 4626 4681) (l8 4574 4629 4609 4599 4591
        4608 4595 4589) (l8 4588 4309 4565 4631 4246 4567 4238 4302) (l8 4155 4170 4402 4674
        1096 2125 1951 4702)) (n4 (l8 596 3738 1177 2910 3746 2942 398 2203) (l8 3309 3622
        2170 4085 2176 1480 3256 1213) (l8 3204 851 74 385 3518 430 391 379) (l8 1222 4017
        1195 1189 1186 1174 1165 1181)) (n4 (l8 509 1435 2948 3743 1495 4069 1456 1447) (l8
        944 770 422 335 161 485 2014 1960) (l8 208 217 232 256 265 271 2703 3733) (l8 2920
        3719 4733 378 351 372 369 348)) (n4 (l8 363 345 300 339 333 2291 2264 1937) (l8 194
        1760 2369 86 101 83 1823 1910) (l8 125 734 821 908 1604 164 947 158) (l8 767 4126 3271
        2783 4184 3724 2926 342))) (.node (n4 (l8 167 776 3593 309 2749 47 569 917) (l8 2483
        3560 4734 2874 1771 3697 2758 4740) (l8 1571 2354 4123 2808 4741 4745 1757 305) (l4
        2306 4735 3796 2099)) (.leaf 360)))
  let a15 : TreeAction := .addRup 4747
      [(0, true), (10, true), (15, true), (6, true), (5, true), (3, true), (25, true),
        (28, true), (19, true), (18, true), (21, true), (23, true), (26, true), (17, true),
        (20, true), (8, true), (9, true), (30, false), (298, true), (328, true), (2, false),
        (12, true), (24, true), (4, true), (13, true), (16, true), (22, true)]
      (.node (.node (l8 4401 4625 4296 4353 4307 4354 4242 52) (l2 4 2628)) (.leaf 123))
  let t0 := (.node (.node (.leaf a0) (.leaf a1)) (.node (.leaf a2) (.leaf a3)))
  let t1 := (.node (.node (.leaf a4) (.leaf a5)) (.node (.leaf a6) (.leaf a7)))
  let t2 := (.node (.node (.leaf a8) (.leaf a9)) (.node (.leaf a10) (.leaf a11)))
  let t3 := (.node (.node (.leaf a12) (.leaf a13)) (.node (.leaf a14) (.leaf a15)))
  (.node (.node t0 t1) (.node t2 t3))

/-- Proof subtree `11`. -/
def h4Ball2ProofTreeCP11 : BinTree TreeAction :=
  let a0 : TreeAction := .addRup 4748
      [(0, false), (243, true), (30, false), (298, true), (153, true), (328, true),
        (87, true), (294, true), (183, true), (354, true)]
      (n4 (l8 4302 4356 4237 4570 4382 4307 4242 4354) (l4 36 2555 227 141) (l2 54 121) (.leaf
        2627))
  let a1 : TreeAction := .addRup 4749
      [(15, false), (30, false), (504, true), (232, true), (231, true), (103, true),
        (875, true), (816, true), (350, true), (64, true)]
      (.node (.node (l4 4405 4422 3796 1341) (l2 1371 2623)) (.leaf 239))
  let a2 : TreeAction := .addRup 4750
      [(12, true), (24, true), (4, true), (13, true), (16, true), (41, true), (35, true),
        (22, true)]
      (.node (.node (n4 (n4 (l8 4235 4675 4572 4628 4676 4564 4432 4413) (l8 4404 4236 4631
        4576 4403 4300 4638 4693) (l8 4681 4626 4648 4660 4412 4431 4244 4630) (l8 4574 4575
        4573 4629 4677 4582 4689 4594)) (n4 (l8 4234 4299 4690 4678 4407 4580 4627 4425) (l8
        4301 4569 4571 4311 4248 4237 4113 4146) (l8 4566 4416 4684 4365 4312 4247 4207 4634)
        (l8 4331 4250 4367 4319 4263 4632 4238 4358)) (n4 (l8 4357 4302 4307 4354 4242 4360
        4384 4260) (l8 4276 4297 4273 4257 4369 2125 1951 4702) (l8 596 3738 1177 2910 3746
        2942 2122 833) (l8 3680 2876 2146 3935 2176 427 3758 1480)) (n4 (l8 3256 1213 3204 851
        74 385 3518 418) (l8 406 403 400 379 1240 3216 1225 4029) (l8 1222 4017 1201 1186 1165
        1181 509 1435) (l8 2948 3743 503 1429 590 1094 3714 2899))) (n4 (n4 (l8 1507 3266 1498
        4079 1495 4069 2243 1468) (l8 3194 1471 1456 1444 1426 857 422 335) (l8 161 329 2889
        938 242 155 68 746) (l8 3679 2880 2138 2999 1442 1355 920 572)) (n4 (l8 485 224 137 50
        1969 3100 1960 3812) (l8 2014 1948 1075 1078 1096 4746 276 261) (l8 4214 246 285 188
        173 77 164 512) (l8 599 947 1382 158 767 1937 2864 3673)) (n4 (l8 2683 213 38 125 299
        473 560 734) (l8 821 908 1343 1517 1604 1691 1778 1865) (l8 2213 2300 2474 2702 3533
        2714 3710 2917) (l8 2921 3730 3734 3750 219 222 255 267)) (n4 (l8 270 258 264 291 2950
        44 131 305) (l8 740 827 914 1349 2306 134 569 917) (l8 1352 2483 167 950 179 353 788
        1571) (l8 182 2357 170 1823 176 116 203 551)))) (n4 (n4 (l8 2291 2933 3722 3382 2937
        3434 2593 3406) (l8 3908 3663 2842 3671 4199 3687 279 273) (l8 207 282 234 231 2817
        191 887 1757) (l8 185 794 2099 32 119 815 194 59)) (n4 (l8 146 320 842 1712 143 317
        752 2057) (l8 2870 3659 3367 2648 2874 2830 3637 2854) (l8 2826 209 3697 819 732 1776
        1515 2298) (l8 2037 1863 1602 1689 2472 2211 297 4748)) (.node (l8 52 2628 123 151
        2838 906 4749 64) (l4 3485 2672 558 471)) (.leaf 4747)))
  let a3 : TreeAction := .addRup 4751
      [(24, true), (4, true), (13, true), (16, true), (41, true), (35, true), (22, true)]
      (.node (n4 (n4 (l8 4335 4284 4637 4572 4628 4640 4626 4564) (l8 4432 4413 4377 4306 4662
        4638 4653 4643) (l8 4358 4357 4373 4238 4574 4302 4570 4356) (l8 4237 4307 4242 4354
        4634 4566 4416 4365)) (n4 (l8 4684 4312 4247 4207 4383 4384 1480 3256) (l8 1213 3204
        851 1951 4702 74 385 3518) (l8 406 400 2330 1207 4010 1201 1186 1174) (l8 1162 503
        1429 590 1094 3714 2899 1489)) (n4 (l8 3260 2504 1468 4013 2243 3194 1981 1462) (l8
        4001 1471 1456 1438 857 422 2156 4004) (l8 3192 416 329 2889 3708 1808 3998 1547) (l8
        3179 1199 3970 242 2888 1895 764 155)) (n4 (l8 68 1355 920 485 2014 1990 2140 2176)
        (l8 3075 4750 1083 4502 1116 1089 1104 1092) (l8 1128 1137 1143 1149 1152 1161 1155
        1140) (l8 38 125 212 299 2474 512 947 1382))) (.node (n4 (l8 2339 71 332 767 218 305
        740 827) (l8 146 320 755 842 569 917 1823 179) (l8 1571 2099 1757 194 281 2291 1937
        1400) (l8 2357 2684 3506 2830 3637 2854 3060 2874)) (n4 (l8 3763 1077 1101 3653 3697
        32 119 206) (l8 752 2574 1080 35 122 209 2557 2627) (l8 2554 1097 1794 489 576 315 54
        228) (.leaf 4506))))
  let a4 : TreeAction := .addRup 4752
      [(4, true), (13, true), (16, true), (41, true), (35, true), (22, true)]
      (n4 (n4 (l8 4576 4662 3341 3342 3343 4655 4687 4698) (l8 4568 4310 4236 4631 4377 4306
        4575 4566) (l8 4416 4684 4365 4312 4247 4207 4634 4601) (l8 4599 1951 4702 596 3738
        1177 2910 1207)) (n4 (l8 1186 1456 1450 857 509 1895 1112 2051) (l8 2993 833 485 1996
        3326 2014 1999 442) (l8 454 3793 3817 4751 2133 2136 2166 2181) (l8 2187 2193 2160 305
        479 569 947 1571)) (n4 (l8 1664 2099 104 1757 1931 2366 767 2791) (l8 3177 3323 2121
        2199 2184 32 1685 197) (l8 284 1850 1937 2285 1139 2357 3564 3683) (l8 3749 3310 4084
        3078 2124 2127 2205 2172)) (n4 (l8 2142 209 125 1865 1943 2291 1823 1097) (l8 3734
        4107 3367 2177 612 90 264 351) (l2 525 1830) (.leaf 4506)))
  let t0 := (.node (.node (.leaf a0) (.leaf a1)) (.node (.leaf a2) (.leaf a3)))
  let t1 := (.leaf a4)
  (.node t0 t1)

/-- Combined balanced shard `H4ProofC` of the `H4.h4Ball 2` pure-RUP LRAT proof. -/
def h4Ball2ProofTreeC : BinTree TreeAction :=
  (.node
    (.node
      (.node
        h4Ball2ProofTreeCP0
        (.node h4Ball2ProofTreeCP1 h4Ball2ProofTreeCP2))
      (.node
        h4Ball2ProofTreeCP3
        (.node h4Ball2ProofTreeCP4 h4Ball2ProofTreeCP5)))
    (.node
      (.node
        h4Ball2ProofTreeCP6
        (.node h4Ball2ProofTreeCP7 h4Ball2ProofTreeCP8))
      (.node
        h4Ball2ProofTreeCP9
        (.node h4Ball2ProofTreeCP10 h4Ball2ProofTreeCP11))))

end Units0.Proved.H4Data
