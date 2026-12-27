/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Units.CharZero.H4ProofA

/-!
# `H4.h4Ball 2` Balanced `TreeAction` LRAT Proof Shard `H4ProofD`

Balanced `BinTree TreeAction` shard of the trimmed `724`-step pure-RUP LRAT
certificate for `H4.h4Ball 2`.
-/

@[expose] public section

namespace Units0.Proved.H4Data

open Units0.Proved.KernelLRAT

/-- Proof subtree `0`. -/
def h4Ball2ProofTreeDP0 : BinTree TreeAction :=
  let a0 : TreeAction := .addRup 4753
      [(24, false), (756, true), (755, true), (363, true), (4, false), (443, true),
        (436, true), (533, true), (43, true), (209, true), (22, true)]
      (.node (.node (n4 (l8 4424 4427 4422 4594 3341 3343 3344 4655) (l8 4358 4690 4580 4678
        4566 4416 4684 4365) (l8 4312 4247 4207 4634 459 2285 4084 438) (l8 872 3936 1937 465
        2291 447 2099 2177)) (n4 (l8 857 161 1960 3812 2014 2181 2193 2196) (l8 2160 2148 2124
        2127 2172 353 527 1571) (l8 1757 1931 455 767 146 233 209 731) (l8 125 734 1823 2996
        3323 3817 2828 2133))) (.node (l8 2184 2136 402 44 305 2357 569 1097) (l4 2595 3367
        381 32)))
  let a1 : TreeAction := .addRup 4754
      [(29, true), (303, true), (292, true), (89, true), (33, true), (30, true), (117, true),
        (237, true), (633, true), (833, true), (363, true), (4, false), (443, true),
        (436, true), (533, true), (43, true), (35, true), (22, true)]
      (.node (.node (n4 (l8 4422 4424 4427 4594 4596 4690 4580 4678) (l8 4562 4569 4566 4416
        4684 4365 4312 4247) (l8 4207 4634 4358 1784 2971 441 1571 353) (l8 1523 305 44 1775
        818 435 608 3010)) (n4 (l8 459 1937 465 2291 447 2099 438 2177) (l8 857 161 2051 2993
        485 1960 3812 2014) (l8 32 293 380 2593 3396 432 170 1823) (l4 2840 3367 405 1097)))
        (.node (l2 143 402) (.leaf 3641)))
  let a2 : TreeAction := .addRup 4755
      [(31, true), (33, true), (30, true), (117, true), (13, true), (16, true), (41, true),
        (35, true), (22, true)]
      (.node (n4 (n4 (l8 4630 4404 4631 4594 4236 4576 4437 4568) (l8 4310 4635 4427 4422 4424
        4420 4574 4629) (l8 4573 4690 4580 4678 1174 1951 4702 335) (l8 4752 1784 2971 441 266
        2920 3719 353)) (n4 (l8 44 1079 447 1577 438 89 465 1682) (l8 311 1996 3326 1450 3568
        2753 485 1456) (l8 1165 1186 596 3738 1177 2910 426 947) (l8 833 459 197 3683 284 3749
        4753 2119)) (n4 (l8 2131 2995 3787 2979 453 104 3600 396) (l8 569 2134 3816 456 281
        599 1438 4530) (l8 275 3759 429 602 3765 2939 1757 3792) (l8 444 2357 1355 512 290
        3753 1442 2950)) (.node (l8 422 161 155 1960 3812 38 125 734) (l8 2569 3384 420 767
        4754 207 381 232))) (.leaf 2595))
  let a3 : TreeAction := .addRup 4756
      [(31, false), (4, false), (452, true), (541, true), (72, true), (408, true), (331, true)]
      (.node (l8 4413 4626 4432 4564 3204 3256 387 1083) (l2 3516 1102))
  let a4 : TreeAction := .addRup 4758
      [(49, false), (4, false)]
      (.node (l4 3302 1833 441 1783) (.leaf 3784))
  let a5 : TreeAction := .addRup 4759
      [(20, true), (117, true), (13, true), (16, true), (41, true), (35, true), (22, true)]
      (.node (n4 (n4 (l8 4630 4404 4631 4594 4236 4576 4437 4568) (l8 4310 4635 4427 4422 4424
        4420 4629 4573) (l8 4155 4170 4574 4407 4580 4425 4627 4634) (l8 4566 4416 4365 4684
        4312 4247 4207 4752)) (n4 (l8 4758 1571 353 92 851 242 2888 1951) (l8 4702 74 1480
        1213 4756 1778 422 3730) (l8 2906 420 767 158 1174 1517 335 2917) (l8 3719 821 125 38
        447 1577 438 89)) (n4 (l8 465 1682 311 1996 3326 1450 3568 2753) (l8 485 1456 1165
        1186 596 3738 1177 2910) (l8 426 947 833 459 197 3683 284 3749) (l8 4753 2119 2131
        2995 3787 2979 453 104)) (n4 (l8 3600 396 569 1757 3792 444 2357 4530) (l8 275 3759
        429 602 512 1937 2291 2099) (l8 2177 1189 1438 857 770 155 2138 2999) (l8 1355 2014
        1771 1822 2759 393 44 305))) (.node (.node (l8 4755 210 205 229 2574 3408 1080 381)
        (l2 1096 32)) (.leaf 2554)))
  let a6 : TreeAction := .addRup 4760
      [(117, true), (13, true), (16, true), (41, true), (35, true), (22, true)]
      (.node (n4 (n4 (l8 4630 4404 4631 4594 4236 4576 4437 4568) (l8 4310 4635 4427 4422 4424
        4420 4629 4573) (l8 4155 4170 4574 4627 4562 4634 4566 4416) (l8 4365 4684 4312 4247
        4207 4752 4758 440)) (n4 (l8 2972 1571 92 851 242 2888 1951 4702) (l8 74 1480 1213
        4756 1778 422 3730 2906) (l8 420 767 158 1174 1517 335 2917 3719) (l8 821 125 38 447
        1577 438 89 465)) (n4 (l8 1682 311 1996 3326 1450 3568 2753 485) (l8 1456 1165 1186
        596 3738 1177 2910 426) (l8 947 833 459 197 3683 284 3749 4753) (l8 2119 2131 2995
        3787 2979 453 104 3600)) (n4 (l8 396 569 1757 3792 444 2357 4530 275) (l8 3759 429 602
        623 3807 512 1937 2291) (l8 2099 2177 1189 1438 857 770 155 1616) (l8 3822 1355 2014
        4759 1785 305 392 1523))) (n4 (l8 4755 2762 210 1773 205 229 32 293) (l4 2574 2583
        1080 432) (l2 1096 1823) (.leaf 2554)))
  let a7 : TreeAction := .addRup 4761
      [(20, false), (646, true), (104, true), (30, false)]
      (.node (l4 4569 1776 1797 2842) (.leaf 404))
  let a8 : TreeAction := .addRup 4762
      [(13, true), (16, true), (41, true), (35, true), (22, true)]
      (.node (.node (n4 (l8 4413 4432 4564 4574 4693 4681 4626 4573) (l8 4569 4330 4253 4318
        4268 4563 4366 4407) (l8 4580 4425 4627 1495 4069 1480 3256 1951) (l8 4702 422 74 242
        2888 851 2138 2999)) (n4 (l8 1183 1213 1222 3204 4017 4752 4756 299) (l8 386 821 1778
        3518 3730 2702 2906 420) (l8 158 4758 353 4760 208 209 258 219) (l8 384 170 779 866 44
        3095 3928 4761))) (.node (l8 1774 2840 405 56 230 2636 3408 728) (.leaf 381)))
  let a9 : TreeAction := .addRup 4765
      [(42, true), (571, true), (149, true), (37, true), (175, true), (117, true),
        (655, true), (647, true), (811, true), (237, true), (13, false), (533, true),
        (41, true), (209, true), (22, true)]
      (n4 (n4 (l8 4663 4572 4665 4651 4641 4564 4566 4416) (l8 4684 4365 4312 4247 4207 4634
        4330 4268) (l8 4366 4563 4253 4318 1187 1100 56 3927) (l8 1221 2177 329 1951 4702 248
        3705 1170)) (n4 (l8 386 125 1236 1757 857 2330 764 1993) (l8 4072 2014 71 767 1376
        1898 2072 2333) (l8 3197 3215 4022 4028 4011 1242 1230 1227) (l8 1209 1415 1937 2099
        2357 947 1904 2694)) (.node (l4 1164 32 728 3367) (l2 2642 1097)) (.leaf 1185))
  let a10 : TreeAction := .addRup 4766
      [(42, false), (118, true), (13, false), (41, true)]
      (.node (l4 4655 4638 2160 4518) (.leaf 2140))
  let a11 : TreeAction := .addRup 4767
      [(442, true), (413, true), (290, true), (2, true), (4, true), (5, true), (3, true),
        (6, true), (37, false), (175, true), (647, true), (13, false), (41, true)]
      (.node (.node (l8 4330 4253 4318 4268 4563 4366 3927 1185) (l2 2634 4519)) (.leaf 57))
  let a12 : TreeAction := .addRup 4768
      [(29, true), (2, true), (4, true), (5, true), (3, true), (6, true), (328, true),
        (37, false), (175, true), (88, true), (647, true), (682, true), (519, true),
        (71, true), (176, true), (13, false), (41, true), (712, true)]
      (.node (n4 (l8 4651 4641 4564 4330 4268 4366 4563 4253) (l8 4318 4695 4307 4242 4354
        3927 764 4072) (l8 728 1163 2693 1101 1096 4767 1184 2642) (l4 750 55 751 54)) (.leaf
        2627))
  let a13 : TreeAction := .addRup 4769
      [(29, false), (406, true), (682, true), (519, true), (71, true), (176, true),
        (13, false), (302, true), (712, true)]
      (l8 4651 4641 4564 4072 1077 1164 1099 2694)
  let a14 : TreeAction := .addRup 4770
      [(16, true), (41, true), (35, true), (22, true)]
      (.node (n4 (n4 (l8 4572 4663 4667 4403 4571 4629 4638 4633) (l8 4155 4170 4236 4300 4407
        4580 4425 4627) (l8 4259 4326 4315 4275 4563 4632 4367 4562) (l8 4570 4569 329 1951
        4702 248 3705 770)) (n4 (l8 335 161 2330 764 68 2138 2999 2051) (l8 2993 1616 3822 833
        485 1984 3209 1993) (l8 1981 1456 1462 1471 4001 3189 4762 1236) (l8 1233 1218 1170
        1212 278 188 623 608)) (n4 (l8 212 386 734 821 1517 2300 341 1907) (l8 2864 3807 3010
        2917 3756 3217 1179 1248) (l8 569 2291 4766 71 158 332 854 1202) (l8 1376 1550 1898
        3720 3197 4016 3215 1176)) (n4 (l8 4011 1224 1242 44 305 740 827 1523) (l8 1209 179
        353 1571 1415 392 1382 1904) (l8 2684 4769 1811 92 197 4189 293 380) (l8 815 3203 2761
        3683 2876 3406 1215 1191))) (.node (n4 (l8 2583 170 779 1823 59 233 320 407) (l8 842
        1799 3095 3461 3400 2854 3667 1167) (l8 3653 2840 122 209 4765 579 318 492) (l2 405
        231)) (.leaf 4768)))
  let a15 : TreeAction := .addRup 4771
      [(37, false), (211, true), (81, true), (809, true), (16, false), (35, true)]
      (.node (n4 (l8 4675 4235 4664 4323 4567 4309 4569 4373) (l8 4329 4387 4257 4297 4273
        4369 1476 866) (l8 3928 779 3095 2171 170 746 3679 137) (l8 2145 1797 492 1449 2146
        1774 1792 469)) (n4 (l8 2782 3935 2840 3872 2032 2033 405 840) (l8 2067 2055 2037 2058
        382 841 65 1184) (l4 1445 731 2679 4710) (.leaf 793)))
  let t0 := (.node (.node (.leaf a0) (.leaf a1)) (.node (.leaf a2) (.leaf a3)))
  let t1 := (.node (.node (.leaf a4) (.leaf a5)) (.node (.leaf a6) (.leaf a7)))
  let t2 := (.node (.node (.leaf a8) (.leaf a9)) (.node (.leaf a10) (.leaf a11)))
  let t3 := (.node (.node (.leaf a12) (.leaf a13)) (.node (.leaf a14) (.leaf a15)))
  (.node (.node t0 t1) (.node t2 t3))

/-- Proof subtree `1`. -/
def h4Ball2ProofTreeDP1 : BinTree TreeAction :=
  let a0 : TreeAction := .addRup 4772
      [(45, false), (118, true), (508, true), (448, true), (422, true), (16, false),
        (70, true)]
      (.node (l4 4638 1473 1125 3501) (.leaf 1075))
  let a1 : TreeAction := .addRup 4773
      [(5, true), (448, true), (29, false), (456, true), (422, true), (461, true),
        (16, false), (882, true), (360, true), (244, true), (70, true), (35, true),
        (709, true)]
      (.node (.node (n4 (l8 4311 4248 4648 4660 4412 4431 4244 4657) (l8 4308 4646 4638 1425
        4029 3216 1094 572) (l8 224 3209 472 481 4705 2254 3265 1509) (l8 116 1160 4199 4014
        2469 1470 2512 2515)) (.node (l8 77 251 1382 3249 4078 3533 3717 1431) (l8 212 560
        2714 4772 80 1472 3546 2684))) (l2 1108 1077))
  let a2 : TreeAction := .addRup 4774
      [(29, false), (41, true), (35, true), (22, true)]
      (n4 (n4 (l8 4664 4266 4236 4300 4237 4303 4669 4657) (l8 4308 4646 4770 1990 4056 1503
        2285 1993) (l8 4072 1494 101 833 197 3683 2876 4771) (l8 1448 1406 3246 4030 1488 1226
        1460 1951)) (n4 (l8 4702 2075 3257 1485 962 3141 3940 1476) (l8 2171 1241 2504 938 590
        68 1442 1094) (l8 920 1984 3209 1981 1425 4711 2080 3259) (l8 1491 1142 4002 1464 1202
        4773 4722 221)) (n4 (l8 482 2222 4705 3005 2209 2212 2254 543) (l8 3684 3265 1151 1412
        2884 1509 4215 3250) (l8 501 290 251 1109 2950 3717 516 1431) (l2 80 560)) (.leaf
        3546))
  let a3 : TreeAction := .addRup 4775
      [(5, false), (123, true), (117, true), (59, true), (237, true), (527, true),
        (811, true), (773, true), (747, true), (633, true), (363, true), (154, true),
        (323, true), (149, true), (89, true), (303, true), (87, true), (58, true),
        (443, true), (182, true), (833, true), (571, true), (655, true), (693, true),
        (333, true), (209, true), (719, true)]
      (.node (.node (l8 4383 4569 4566 4416 4684 4365 4312 4247) (l4 4207 4634 489 4468)) (l2
        1097 3367))
  let a4 : TreeAction := .addRup 4776
      [(36, true), (5, true), (127, true), (204, true), (117, true), (243, true),
        (237, true), (156, true), (763, true), (811, true), (773, true), (338, true),
        (747, true), (633, true), (363, true), (149, true), (89, true), (303, true),
        (58, true), (733, true), (443, true), (185, true), (833, true), (571, true),
        (655, true), (693, true), (333, true), (41, true), (35, true), (719, true)]
      (n4 (l8 4634 4566 4416 4365 4684 4312 4247 4207) (l8 4257 4297 4273 4369 3913 485 137
        1097) (l8 1445 2554 2670 1457 66 240 327 414) (l2 588 4519))
  let a5 : TreeAction := .addRup 4777
      [(44, true), (31, true), (42, true), (41, true), (35, true), (22, true)]
      (.node (.node (n4 (n4 (l8 4266 4571 4301 4235 4403 4569 4664 4683) (l8 4696 4245 4568
        4415 4434 4236 4300 4575) (l8 4404 4420 4635 4437 4687 4698 4310 4299) (l8 4596 4234
        4584 4238 4302 4570 4356 4237)) (n4 (l8 4307 4242 4354 4581 4593 4260 4276 4297) (l8
        4369 4770 1993 4072 1494 1406 3246 4030) (l8 1488 269 275 2930 1691 3728 1437 1610)
        (l8 2961 1951 4702 2075 3257 1485 179 1990)) (n4 (l8 4056 1503 2285 101 833 197 3683
        2876) (l8 4771 317 740 3655 827 2852 914 305) (l8 2474 908 212 125 1202 767 1361 95)
        (l8 1658 3283 4774 1859 110 2294 2802 3579)) (n4 (l8 2020 4095 311 3615 2766 2120 467
        119) (l8 32 1476 170 404 2842 3665 2057 1187) (l8 752 188 182 2864 3663 2857 3693 356)
        (l8 3791 2357 1460 962 3141 3940 1571 1823))) (.node (n4 (l8 1937 857 68 2225 920 485
        1969 3100) (l8 2014 164 947 1382 4772 167 602 863) (l8 1733 2081 2168 2255 2516 3599
        4068 3259) (l8 3255 3265 4078 2789 1497 1491 1482 1509)) (n4 (l8 1500 1452 887 1757
        185 2099 872 2177) (l8 2291 194 281 629 842 1712 2147 3659) (l8 2860 3764 1440 47 134
        569 917 2611) (l8 2874 1428 3697 35 122 209 470 557)))) (.node (l8 1340 2557 2627 3418
        4775 4776 1446 54) (l2 3491 64)))
  let a6 : TreeAction := .addRup 4778
      [(44, false), (535, true), (422, true), (16, false), (542, true), (536, true),
        (711, true)]
      (.node (l4 4669 4662 4215 4502) (.leaf 1150))
  let a7 : TreeAction := .addRup 4779
      [(42, true), (41, true), (35, true), (22, true)]
      (.node (.node (l8 4640 4266 1460 1951 4702 2075 3257 4770) (l8 1485 962 3141 3940 2156
        4004 3192 590)) (l8 1094 1990 1463 4778 251 4777 3717 1431))
  let a8 : TreeAction := .addRup 4780
      [(41, true), (35, true), (22, true)]
      (.node (.node (l8 4658 4371 4241 1993 4072 2069 4770 1494) (l4 1145 4779 1638 1464)) (l2
        1618 3052))
  let a9 : TreeAction := .addRup 4781
      [(12, false), (42, false), (41, false), (714, true)]
      (.node (.node (l8 4658 4655 4640 2160 2155 4004 2197 1638) (l4 1663 1113 1149 3174))
        (.leaf 2366))
  let a10 : TreeAction := .addRup 4782
      [(42, false), (41, false), (714, true)]
      (.node (n4 (l8 4658 4655 4256 4314 4266 4637 4572 4628) (l8 4404 4575 4576 4306 4392
        4377 4638 1638) (l8 2160 1621 2125 2140 3909 3141 4781 1075) (l8 1081 1087 1114 1123
        1135 1138 2887 3158)) (n4 (l8 3941 4000 243 1200 1461 1809 211 244) (l8 274 283 1201
        1207 1471 2890 3707 2930) (l8 2942 3077 330 417 594 507 3889 4506) (l4 1377 69 1381
        2682)))
  let a11 : TreeAction := .addRup 4783
      [(12, true), (422, true), (13, true), (448, true), (129, true), (41, false), (412, true)]
      (.node (.node (n4 (l8 4572 4628 4639 4637 4267 4323 4638 2890) (l8 330 1075 1081 1087
        1090 1120 1126 1129) (l8 1135 2887 3707 3181 3184 4000 243 417) (l8 1548 1635 1809 211
        250 1543 1621 3118)) (.node (l8 3128 3917 1461 1374 1429 1471 1381 2898) (l4 3715 2682
        504 591))) (l2 69 4506))
  let a12 : TreeAction := .addRup 4786
      [(24, true), (602, true), (418, false), (12, false), (714, true)]
      (.node (.node (l4 4640 2155 2197 4004) (l2 3174 1149)) (.leaf 2366))
  let a13 : TreeAction := .addRup 4787
      [(12, false), (428, true), (41, false), (714, true)]
      (.node (l8 4650 3343 1119 1113 1143 1466 1664 4786) (l4 2193 2157 1148 3193))
  let a14 : TreeAction := .addRup 4788
      [(35, true), (22, true)]
      (.node (.node (l8 4256 4314 1999 1981 1094 4780 4782 245) (l8 1115 1202 1463 3158 4001
        1200 4787 1123)) (.leaf 4783))
  let a15 : TreeAction := .addRup 4789
      [(41, false), (22, true)]
      (.node (l8 4256 4314 1999 1981 4782 245 1115 1202) (l8 1463 3158 4001 1200 4787 1093
        1123 4783))
  let t0 := (.node (.node (.leaf a0) (.leaf a1)) (.node (.leaf a2) (.leaf a3)))
  let t1 := (.node (.node (.leaf a4) (.leaf a5)) (.node (.leaf a6) (.leaf a7)))
  let t2 := (.node (.node (.leaf a8) (.leaf a9)) (.node (.leaf a10) (.leaf a11)))
  let t3 := (.node (.node (.leaf a12) (.leaf a13)) (.node (.leaf a14) (.leaf a15)))
  (.node (.node t0 t1) (.node t2 t3))

/-- Proof subtree `2`. -/
def h4Ball2ProofTreeDP2 : BinTree TreeAction :=
  let a0 : TreeAction := .addRup 4790
      [(0, true), (5, true), (4, true), (3, true), (16, true), (870, true), (493, true),
        (13, true), (22, true)]
      (.node (.node (l8 4440 4690 4660 4648 4244 4248 4311 472) (l8 1507 3266 4789 938 4788
        1878 1897 3215)) (l8 1791 76 115 3527 4196 225 573 4506))
  let a1 : TreeAction := .addRup 4791
      [(28, false), (35, false)]
      (.node (l4 3366 2553 2487 638) (.leaf 3837))
  let a2 : TreeAction := .addRup 4792
      [(5, true), (231, true), (4, true), (3, true), (16, true), (29, true), (15, true),
        (13, true), (22, true)]
      (n4 (l8 4690 4334 4691 4322 4679 4368 4232 4582) (l8 4689 4594 4299 4677 4234 1426 2468
        902) (l8 554 1357 1336 4788 4791 2482 1878 1882) (l8 3108 469 4790 3472 51 138 3428
        163))
  let a3 : TreeAction := .addRup 4793
      [(57, true), (4, true), (3, true), (118, true), (16, true), (29, true), (15, true),
        (13, true), (417, true), (22, true)]
      (.node (.node (n4 (l8 4440 4607 4248 4311 4412 4431 4244 4582) (l8 4689 4594 4299 4677
        4234 4657 4646 4652) (l8 4642 4308 1498 4079 1426 2468 1424 554) (l8 1420 4063 1411
        3250 1354 1336 1228 4023)) (n4 (l8 4788 4791 2482 4789 938 2313 2332 4028) (l8 1791
        1984 3209 116 290 551 4196 573) (l8 559 4792 4725 77 164 2714 3428 3538) (l4 51 4473
        213 225))) (l2 473 2726))
  let a4 : TreeAction := .addRup 4794
      [(16, true), (29, true), (335, true), (15, true), (80, true), (13, true), (12, true),
        (22, true)]
      (n4 (n4 (l8 4440 4690 4629 4603 4674 4402 4607 4309) (l8 4606 4567 4568 4310 4638 4635
        4248 4311) (l8 4574 4582 4689 4299 4594 4677 4234 4788) (l8 4462 2170 4085 1704 1744
        3295 1945 2313)) (n4 (l8 2353 4123 1951 4789 4702 944 1363 2808) (l8 3588 2033 2779
        2468 554 206 1381 1354) (l8 1336 1530 1516 335 2917 1174 3719 1201) (l8 1195 1108 1078
        1075 4791 2485 3023 2482)) (n4 (l8 422 155 68 1576 4139 1878 1942 1791) (l8 1828 2368
        1684 1582 1996 3326 1426 1438) (l8 1450 1471 3564 2683 2752 312 307 3594) (l8 2773 399
        4793 639 571 601 4195 117)) (l8 37 49 4790 2572 552 513 3433 164))
  let a5 : TreeAction := .addRup 4795
      [(16, false), (15, true), (448, true), (12, true), (22, true)]
      (.node (.node (n4 (l8 4640 4393 4606 4240 4379 4267 4607 4638) (l8 1381 1354 1981 1141
        4002 1090 1075 4788) (l8 2313 2320 3140 3910 4789 1460 3127 503) (l8 68 2314 1704 1720
        3084 3898 1723 4020)) (.node (l8 1990 4778 251 512 2900 1431 212 2213) (l2 3501
        3750))) (.leaf 4465))
  let a6 : TreeAction := .addRup 4796
      [(57, false), (2, true), (4, true), (3, true), (16, true), (493, true), (13, true),
        (22, true)]
      (n4 (l8 4440 4248 4311 4788 4791 2467 2485 3023) (l4 1791 639 571 4195) (l2 117 4790)
        (.leaf 4473))
  let a7 : TreeAction := .addRup 4797
      [(2, true), (102, true), (4, true), (3, true), (16, true), (493, true), (13, true),
        (22, true)]
      (n4 (l8 4440 4248 4311 4582 4689 4594 4299 4677) (l8 4234 1426 4788 4791 2467 2482 1791
        4796) (l8 116 551 4196 573 553 3428 51 4790) (.leaf 4473))
  let a8 : TreeAction := .addRup 4798
      [(2, false), (118, true), (522, true), (132, true), (521, true), (457, true),
        (417, true), (35, false)]
      (.node (.node (l8 4652 4642 4308 4063 4023 255 213 225) (l2 80 473)) (.leaf 2726))
  let a9 : TreeAction := .addRup 4799
      [(335, true), (15, true), (80, true), (13, true), (12, true), (22, true)]
      (n4 (n4 (l8 4440 4603 4690 4674 4402 4607 4310 4606) (l8 4568 4638 4635 4567 4309 4382
        4648 4244) (l8 4660 1351 4788 4791 2473 1108 1228 1420) (l8 4789 590 1093 1342 2901
        1201 4795 1423)) (n4 (l8 68 1381 1075 1471 2683 4798 280 2938) (l8 289 223 1507 3266
        1996 3326 1704 1684) (l8 1450 3564 1744 3295 1945 2313 2353 4123) (l8 1951 4702 944
        1363 2808 3588 4063 1354)) (n4 (l8 1336 1195 1096 938 1878 1897 3215 4462) (l8 2170
        4085 1530 1576 4139 1942 1791 1828) (l8 2368 1582 4794 4711 2752 2032 312 2779) (l8
        307 3594 2773 399 4797 163 164 141)) (.node (l4 4725 600 4519 472) (l2 78 3526)))
  let a10 : TreeAction := .addRup 4800
      [(15, true), (161, true), (80, true), (13, true), (12, true), (22, true)]
      (n4 (l8 4606 4603 4568 4310 4635 1201 4788 1530) (l8 1576 4139 1704 1684 1996 3326 4795
        1450) (l4 3564 4799 863 2753) (l2 342 310))
  let a11 : TreeAction := .addRup 4801
      [(15, false), (448, true), (12, true), (22, true)]
      (n4 (l8 4603 4324 4638 4789 2243 1150 4008 1090) (l8 503 4788 1530 1543 3967 1356 1386
        254) (l8 1472 3713 1344 1430 2213 4210 512 2252) (l4 3752 4062 290 1422))
  let a12 : TreeAction := .addRup 4803
      [(13, true), (12, true), (22, true)]
      (.node (n4 (l8 4606 4607 4402 4674 4309 1951 4789 4702) (l8 944 596 4788 2313 2353 4123
        1704 1744) (l8 3295 2299 1945 1177 1201 4801 1348 1363) (l4 4795 2933 2808 1447))
        (.node (l2 3755 3585) (.leaf 4800)))
  let a13 : TreeAction := .addRup 4804
      [(12, true), (22, true)]
      (.node (.node (l8 4690 4575 4788 1878 1864 1951 4789 4702) (l8 509 3734 1981 1141 3189
        4803 1212 1182)) (l2 428 2915))
  let a14 : TreeAction := .addRup 4805
      [(22, true)]
      (.node (.node (l8 4603 4324 4788 1530 1543 3967 4789 242) (l8 590 1112 2888 4804 4209
        1095 1083 251)) (l2 3716 1430))
  let a15 : TreeAction := .addRup 4806
      [(33, false)]
      (.node (l2 4805 4439) (.leaf 1959))
  let t0 := (.node (.node (.leaf a0) (.leaf a1)) (.node (.leaf a2) (.leaf a3)))
  let t1 := (.node (.node (.leaf a4) (.leaf a5)) (.node (.leaf a6) (.leaf a7)))
  let t2 := (.node (.node (.leaf a8) (.leaf a9)) (.node (.leaf a10) (.leaf a11)))
  let t3 := (.node (.node (.leaf a12) (.leaf a13)) (.node (.leaf a14) (.leaf a15)))
  (.node (.node t0 t1) (.node t2 t3))

/-- Proof subtree `3`. -/
def h4Ball2ProofTreeDP3 : BinTree TreeAction :=
  let a0 : TreeAction := .addRup 4807
      [(35, false)]
      (.node (l2 4805 4442) (.leaf 1965))
  let a1 : TreeAction := .addRup 4808
      [(38, false)]
      (.node (l2 4805 4324) (.leaf 1974))
  let a2 : TreeAction := .addRup 4809
      [(40, false)]
      (.node (l2 4805 4330) (.leaf 1980))
  let a3 : TreeAction := .addRup 4810
      [(48, false)]
      (.node (l2 4805 4438) (.leaf 2004))
  let a4 : TreeAction := .addRup 4811
      [(49, false)]
      (.node (l2 4805 3329) (.leaf 2007))
  let a5 : TreeAction := .addRup 4812
      [(50, false)]
      (.node (l2 4805 4436) (.leaf 2010))
  let a6 : TreeAction := .addRup 4813
      [(51, false)]
      (.node (l2 4805 3332) (.leaf 2013))
  let a7 : TreeAction := .addRup 4814
      [(53, false)]
      (.node (l2 4805 4155) (.leaf 2019))
  let a8 : TreeAction := .addRup 4815
      [(55, false)]
      (.node (l2 4805 3333) (.leaf 2025))
  let a9 : TreeAction := .addRup 4816
      [(57, false)]
      (.node (l2 4805 3336) (.leaf 2031))
  let a10 : TreeAction := .addRup 4817
      [(36, false)]
      (.node (l2 4805 4692) (.leaf 1968))
  let a11 : TreeAction := .addRup 4818
      [(43, false)]
      (.node (l2 4805 4670) (.leaf 1989))
  let a12 : TreeAction := .addRup 4821
      [(120, false)]
      (l2 4806 218)
  let a13 : TreeAction := .addRup 4822
      [(149, false)]
      (l2 4806 305)
  let a14 : TreeAction := .addRup 4825
      [(236, false)]
      (l2 4806 566)
  let a15 : TreeAction := .addRup 4845
      [(180, false)]
      (l2 4807 398)
  let t0 := (.node (.node (.leaf a0) (.leaf a1)) (.node (.leaf a2) (.leaf a3)))
  let t1 := (.node (.node (.leaf a4) (.leaf a5)) (.node (.leaf a6) (.leaf a7)))
  let t2 := (.node (.node (.leaf a8) (.leaf a9)) (.node (.leaf a10) (.leaf a11)))
  let t3 := (.node (.node (.leaf a12) (.leaf a13)) (.node (.leaf a14) (.leaf a15)))
  (.node (.node t0 t1) (.node t2 t3))

/-- Proof subtree `4`. -/
def h4Ball2ProofTreeDP4 : BinTree TreeAction :=
  let a0 : TreeAction := .addRup 4846
      [(209, false)]
      (l2 4807 485)
  let a1 : TreeAction := .addRup 4852
      [(441, false)]
      (l2 4807 1181)
  let a2 : TreeAction := .addRup 4866
      [(241, false)]
      (l2 4808 581)
  let a3 : TreeAction := .addRup 4886
      [(446, false)]
      (l2 4809 1196)
  let a4 : TreeAction := .addRup 4888
      [(533, false)]
      (l2 4809 1457)
  let a5 : TreeAction := .addRup 4892
      [(135, false)]
      (l2 4810 263)
  let a6 : TreeAction := .addRup 4898
      [(657, false)]
      (l2 4810 1829)
  let a7 : TreeAction := .addRup 4900
      [(773, false)]
      (l2 4810 2177)
  let a8 : TreeAction := .addRup 4911
      [(368, false)]
      (l2 4811 962)
  let a9 : TreeAction := .addRup 4915
      [(571, false)]
      (l2 4811 1571)
  let a10 : TreeAction := .addRup 4917
      [(629, false)]
      (l2 4811 1745)
  let a11 : TreeAction := .addRup 4928
      [(514, false)]
      (l2 4812 1400)
  let a12 : TreeAction := .addRup 4934
      [(833, false)]
      (l2 4812 2357)
  let a13 : TreeAction := .addRup 4935
      [(891, false)]
      (l2 4812 2531)
  let a14 : TreeAction := .addRup 4936
      [(80, false)]
      (l2 4813 98)
  let a15 : TreeAction := .addRup 4943
      [(428, false)]
      (l2 4813 1142)
  let t0 := (.node (.node (.leaf a0) (.leaf a1)) (.node (.leaf a2) (.leaf a3)))
  let t1 := (.node (.node (.leaf a4) (.leaf a5)) (.node (.leaf a6) (.leaf a7)))
  let t2 := (.node (.node (.leaf a8) (.leaf a9)) (.node (.leaf a10) (.leaf a11)))
  let t3 := (.node (.node (.leaf a12) (.leaf a13)) (.node (.leaf a14) (.leaf a15)))
  (.node (.node t0 t1) (.node t2 t3))

/-- Proof subtree `5`. -/
def h4Ball2ProofTreeDP5 : BinTree TreeAction :=
  let a0 : TreeAction := .addRup 4946
      [(544, false)]
      (l2 4813 1490)
  let a1 : TreeAction := .addRup 4948
      [(602, false)]
      (l2 4813 1664)
  let a2 : TreeAction := .addRup 4949
      [(747, false)]
      (l2 4813 2099)
  let a3 : TreeAction := .addRup 4957
      [(256, false)]
      (l2 4814 626)
  let a4 : TreeAction := .addRup 4963
      [(633, false)]
      (l2 4814 1757)
  let a5 : TreeAction := .addRup 4966
      [(836, false)]
      (l2 4814 2366)
  let a6 : TreeAction := .addRup 4976
      [(548, false)]
      (l2 4815 1502)
  let a7 : TreeAction := .addRup 4979
      [(693, false)]
      (l2 4815 1937)
  let a8 : TreeAction := .addRup 4981
      [(780, false)]
      (l2 4815 2198)
  let a9 : TreeAction := .addRup 4982
      [(809, false)]
      (l2 4815 2285)
  let a10 : TreeAction := .addRup 4993
      [(695, false)]
      (l2 4816 1943)
  let a11 : TreeAction := .addRup 4995
      [(811, false)]
      (l2 4816 2291)
  let a12 : TreeAction := .addRup 5002
      [(413, false)]
      (l2 4817 1097)
  let a13 : TreeAction := .addRup 5007
      [(587, false)]
      (l2 4817 1619)
  let a14 : TreeAction := .addRup 5009
      [(761, false)]
      (l2 4817 2141)
  let a15 : TreeAction := .addRup 5016
      [(217, false)]
      (l2 4818 509)
  let t0 := (.node (.node (.leaf a0) (.leaf a1)) (.node (.leaf a2) (.leaf a3)))
  let t1 := (.node (.node (.leaf a4) (.leaf a5)) (.node (.leaf a6) (.leaf a7)))
  let t2 := (.node (.node (.leaf a8) (.leaf a9)) (.node (.leaf a10) (.leaf a11)))
  let t3 := (.node (.node (.leaf a12) (.leaf a13)) (.node (.leaf a14) (.leaf a15)))
  (.node (.node t0 t1) (.node t2 t3))

/-- Proof subtree `6`. -/
def h4Ball2ProofTreeDP6 : BinTree TreeAction :=
  let a0 : TreeAction := .addRup 5017
      [(246, false)]
      (l2 4818 596)
  let a1 : TreeAction := .addRup 5019
      [(333, false)]
      (l2 4818 857)
  let a2 : TreeAction := .addRup 5035
      [(669, false)]
      (l4 4892 5016 4575 3737)
  let a3 : TreeAction := .addRup 5041
      [(588, false)]
      (l2 4911 3910)
  let a4 : TreeAction := .addRup 5049
      [(827, false)]
      (l2 4928 3242)
  let a5 : TreeAction := .addRup 5056
      [(741, false)]
      (l2 4946 3260)
  let a6 : TreeAction := .addRup 5061
      [(701, false)]
      (l2 4957 3813)
  let a7 : TreeAction := .addRup 5070
      [(711, false)]
      (l2 4976 4057)
  let a8 : TreeAction := .addRup 5071
      [(771, false)]
      (l2 4982 4084)
  let a9 : TreeAction := .addRup 5082
      [(190, false)]
      (l4 5035 4852 4892 2914)
  let a10 : TreeAction := .addRup 5088
      [(34, false)]
      (.node (l2 5061 4805) (.leaf 1962))
  let a11 : TreeAction := .addRup 5089
      [(44, false)]
      (.node (l2 5070 4805) (.leaf 1992))
  let a12 : TreeAction := .addRup 5092
      [(139, false)]
      (l4 5082 4630 4404 3758)
  let a13 : TreeAction := .addRup 5100
      [(237, false)]
      (l2 5088 569)
  let a14 : TreeAction := .addRup 5107
      [(614, false)]
      (l2 5088 1700)
  let a15 : TreeAction := .addRup 5118
      [(363, false)]
      (l2 5089 947)
  let t0 := (.node (.node (.leaf a0) (.leaf a1)) (.node (.leaf a2) (.leaf a3)))
  let t1 := (.node (.node (.leaf a4) (.leaf a5)) (.node (.leaf a6) (.leaf a7)))
  let t2 := (.node (.node (.leaf a8) (.leaf a9)) (.node (.leaf a10) (.leaf a11)))
  let t3 := (.node (.node (.leaf a12) (.leaf a13)) (.node (.leaf a14) (.leaf a15)))
  (.node (.node t0 t1) (.node t2 t3))

/-- Proof subtree `7`. -/
def h4Ball2ProofTreeDP7 : BinTree TreeAction :=
  let a0 : TreeAction := .addRup 5121
      [(508, false)]
      (l2 5089 1382)
  let a1 : TreeAction := .addRup 5130
      [(255, false)]
      (l2 5107 3806)
  let a2 : TreeAction := .addRup 5150
      [(52, false), (2, false)]
      (l2 5092 276)
  let a3 : TreeAction := .addRup 5156
      [(52, false), (3, false)]
      (l2 4589 363)
  let a4 : TreeAction := .addRup 5160
      [(52, false), (4, false)]
      (l2 4593 450)
  let a5 : TreeAction := .addRup 5168
      [(5, false), (52, false)]
      (l2 4597 537)
  let a6 : TreeAction := .addRup 5175
      [(52, false), (6, false)]
      (l2 5130 624)
  let a7 : TreeAction := .addRup 5194
      [(47, false), (13, false)]
      (l2 4667 1218)
  let a8 : TreeAction := .addRup 5235
      [(20, false), (52, false)]
      (l2 4437 1842)
  let a9 : TreeAction := .addRup 5246
      [(29, false), (696, true)]
      (l2 4805 1947)
  let a10 : TreeAction := .addRup 5247
      [(30, false), (697, true)]
      (l2 4805 1950)
  let a11 : TreeAction := .addRup 5248
      [(698, true), (31, false)]
      (l2 4805 1953)
  let a12 : TreeAction := .addRup 5249
      [(37, false), (704, true)]
      (l2 4805 1971)
  let a13 : TreeAction := .addRup 5250
      [(708, true), (41, false)]
      (l2 4805 1983)
  let a14 : TreeAction := .addRup 5251
      [(709, true), (42, false)]
      (l2 4805 1986)
  let a15 : TreeAction := .addRup 5252
      [(45, false), (712, true)]
      (l2 4805 1995)
  let t0 := (.node (.node (.leaf a0) (.leaf a1)) (.node (.leaf a2) (.leaf a3)))
  let t1 := (.node (.node (.leaf a4) (.leaf a5)) (.node (.leaf a6) (.leaf a7)))
  let t2 := (.node (.node (.leaf a8) (.leaf a9)) (.node (.leaf a10) (.leaf a11)))
  let t3 := (.node (.node (.leaf a12) (.leaf a13)) (.node (.leaf a14) (.leaf a15)))
  (.node (.node t0 t1) (.node t2 t3))

/-- Proof subtree `8`. -/
def h4Ball2ProofTreeDP8 : BinTree TreeAction :=
  let a0 : TreeAction := .addRup 5253
      [(46, false), (713, true)]
      (l2 4805 1998)
  let a1 : TreeAction := .addRup 5254
      [(47, false), (714, true)]
      (l2 4805 2001)
  let a2 : TreeAction := .addRup 5361
      [(696, false), (306, true)]
      (.node (l4 4936 4898 4845 4886) (l2 4993 2778))
  let a3 : TreeAction := .addRup 5362
      [(81, false), (725, true), (530, true)]
      (.node (l4 4309 4567 5071 4982) (.leaf 2779))
  let a4 : TreeAction := .addRup 5394
      [(429, false), (737, true), (535, true)]
      (l4 4371 4241 5007 3051)
  let a5 : TreeAction := .addRup 5397
      [(422, false), (534, true)]
      (.node (l2 4267 5041) (.leaf 3127))
  let a6 : TreeAction := .addRup 5400
      [(447, false), (419, true)]
      (.node (l2 4314 4256) (.leaf 3158))
  let a7 : TreeAction := .addRup 5401
      [(418, false), (714, true)]
      (l4 4948 4981 4966 3174)
  let a8 : TreeAction := .addRup 5402
      [(714, false), (418, true)]
      (l4 4981 4948 4966 3176)
  let a9 : TreeAction := .addRup 5408
      [(708, false), (451, true)]
      (l2 4943 3190)
  let a10 : TreeAction := .addRup 5411
      [(58, true), (117, true), (303, true), (443, true), (655, true), (719, true), (89, true)]
      (.node (n4 (l8 4634 4949 4207 4995 4247 4963 4312 4934) (l8 4365 4684 5100 4900 4416
        4566 5118 4979) (l4 5019 4846 4915 5002) (l2 4822 4888)) (.leaf 3367))
  let a11 : TreeAction := .addRup 5455
      [(435, false), (147, true), (71, true), (302, true), (414, true)]
      (l8 4643 4653 4928 4946 4821 5056 5049 3507)
  let a12 : TreeAction := .addRup 5477
      [(530, false), (696, true)]
      (.node (l4 4825 4936 4309 4917) (l2 4935 3588))
  let a13 : TreeAction := .addRup 5489
      [(697, false), (105, true)]
      (.node (l2 4866 4300) (.leaf 3675))
  let a14 : TreeAction := .addRup 5504
      [(698, false), (134, true)]
      (.node (l2 5017 4576) (.leaf 3741))
  let a15 : TreeAction := .addRup 5521
      [(535, false), (708, true)]
      (l2 4943 4002)
  let t0 := (.node (.node (.leaf a0) (.leaf a1)) (.node (.leaf a2) (.leaf a3)))
  let t1 := (.node (.node (.leaf a4) (.leaf a5)) (.node (.leaf a6) (.leaf a7)))
  let t2 := (.node (.node (.leaf a8) (.leaf a9)) (.node (.leaf a10) (.leaf a11)))
  let t3 := (.node (.node (.leaf a12) (.leaf a13)) (.node (.leaf a14) (.leaf a15)))
  (.node (.node t0 t1) (.node t2 t3))

/-- Proof subtree `9`. -/
def h4Ball2ProofTreeDP9 : BinTree TreeAction :=
  let a0 : TreeAction := .addRup 5544
      [(42, false), (13, false), (118, true), (41, true)]
      (.node (l2 5009 5089) (.leaf 4521))
  let a1 : TreeAction := .addRup 5571
      [(45, false), (118, true), (16, false), (448, true), (422, true), (70, true)]
      (l2 5121 4772)
  let a2 : TreeAction := .addRup 5580
      [(12, false), (13, false)]
      (.node (n4 (l8 5194 2522 3325 5253 1823 260 5504 5248) (l8 212 125 173 5489 5247 209
        2000 5401) (l8 1113 1460 1982 2069 5544 5397 5521 5394) (l8 767 1125 1146 776 797 2015
        5361 3101)) (.node (l4 5246 5249 32 1187) (.leaf 5411)))
  let a3 : TreeAction := .addRup 5581
      [(13, false)]
      (.node (n4 (l8 5194 173 260 2522 5489 5504 3325 5247) (l8 5248 5253 209 125 212 299 1823
        5580) (l8 1099 1114 5400 1200 764 5544 71 767) (l8 1985 5455 3209 1164 1233 32 797
        2015)) (l4 5411 3101 1187 5249))
  let a4 : TreeAction := .addRup 5585
      [(443, false)]
      (l2 5581 1186)
  let a5 : TreeAction := .addRup 5587
      [(448, false)]
      (l2 5581 1201)
  let a6 : TreeAction := .addRup 5588
      [(451, false)]
      (l2 5581 1210)
  let a7 : TreeAction := .addRup 5590
      [(458, false)]
      (l2 5581 1231)
  let a8 : TreeAction := .addRup 5594
      [(708, false)]
      (l2 5588 5408)
  let a9 : TreeAction := .addRup 5596
      [(709, false)]
      (l2 5590 3210)
  let a10 : TreeAction := .addRup 5598
      [(41, false)]
      (l2 5594 5250)
  let a11 : TreeAction := .addRup 5600
      [(42, false)]
      (l2 5596 5251)
  let a12 : TreeAction := .addRup 5601
      [(70, false)]
      (l2 5598 68)
  let a13 : TreeAction := .addRup 5609
      [(418, false)]
      (l2 5598 1112)
  let a14 : TreeAction := .addRup 5610
      [(534, false)]
      (l2 5598 1460)
  let a15 : TreeAction := .addRup 5618
      [(303, false)]
      (l2 5600 767)
  let t0 := (.node (.node (.leaf a0) (.leaf a1)) (.node (.leaf a2) (.leaf a3)))
  let t1 := (.node (.node (.leaf a4) (.leaf a5)) (.node (.leaf a6) (.leaf a7)))
  let t2 := (.node (.node (.leaf a8) (.leaf a9)) (.node (.leaf a10) (.leaf a11)))
  let t3 := (.node (.node (.leaf a12) (.leaf a13)) (.node (.leaf a14) (.leaf a15)))
  (.node (.node t0 t1) (.node t2 t3))

/-- Proof subtree `10`. -/
def h4Ball2ProofTreeDP10 : BinTree TreeAction :=
  let a0 : TreeAction := .addRup 5624
      [(714, false)]
      (l2 5609 5402)
  let a1 : TreeAction := .addRup 5625
      [(422, false)]
      (l2 5610 5397)
  let a2 : TreeAction := .addRup 5633
      [(47, false)]
      (l2 5624 5254)
  let a3 : TreeAction := .addRup 5635
      [(105, false)]
      (l2 5633 173)
  let a4 : TreeAction := .addRup 5636
      [(134, false)]
      (l2 5633 260)
  let a5 : TreeAction := .addRup 5641
      [(888, false)]
      (l2 5633 2522)
  let a6 : TreeAction := .addRup 5643
      [(697, false)]
      (l2 5635 5489)
  let a7 : TreeAction := .addRup 5644
      [(698, false)]
      (l2 5636 5504)
  let a8 : TreeAction := .addRup 5649
      [(713, false)]
      (l2 5641 3325)
  let a9 : TreeAction := .addRup 5650
      [(30, false)]
      (l2 5643 5247)
  let a10 : TreeAction := .addRup 5651
      [(31, false)]
      (l2 5644 5248)
  let a11 : TreeAction := .addRup 5653
      [(46, false)]
      (l2 5649 5253)
  let a12 : TreeAction := .addRup 5656
      [(117, false)]
      (l2 5650 209)
  let a13 : TreeAction := .addRup 5666
      [(89, false)]
      (l2 5651 125)
  let a14 : TreeAction := .addRup 5667
      [(118, false)]
      (l2 5651 212)
  let a15 : TreeAction := .addRup 5686
      [(655, false)]
      (l2 5653 1823)
  let t0 := (.node (.node (.leaf a0) (.leaf a1)) (.node (.leaf a2) (.leaf a3)))
  let t1 := (.node (.node (.leaf a4) (.leaf a5)) (.node (.leaf a6) (.leaf a7)))
  let t2 := (.node (.node (.leaf a8) (.leaf a9)) (.node (.leaf a10) (.leaf a11)))
  let t3 := (.node (.node (.leaf a12) (.leaf a13)) (.node (.leaf a14) (.leaf a15)))
  (.node (.node t0 t1) (.node t2 t3))

/-- Proof subtree `11`. -/
def h4Ball2ProofTreeDP11 : BinTree TreeAction :=
  let a0 : TreeAction := .addRup 5706
      [(45, true)]
      (n4 (l8 5666 5686 5618 5585 5656 5581 776 1994) (l8 5361 4072 5246 5477 32 2033 5411
        5362) (l8 2015 5150 5156 5160 5175 5235 5168 1494) (l2 102 4506))
  let a1 : TreeAction := .addRup 5714
      [(712, true)]
      (l2 5706 5252)
  let a2 : TreeAction := .addRup 5728
      [(545, true)]
      (l2 5714 4073)
  let a3 : TreeAction := .addRup 5729
      [(16, true)]
      (l2 5728 1492)
  let a4 : TreeAction := .addEmpty
      (.node (.node (l4 5706 5729 5667 5587) (l2 5625 5601)) (.leaf 5571))
  let t0 := (.node (.node (.leaf a0) (.leaf a1)) (.node (.leaf a2) (.leaf a3)))
  let t1 := (.leaf a4)
  (.node t0 t1)

/-- Combined balanced shard `H4ProofD` of the `H4.h4Ball 2` pure-RUP LRAT proof. -/
def h4Ball2ProofTreeD : BinTree TreeAction :=
  (.node
    (.node
      (.node
        h4Ball2ProofTreeDP0
        (.node h4Ball2ProofTreeDP1 h4Ball2ProofTreeDP2))
      (.node
        h4Ball2ProofTreeDP3
        (.node h4Ball2ProofTreeDP4 h4Ball2ProofTreeDP5)))
    (.node
      (.node
        h4Ball2ProofTreeDP6
        (.node h4Ball2ProofTreeDP7 h4Ball2ProofTreeDP8))
      (.node
        h4Ball2ProofTreeDP9
        (.node h4Ball2ProofTreeDP10 h4Ball2ProofTreeDP11))))

end Units0.Proved.H4Data
