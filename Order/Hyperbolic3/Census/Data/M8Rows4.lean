/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Census.Statement
public import Order.Hyperbolic3.Census.Codec
public import Order.Hyperbolic3.Census.Data.M8Base

/-!
# Witness-Table Row Chunk 4 for Census ID 8 `m003(-4,1)`

Partner rows `69..69` and their `decide +kernel` verification.
-/

public section

namespace Classify.Data.M8Rows4

open Classify Classify.Codec

private def r69p0 : List PartnerEntry :=
  [z 0 210, z 23 121, p 18 67 2 6, z 6 231, q 23 190 4 8, z 6 153, z 23 262, q 22 57 4 8,
   z 48 117, z 10 218, p 23 224 35 10, q 13 46 4 8, p 0 256 2 6, z 23 229, q 22 174 4 8,
   q 22 50 4 8, q 22 192 4 8, q 58 169 35 7, q 22 62 274 18, z 0 55, q 22 29 4 8, z 6 86,
   q 22 219 4 8, q 46 152 4 8, z 23 128, q 5 210 4 8, q 22 94 4 8, q 22 33 273 1,
   q 22 193 4 8, z 23 20, z 48 172, q 22 83 275 18, z 23 103, q 22 75 4 8, p 22 229 278 11,
   q 6 205 6 2, p 18 184 2 6, z 0 17, z 23 89, q 22 150 277 1, z 0 54, z 23 241,
   p 22 122 276 10, z 0 14, z 23 29, z 23 169, z 23 60, q 22 110 4 8, q 23 131 4 5, z 23 130,
   z 23 15, q 22 70 4 8, q 22 230 4 8, q 22 185 4 8, q 22 138 4 8, q 22 98 4 8, p 12 23 2 6,
   z 23 7, q 46 84 4 8, q 28 54 4 8, q 22 46 4 8, p 23 210 35 7, p 23 18 6 2, q 26 209 407 13,
   z 23 25, q 23 94 4 3, z 23 139, q 23 252 4 3, q 22 259 4 8, q 58 236 35 7, z 23 51,
   q 22 194 35 7, q 23 172 4 2, z 23 203, z 23 175, z 23 33, z 0 140, q 22 144 4 8,
   p 23 140 35 7, q 22 208 51 1, z 6 3, z 23 178, p 41 197 18 11, q 23 31 6 3, q 22 180 4 8,
   z 23 220, z 23 165, z 23 259, z 23 143, q 22 38 4 8, z 23 124, q 22 5 4 8, z 0 29,
   q 28 117 4 8, z 22 65, q 22 101 4 8, q 0 161 4 3, z 0 117, z 23 55, q 0 97 6 9]
private def r69p1 : List PartnerEntry :=
  [q 46 238 4 3, z 6 122, q 22 134 4 8, z 23 176, q 22 146 4 8, z 18 71, q 22 162 4 8,
   z 23 258, q 23 40 4 3, q 0 217 35 7, z 23 47, z 23 219, p 22 14 2 6, q 13 1 4 8,
   q 22 190 4 8, q 22 242 4 8, q 0 71 4 3, z 23 207, z 23 170, q 38 100 4 8, q 22 191 4 8,
   q 22 1 4 8, q 23 42 4 2, z 0 19, q 22 90 4 8, p 46 105 18 11, q 22 253 4 8, z 23 146,
   q 22 24 4 8, z 0 261, q 22 49 4 8, p 22 48 273 5, q 22 262 4 8, q 5 54 4 8, z 23 102,
   q 22 147 4 8, z 0 162, q 22 215 4 8, z 23 54, q 22 66 4 8, z 23 204, q 22 202 4 8,
   p 23 50 35 7, q 22 88 4 8, z 23 77, z 6 159, z 23 104, z 23 135, z 11 199, z 46 229,
   p 23 39 35 9, q 0 242 4 8, q 22 186 4 8, z 23 177, z 23 147, z 0 159, q 13 134 4 8,
   z 23 183, q 0 193 371 14, z 23 76, q 5 175 4 8, q 22 226 4 8, z 23 106, z 6 157, z 23 133,
   q 22 86 4 8, z 0 120, z 6 85, z 23 179, q 22 45 4 8, z 23 239, z 0 163, z 23 243, z 0 203,
   z 23 14, q 22 74 4 8, q 22 103 4 8, q 22 153 4 8, q 22 81 4 8, q 22 168 4 8, z 23 84,
   z 23 117, p 22 71 18 11, q 22 157 4 8, q 23 105 4 3, z 23 53, z 23 152, z 23 49, z 23 144,
   q 9 71 4 8, z 23 114, z 23 120, z 6 111, z 23 28, p 23 71 18 8, z 23 244, q 5 260 123 3,
   z 6 40, q 46 103 4 8, q 30 229 4 8]
private def r69p2 : List PartnerEntry :=
  [z 23 214, z 23 64, z 23 141, z 0 175, q 22 140 4 8, p 6 121 4 8, q 58 209 35 7,
   q 22 117 4 8, q 22 155 4 8, q 0 131 4 8, q 37 25 2 7, q 38 43 4 8, z 0 184, z 6 173,
   z 23 236, z 23 137, z 6 149, q 22 238 4 8, z 6 196, z 23 22, z 23 245, z 23 185, z 0 190,
   z 23 233, q 18 137 35 7, p 6 166 6 9, z 23 161, q 22 197 4 8, p 22 124 2 6, q 22 13 4 8,
   z 6 72, z 23 193, z 23 246, z 23 247, z 37 46, q 28 184 4 8, q 22 214 4 8, z 37 110,
   z 23 217, q 22 170 4 8, q 46 124 4 8, z 23 160, z 23 115, q 22 172 4 8, q 22 195 4 8,
   q 22 220 4 8, q 22 232 4 8, q 22 233 4 8, z 0 197, z 11 211, z 0 192, p 46 97 18 11,
   z 22 67, z 23 126, z 23 238, z 23 242, q 23 213 4 8, q 23 97 4 3, q 22 107 4 8, z 23 68,
   z 10 182, z 6 260, z 23 132]
private def r69 : List PartnerEntry :=
  r69p0 ++ r69p1 ++ r69p2

/-- Partner rows `69..69` of the `M8` witness table. -/
def pRows : List (List PartnerEntry) :=
  [r69]

/-- Row count of `pRows`. -/
theorem pRows_length : pRows.length = 1 := by
  rfl

/-- Kernel check of partner rows `69..69`. -/
theorem check_rows :
    checkWitnessRows M8Base.supportA M8Base.supportB M8Base.idDict
      69 M8Base.aSlice4 pRows = true := by
  decide +kernel

end Classify.Data.M8Rows4
end
