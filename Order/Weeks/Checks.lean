module

public import Order.Weeks.Data

/- All finite checks are reduced in the Lean kernel. -/

@[expose] public section

namespace Weeks

def cells := rows.product cols
def transposed := cols.product rows
def rkey (p : Cell) : ℕ × Word := (0, p.1.1)
def ckey (p : Col × Row) : ℕ × Word := (0, p.1.1)

set_option maxRecDepth 65536

theorem lengthA : rows.length = 24 := by decide +kernel
theorem lengthB : cols.length = 55 := by decide +kernel
theorem radiusA : rows.all (fun t => decide (t.1.length ≤ 6)) = true := by decide +kernel
theorem radiusB : cols.all (fun t => decide (t.1.length ≤ 6)) = true := by decide +kernel
theorem distinctA : (rows.map fun t => key t.1).Nodup := by decide +kernel
theorem distinctB : (cols.map fun t => key t.1).Nodup := by decide +kernel

theorem positiveSupport : cells.all (fun p => decide (weight p ≠ 0)) = true := by decide +kernel
theorem rowSums : check 0 index cells rkey weight = true := by decide +kernel
theorem colSums : check 0 index transposed ckey (fun p => weight (p.2, p.1)) = true := by
  decide +kernel
theorem fibreSums : check 10 index cells target weight = true := by decide +kernel
theorem rewrites : cells.all verified = true := by decide +kernel

end Weeks
