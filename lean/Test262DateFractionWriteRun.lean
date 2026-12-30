import Test262DateFractionWriteRead

/-! Start from the ordinary Date method table. Each retained effect is
also executable as a Date setter with the actual numeric argument. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2100000
namespace JsProof.Test262.DateFractionWrite
open Objects Dates
open Values (Number)
open GeneratorMeta (key V)
open DateTable (Table)
open DateFields (Term truncate)
set_option exponentiation.threshold 4096
open DateTable.Example (table world)

def check (p : Program) := accepted p.rows

def Verified (p : Program) :=
  ∃ t, History table (world ()) p.rows t ∧ (world ()).extendsHeap t ∧ DateTable.Ready table t

theorem verified {p : Program} (h : check p = true) : Verified p :=
  runs (DateTable.Example.ready ()) h

end JsProof.Test262.DateFractionWrite
