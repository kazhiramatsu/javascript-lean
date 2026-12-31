import Test262DateDefaultRowsRead

/-! A result includes both calls to allTests. No source suffix is discarded. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DateDefaultRows
open Objects Objects.Dates
open Values (Number Datum Text)
open GeneratorMeta (V key num ascii)
open DatePeerCopy (Origin initial)
open Conversion (toStringKey valueOfKey)
open Conversion.Exotic (argument Converts)

def parse (ts : Lex.Tokens) : Option Program := do
  let t ← setup (← project ts)
  let p ← groups 24 [] t
  guard (!p.isEmpty)
  return p

end JsProof.Test262.DateDefaultRows
