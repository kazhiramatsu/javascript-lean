import Test262JSONSourceScalarRun
import Test262JSONSourceHelpers

/-! SameValue assertions may place the literal on either side.
Every call creates a new indexed checker from the supplied literals. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.JSONSourceScalar
open JSONSourceHelpers (parseCall helpers)
open BoundInvocation (Input Reader)
open PrototypeGlobals (finish)

abbrev lexAll := JSONSourceLex.lexAll

def line (factory : String) : Reader Query
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => do
    if let some ((body,wanted),.comma :: ts) := parseCall factory ts then
      let (literal,ts) ← JSONDirect.literal ts
      return (⟨body,wanted,literal⟩,← finish ts)
    let (literal,.comma :: ts) ← JSONDirect.literal ts | none
    let ((body,wanted),ts) ← parseCall factory ts
    return (⟨body,wanted,literal⟩,← finish ts)
  | _ => none

def lines (factory : String) : Nat → Input → Option Program
  | 0,_ => none
  | _+1,[] => some []
  | n+1,ts => do
    let (q,ts) ← line factory ts
    return q :: (← lines factory n ts)

def parse (tokens : Runtime.Tokens) : Option Program := do
  let (names,ts) ← helpers (← JSONSourceLex.input tokens)
  let p ← lines names.factory 128 ts
  guard (!p.isEmpty)
  return p

end JsProof.Test262.JSONSourceScalar
