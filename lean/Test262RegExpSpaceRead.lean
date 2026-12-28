import Test262RegExpSpaceRun
import Test262RegExpScan

/-! Two complete literal spellings. The pattern token includes the
slash and flags. The expected text and optional message are disjoint
from the replacement operands. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpSpace
abbrev lexAll := RegExpScan.lexAll
namespace Parser
open TypedArrayBrands (Reader Tokens)

def setup : Reader (Option Source)
  | .word "var" :: .word name :: .gt :: .word "String" :: .dot :: .word "fromCharCode" ::
      .lp :: .decimal n :: .rp :: .semi :: ts => do
    let a : Source := ⟨name,n⟩
    guard a.ready
    return (some a,ts)
  | ts => some (none,ts)

def input (q : Option Source) : Lex.Kind → Option Input
  | .text s => some (.literal s)
  | .word name => do
    let some a := q | none
    guard (name = a.name)
    return .reference
  | _ => none

def mode : String → Option Bool
  | "/\\s+/g" => some false
  | "/\\S+/g" => some true
  | _ => none

def finish : Tokens → Option Tokens
  | .rp :: .semi :: ts | .comma :: .text _ :: .rp :: .semi :: ts => some ts
  | _ => none

def row (q : Option Source) : Reader Row
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: receiver :: .dot ::
      .word "replace" :: .lp :: .word spelling :: .comma :: .text replacement ::
      .rp :: .comma :: .text expected :: tail => do
    return (⟨← input q receiver,← mode spelling,replacement,expected⟩,← finish tail)
  | _ => none

def rows (q : Option Source) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | fuel+1,ts => do
    let (r,tail) ← row q ts
    return r :: (← rows q fuel tail)
  | 0,_ => none

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let (q,tail) ← Parser.setup (ts.map (·.kind))
  guard (!tail.isEmpty)
  return ⟨q,← Parser.rows q tail.length tail⟩

end JsProof.Test262.RegExpSpace
