import Test262RegExpNameAccessTerms

/-! Each full assertion either calls RegExp.prototype.test or checks
a dot property of the groups from a successful exec. The latter
does not admit a quoted string instead of a property name. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpNameAccess
abbrev lexAll := RegExpNameScan.lexAll
namespace Parser
open RegExpNameScan (Tokens Reader)

def row : Reader Row
  | .word "assert" :: .lp :: ts => do
    let (p,.dot :: .word "test" :: .lp :: .text s :: .rp :: rest) ← receiver ts | none
    let (_,tail) ← endAssert rest
    return (⟨p,s,.test⟩,tail)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .text expected :: .comma :: ts => do
    let (p,.dot :: .word "exec" :: .lp :: .text s :: .rp :: .dot :: .word "groups" ::
      .dot :: token :: rest) ← receiver ts | none
    let (_,tail) ← endAssert rest
    return (⟨p,s,.group (← field token) expected⟩,tail)
  | _ => none

def rows : Nat → Tokens → Option Program
  | _,[] => some []
  | n+1,ts => do
    let (a,tail) ← row ts
    return a :: (← rows n tail)
  | _,_ => none

end Parser

def parse (ts : RegExpNameScan.Tokens) : Option Program := do
  guard (!ts.isEmpty)
  Parser.rows ts.length ts

end JsProof.Test262.RegExpNameAccess
