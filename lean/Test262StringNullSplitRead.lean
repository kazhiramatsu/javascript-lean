import Test262StringNullSplitRun

/-! Direct compareArray statements. Expected fields are explicit
string literals. Only whole unsigned Number literals and omitted
limits are supported. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000

namespace JsProof.Test262.StringNullSplit
abbrev lexAll := DataViewNumericScan.lexAll

namespace Parser
open TypedArrayBrands (Tokens Reader)
open BigIntMethod.Parser (close)

def limit : Reader (Option Nat)
  | .rp :: xs => some (none,xs)
  | .comma :: .decimal n :: .rp :: xs => if n ≤ 2^53 then some (some n,xs) else none
  | _ => none

def action (name : String) : Reader Action
  | .word "assert" :: .dot :: .word "compareArray" :: .lp :: .text subject ::
      .dot :: .word "split" :: .lp :: .word obj :: xs => do
    guard (obj = name)
    let (n,.comma :: .lb :: tail) ← limit xs | none
    let (fields,rest) ← StringSplit.Parser.strings tail.length tail
    return (⟨subject,n,fields⟩,← close none rest)
  | _ => none

def read (name : String) : Nat → Tokens → Option (List Action)
  | _,[] => some []
  | k+1,xs => do
    let (a,tail) ← action name xs
    return a :: (← read name k tail)
  | 0,_ => none

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let ((name,q),xs) ← StringNullHook.Parser.head .split (StringScripts.Parser.kinds false ts)
  let actions ← Parser.read name ts.length xs
  guard (!actions.isEmpty)
  return ⟨q,actions⟩

end JsProof.Test262.StringNullSplit
