import Test262StringSplitProbeCompare

/-! The script consists of a single nonempty sequence of observed calls.
Every later assignment targets the same result binding. The previous
value cannot be accessed from expression arguments or expected values. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12500

namespace JsProof.Test262.StringSplitProbe
abbrev lexAll := DataViewNumericScan.lexAll

namespace Parser
open TypedArrayBrands (Tokens)
open StringSplit.Parser (Scope)

def repeatCalls (env : Scope) (name : String) : Nat → Tokens → Option (List Call)
  | _,[] => some []
  | fuel+1,.word result :: .gt :: .word used :: xs => do
    let (id,v) ← env.bound
    guard (name = result ∧ id = used ∧ admissible v = true)
    let (params,rest) ← invoke xs
    let (obs,tail) ← tests env name rest
    return ⟨params,obs⟩ :: (← repeatCalls env name fuel tail)
  | _,_ => none

def read (ts : Tokens) : Option Program := do
  let (bs,tail) ← bound ts
  let (env,rest) ← reference bs tail
  let (target,.word "var" :: .word name :: .gt :: start) ←
    StringSplit.Parser.transfer (env.bound.map Prod.fst) rest | none
  guard (env.safe name)
  let (v,xs) ← subject env target start
  let (params,ys) ← invoke xs
  let scope := {env with names := name :: env.names}
  let (obs,zs) ← tests scope name ys
  return ⟨v,target,⟨params,obs⟩,← repeatCalls scope name zs.length zs⟩

end Parser

def parse (ts : Lex.Tokens) := Parser.read (StringCalls.Parser.kinds false ts)

end JsProof.Test262.StringSplitProbe
