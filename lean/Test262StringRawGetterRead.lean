import Test262StringRawGetterTerms

set_option backward.match.sparseCases false
set_option maxRecDepth 23000
namespace JsProof.Test262.StringRawGetter
open TypedArrayBrands (Tokens)

abbrev lexAll := RegExpScan.lexAll

def steps (name : String) : Nat → Tokens → Option (List Step)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (s,t) ← Parser.definition name t
    let (want,t) ← Parser.asserted name t
    if let some (write,t) := Parser.repair name s t then
      return .observe s want :: write :: (← steps name n t)
    return .observe s want :: (← steps name n t)

def parse (ts : Lex.Tokens) : Option Program := do
  guard (StringCodes.restricted ts)
  let .word "var"::.word name::.gt::t := ts.map Lex.Token.kind | none
  guard (StringRaw.Parser.fresh {} name)
  let (x,.semi::t) ← Parser.initialValue t | none
  guard (!t.isEmpty)
  return ⟨name,x,← steps name 12 t⟩

end JsProof.Test262.StringRawGetter
