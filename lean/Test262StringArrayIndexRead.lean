import Test262StringArrayIndexSyntax

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.StringArrayIndex
open TypedArrayBrands (Tokens)

def rows (id : String) : Nat → Tokens → Option (List Test)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (q,t) ← row id ts
    return q::(← rows id n t)

def parse (ts : Lex.Tokens) : Option Program := do
  guard (StringPattern.Parser.restricted ts)
  let .word "var"::.word id::.gt::.word "new"::.word "Array"::.lp::.text s::t :=
    ts.map Lex.Token.kind | none
  guard (StringPattern.Parser.safe id && id != "Array")
  let (more,t) ← elementsAfter t
  let (q,t) ← row id t
  return ⟨id,s::more,q::(← rows id t.length t)⟩

end JsProof.Test262.StringArrayIndex
