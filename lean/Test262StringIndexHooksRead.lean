import Test262StringIndexHooksRows

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.StringIndexHooks
open TypedArrayBrands (Tokens)

def rows (names : Names) : Nat → Tokens → Option (List Test)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (one,t) ← row names ts
    return one :: (← rows names n t)

def parse (ts : Lex.Tokens) : Option Program := do
  guard (StringPattern.Parser.restricted ts)
  let (names,t) ← header (ts.map Lex.Token.kind)
  let (first,t) ← row names t
  return ⟨names,first::(← rows names t.length t)⟩

end JsProof.Test262.StringIndexHooks
