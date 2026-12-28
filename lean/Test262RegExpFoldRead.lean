import Test262RegExpFoldRun

/-! Share the complete binding and assertion reader. Unsupported
subject code units or unsupported pattern syntax reject the Script
before any execution claim is made. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpFold
abbrev lexAll := RegExpUnicodeScan.lexAll
open RegExpModifier (Source Case Query)
open TypedArrayBrands (Tokens Reader)

def source (ts : Tokens) : Option (Source × Tokens) := do
  let (s,tail) ← RegExpModifier.Parser.raw ts
  guard (compile s.x).isSome
  return (s,tail)

def allowed : Query → Bool
  | .test s _ => Objects.RegExpFold.admits s
  | .property _ _ => true

def parse (ts : Lex.Tokens) : Option Program := do
  let p ← RegExpModifier.Parser.readWith source Case.mk ts
  guard (p.all fun c => c.queries.all allowed)
  return p

end JsProof.Test262.RegExpFold
