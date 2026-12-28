import Test262RegExpIndexViewTerms

/-! Accept a single exec followed by at least one observation.
Keep all parses independent of expected pair offsets. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpIndexView
abbrev lexAll := RegExpUnicodeScan.lexAll

def parse (ts : Lex.Tokens) : Option Program := do
  let (input,names,rest) ← Parser.setup (ts.map Lex.Token.kind)
  guard (!rest.isEmpty)
  return ⟨input,← Parser.queries names rest.length rest⟩

end JsProof.Test262.RegExpIndexView
