import Test262StringBoundSplitSyntax

/-! A complete source with a mandatory observation of the split
array and of the result of substring applied to one element. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.StringBoundSplit

abbrev lexAll := RegExpScan.lexAll

def parse (ts : Lex.Tokens) : Option Program := do
  guard (StringPattern.Parser.restricted ts)
  let (id,limit,n,t) ← head (ts.map Lex.Token.kind)
  let ((names,source),t) ← initializeNames id limit t
  let want ← observations names.result t
  return ⟨names,source,n,want⟩

end JsProof.Test262.StringBoundSplit
