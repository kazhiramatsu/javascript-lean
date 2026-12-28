import Test262RegExpResultSyntax

/-! A complete source requires a result allocation, a closed exec
assignment and one or more observations of a full replacement. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpResult
abbrev lexAll := RegExpScan.lexAll

def parse (ts : Lex.Tokens) : Option Program := do
  let ((name,pat,fields),tail) ← Parser.header (ts.map Lex.Token.kind)
  let (p,xs) ← Parser.probe name tail
  let program : Program := ⟨pat,fields,p :: (← Parser.more name xs.length xs)⟩
  guard (selected program)
  return program

end JsProof.Test262.RegExpResult
