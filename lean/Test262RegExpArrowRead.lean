import Test262RegExpArrowInput

/-! Both lexical chunks are consumed before interpreting restrictions. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpArrow

abbrev lexAll := RegExpArrowScan.lexAll

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  Parser.script (ts.map Lex.Token.kind)

theorem restricted (ok : parse ts = some p) : RegExpArrowScan.permitted ts = true := by
  rw [parse,guard] at ok
  split at ok
  next yes => exact yes
  next => cases ok

end JsProof.Test262.RegExpArrow
