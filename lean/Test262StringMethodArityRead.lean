import Test262StringMethodArityRun
import Test262StringPatternSyntax

set_option backward.match.sparseCases false
namespace JsProof.Test262.StringMethodArity

abbrev lexAll := RegExpScan.lexAll

def parse (ts : Lex.Tokens) : Option Program := do
  let .word "assert"::.dot::.word "sameValue"::.lp::.text s::.dot::.word name::t :=
    ts.map Lex.Token.kind | none
  let [.dot,.word "length",.comma,.decimal n,.comma,.text _,.rp,.semi] := t | none
  let m ← StringCalls.Method.resolve name
  guard (m.name = name)
  guard (n ≤ 9007199254740991)
  return ⟨s,m,n⟩

end JsProof.Test262.StringMethodArity
