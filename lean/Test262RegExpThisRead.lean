import Test262RegExpThisRun

/-! A zero-formal function expression inherits the Script mode.
No arrow and no local directive prologue is accepted. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpThis
abbrev lexAll := RegExpScan.lexAll

namespace Parser
open RegExpArguments.Parser (before inlineCall)
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (close)

def expected : Reader Expected
  | .word "this" :: rest => some (.top,rest)
  | ts => do
    let (d,rest) ← BoxedMethod.Parser.literal ts
    return (.primitive d,rest)

def read (ts : Tokens) : Option Program := do
  let (n,xs) ← before "this" ts
  let ((pat,s),.word "assert" :: .dot :: .word "sameValue" :: .lp ::
      .word output :: .comma :: tail) ← inlineCall n xs | none
  guard (n.output = output)
  let (want,last) ← expected tail
  let [] ← close none last | none
  return ⟨n.output,n.init,pat,s,want⟩

end Parser

def parse (ts : Lex.Tokens) := Parser.read (ts.map Lex.Token.kind)
end JsProof.Test262.RegExpThis
