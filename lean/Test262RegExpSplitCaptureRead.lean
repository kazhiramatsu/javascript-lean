import Test262RegExpSplitCaptureStatements

/-! Declarations are distinct, the captured bindings are mutable and
each body is read once. Require a nonempty history using those bindings. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpSplitCapture
abbrev lexAll := RegExpScan.lexAll

namespace Parser
open TypedArrayBrands (Tokens)
open RegExpSplitBorrow.Parser (fixed)
open RegExpWord.Parser (fresh)

def finish (base : String) (src : Source) (sink : Sink) (out : Option String)
    (xs : Tokens) : Option Program := do
  let (body,xs) ← constructor base sink xs
  let history ← rows base sink out xs.length xs
  guard (!history.isEmpty)
  return ⟨src,body,history⟩

def withFlags (name base : String) (src : Source) (xs : Tokens) : Option Program := do
  guard (fresh fixed base && fresh (base :: fixed) name)
  finish base src (.flags name) none xs

def read : Tokens → Option Program
  | .word "var" :: .word self :: .comma :: .word args :: .comma :: .word out :: .semi ::
      .word "var" :: .word base :: .gt :: xs => do
    guard (fresh fixed base && fresh (base :: fixed) self &&
      fresh (self :: base :: fixed) args && fresh (args :: self :: base :: fixed) out)
    let (src,tail) ← receiver xs
    finish base src (.pair self args) (some out) tail
  | .word "var" :: .word name :: .semi :: .word "var" :: .word base :: .gt :: xs => do
    let (src,tail) ← receiver xs
    withFlags name base src tail
  | .word "var" :: .word base :: .gt :: xs => do
    let (src,.word "var" :: .word name :: .semi :: tail) ← receiver xs | none
    withFlags name base src tail
  | _ => none

end Parser
def parse (ts : Lex.Tokens) := Parser.read (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpSplitCapture
