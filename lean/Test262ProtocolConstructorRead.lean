import Test262ProtocolConstructorCheck
import Test262ProtocolPropertyRead

/-! Parse the helper expression and the attempted explicit construction
separately. An optional local may only bind a new empty RegExp. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.ProtocolConstructor
open TypedArrayBrands (Tokens Reader)
open BigIntMethod.Parser (close)
open ProtocolSymbols
abbrev lexAll := StringCreationScan.lexAll

def assertion : Reader (Method × Bool)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "isConstructor" :: .lp :: xs => do
    let (m,.rp :: .comma :: .word b :: rest) ← member xs | none
    guard (b = "true" ∨ b = "false")
    return ((m,b == "true"),← close none rest)
  | _ => none

def attempt : Reader Target
  | .word "new" :: xs => do
    let (m,tail) ← member xs
    return (.direct m,tail)
  | .word "let" :: .word name :: .gt :: .word "new" :: .word "RegExp" ::
      .lp :: .text [] :: .rp :: .semi :: .word "new" :: .word ref :: xs => do
    guard (Realm.scriptIdentifier name && !["arguments","eval","isConstructor"].contains name)
    guard (name = ref)
    let (.regexp hook,tail) ← selected "RegExp" xs | none
    return (.instanceOf name hook,tail)
  | _ => none

def read (ts : Tokens) : Option Program := do
  let ((method,answer),.word "assert" :: .dot :: .word "throws" :: .lp ::
    .word "TypeError" :: .comma :: .lp :: .rp :: .word "=>" :: .lc :: rest) ← assertion ts | none
  let (target,[.lp,.rp,.semi,.rc,.rp,.semi]) ← attempt rest | none
  guard (method = target.method)
  return ⟨method,answer,target⟩

def parse (ts : Lex.Tokens) := read (ts.map Lex.Token.kind)

end JsProof.Test262.ProtocolConstructor
