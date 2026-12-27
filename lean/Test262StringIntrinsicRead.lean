import Test262StringIntrinsicRun

/-! Match the function passed to the helper and the target of the
following new expression independently. No alias can intervene. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.StringIntrinsic
abbrev lexAll := StringCreationScan.lexAll

namespace Parser
open TypedArrayBrands (Tokens Reader)
open BigIntMethod.Parser (close)

def assertion : Reader Bool
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "isConstructor" ::
      .lp :: .word "String" :: .rp :: .comma :: .word answer :: xs => do
    guard (answer = "true" ∨ answer = "false")
    return (answer == "true",← close none xs)
  | _ => none

def program (ts : Tokens) : Option Program := do
  let (answer,xs) ← assertion ts
  let (⟨true,input⟩,[.semi]) ← StringCreation.Parser.invocation xs | none
  return ⟨answer,input⟩

end Parser

def parse (ts : Lex.Tokens) := Parser.program (ts.map Lex.Token.kind)

end JsProof.Test262.StringIntrinsic
