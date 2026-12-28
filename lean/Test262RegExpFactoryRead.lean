import Test262RegExpFactoryTerms

/-! Every access is checked against its binding. No captured
names, callbacks, other writes or partially consumed scripts. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpFactory
open TypedArrayBrands (Tokens)
abbrev lexAll := RegExpScan.lexAll

def Parser.program : Tokens → Option Program
  | .word "function" :: .word name :: .lp :: .rp :: .lc :: .word "return" :: ts => do
    guard (Realm.scriptIdentifier name)
    let (body,.rc :: rest) ← literal ts | none
    let (same,.word "var" :: .word a :: .gt :: .lb :: .rb :: .semi :: rest) ← calls name rest | none
    guard (Realm.scriptIdentifier a)
    let ((i,n),.word target :: .lb :: .word index :: .rb :: .gt :: rest) ← loopHeader rest | none
    guard (name ≠ a ∧ name ≠ i ∧ a ≠ i ∧ target = a ∧ index = i)
    let (rhs,.rc :: rest) ← literal rest | none
    let (j,k,query) ← slots a rest
    return ⟨name,body,same,a,i,n,rhs,j,k,query⟩
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := Parser.program (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpFactory
