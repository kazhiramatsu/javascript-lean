import Test262IteratorProposalFirstRun

set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProposalFirst
open BoundInvocation (Input Reader)
open PrototypeGuards (consume lines)
open PrototypeGlobals (finish)
open JsProof.Test262.Runtime (Tokens)
open IteratorProposalReceiver (method header)
open IteratorProposalValidation (expression Argument)

abbrev lexAll := BoundInvocation.lexAll

def call : Reader (IteratorProposal.Method × ArrayScripts.Constant × Argument) := fun ts => do
  let (m,ts) ← method ts
  let (.constant field,.rc :: .comma :: ts) ← expression
    (← consume [.lc,.word "next",.colon] ts) | none
  let (x,ts) ← expression ts
  return ((m,field,x),← consume [.rp,.semi] ts)

def decode (ts : Input) : Option Program := do
  if let .word "let" :: .word it :: .eq :: ts := ts then
    guard (BoundInvocation.identifier it)
    let ((m,d,x),ts) ← call ts
    let (err,ts) ← header ts
    let [] ← finish (← consume [.word it,.dot,.word "next",.lp,.rp,.semi,.rc] ts) | none
    return ⟨m,d,x,true,err⟩
  let (err,ts) ← header ts
  let ((m,d,x),ts) ← call ts
  let [] ← finish (← consume [.rc] ts) | none
  return ⟨m,d,x,false,err⟩

def parse (ts : Tokens) : Option Program := do
  guard (lines ts)
  decode (ts.map Runtime.Token.lexeme)

end JsProof.Test262.IteratorProposalFirst
