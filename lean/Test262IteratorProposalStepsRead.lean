import Test262IteratorProposalStepsTerms

set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProposalSteps
open BoundInvocation (Input)
open PrototypeGuards (consume lines bool)
open PrototypeGlobals (finish)
open JsProof.Test262.Runtime (Tokens)

abbrev lexAll := BoundInvocation.lexAll

def invoked (it : String) (a : Form) (ts : Input) : Option Program := do
  if let some (err,t) := assertion ts then
    let ((m,x),t) ← arguments (← consume [.word it] t)
    let [] ← finish (← consume [.semi,.rc] t) | none
    return ⟨a,m,x,false,.throws err⟩
  let t ← consume [.word "assert",.dot,.word "sameValue",.lp,.word it] ts
  let ((m,x),.comma :: .word b :: t) ← arguments t | none
  let [] ← finish t | none
  return ⟨a,m,x,false,.boolean (← bool b)⟩

def advanced (it : String) (a : Form) (ts : Input) : Option Program := do
  let ((m,x),.semi :: ts) ← arguments ts | none
  let call := [Runtime.Lexeme.word it,.dot,.word "next",.lp,.rp,.semi]
  if let some (err,t) := assertion ts then
    let [] ← finish (← consume (call ++ [.rc]) t) | none
    return ⟨a,m,x,true,.throws err⟩
  let [] ← consume call ts | none
  return ⟨a,m,x,true,.ignored⟩

def decode (ts : Input) : Option Program := do
  if let some ((it,a),t) := literal ts then return ← invoked it a t
  let ((it,a),t) ← subclass ts
  if let .semi :: t := t then return ← invoked it a t
  advanced it a t

def parse (ts : Tokens) : Option Program := do
  guard (lines ts)
  decode (ts.map Runtime.Token.lexeme)

end JsProof.Test262.IteratorProposalSteps
