import Test262IteratorProposalReceiverRun

set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProposalReceiver
open BoundInvocation (Input Reader)
open PrototypeGuards (consume lines)
open PrototypeGlobals (finish)
open JsProof.Test262.Runtime (Tokens)
open IteratorProposalValidation (expression)

abbrev lexAll := BoundInvocation.lexAll

def trail (ts : Input) : Option Input := do
  let ts ← consume [.word "Object",.dot,.word "defineProperty",.lp,.word "Number",.dot,
    .word "prototype",.comma] ts
  let .str name :: ts := ts | none
  guard (name == Assignments.ascii "next")
  let ts ← consume [.comma,.lc,.word "get",.colon,.word "function",.lp,.rp,.lc,.word "throw",
    .word "new",.word "Test262Error",.lp,.rp,.semi,.rc] ts
  let ts := (consume [.comma] ts).getD ts
  consume [.rc,.rp,.semi] ts

def method : Reader IteratorProposal.Method := fun ts => do
  let .word name :: ts ← consume [.word "Iterator",.dot,.word "prototype",.dot] ts | none
  return (← IteratorProposal.ofName name,← consume [.dot,.word "call",.lp] ts)

def header (ts : Input) : Option (Bool × Input) := do
  let .word err :: ts ← consume [.word "assert",.dot,.word "throws",.lp] ts | none
  guard (err == "TypeError" || err == "RangeError")
  return (err == "TypeError",← consume [.comma,.word "function",.lp,.rp,.lc] ts)

def trial : Reader Trial := fun ts => do
  let (err,ts) ← header ts
  let (m,ts) ← method ts
  let (.constant self,.comma :: ts) ← expression ts | none
  let (x,ts) ← expression ts
  return (⟨m,self,x,err⟩,← finish (← consume [.rp,.semi,.rc] ts))

def parse (ts : Tokens) : Option Program := do
  guard (lines ts)
  let (first,ts) ← trial (ts.map Runtime.Token.lexeme)
  let (second,[]) ← trial (← trail ts) | none
  return ⟨first,second⟩

end JsProof.Test262.IteratorProposalReceiver
