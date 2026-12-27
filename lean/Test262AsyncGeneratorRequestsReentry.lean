import Test262AsyncGeneratorRequestsRead

/-!
The second subscription is installed from inside g. The valueisset assignment is after that registration but before the first yield. The third next appears in the outer fulfillment handler only.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorRequests.Read
open Destructuring.Read (take)
open AsyncGeneratorQueue.Read (same endAssertion stringArg)

def ordered (ts : Tokens) : Option (Fields × Tokens) := do
  fields (← take [.increment,.word "executionorder",.comma] (← same ts))

def catchDone := take [.rp,.dot,.word "catch",.lp,.word "$DONE",.rp]

def statement : Tokens → Option Tokens
  | ⟨.semi,_⟩ :: t => some t
  | t@(⟨.word "valueisset",true⟩ :: _) => some t
  | _ => none

def internal (ts : Tokens) : Option (Fields × Tokens) := do
  let t ← callback (← request ts)
  let t ← endAssertion (← take [.word "assert",.lp,.word "valueisset"] t)
  let (f,t) ← ordered t
  let t ← take [.rc,.comma,.word "function",.lp,.rp,.lc,.word "$DONE",.lp,
    .word "new",.word "Test262Error"] t
  let t ← take [.rp,.semi,.rc] (← stringArg t)
  return (f,← statement (← catchDone t))

def nested (ts : Tokens) : Option Program := do
  let t ← take [.word "var",.word "iter",.comma,.word "result",.semi,.word "var",
    .word "executionorder",.eq,.number 0,.semi,.word "var",.word "valueisset",.eq,
    .word "false",.semi] ts
  let (b,t) ← internal (← generator t)
  let (xs,t) ← literals (← take [.word "valueisset",.eq,.word "true",.semi] t)
  let t ← take [.word "iter",.eq,.word "g",.lp,.rp,.semi] t
  let (a,t) ← ordered (← callback (← request t))
  let (c,t) ← ordered (← callback (← request t))
  let t ← take [.rc,.rp,.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",
    .rp,.semi,.rc] t
  let [] ← take [.semi] (← catchDone t) | none
  return .nested xs ⟨a,b,c⟩

end JsProof.Test262.AsyncGeneratorRequests.Read
