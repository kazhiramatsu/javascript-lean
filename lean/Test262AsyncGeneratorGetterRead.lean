import Test262AsyncGeneratorGetterSyntax

/-!
The source defines one constructor property from a literal descriptor object containing only the get field. Its configurable and enumerable flags default to false. The throw and each arrow respect line terminators. Both branches of the reaction and all observation expressions are checked.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorGetter.Read
open Destructuring.Read (take)
open AsyncGeneratorQueue.Read (sameLine same field endAssertion boolean stringArg trap)

def text : Reader Values.Text
  | ⟨.str x,_⟩ :: t => some (x,t)
  | _ => none

def poison (ts : Tokens) : Option (Poison × Tokens) := do
  let t ← take [.word "let",.word "brokenPromise",.eq,.word "Promise",.dot,.word "resolve",.lp] ts
  let (x,t) ← AsyncGen.scalar t
  let t ← take [.rp,.semi,.word "Object",.dot,.word "defineProperty",.lp,
    .word "brokenPromise",.comma,.str (ascii "constructor"),.comma,.lc,.word "get",
    .colon,.word "function",.lp,.rp,.lc,.word "throw"] t
  let (message,t) ← text (← take [.word "new",.word "Error",.lp] (← sameLine t))
  return (⟨x,message⟩,← take [.rp,.semi,.rc,.rc,.rp,.semi] t)

def generator (ts : Tokens) : Option Tokens := do
  let t ← take [.word "var",.word "g",.eq,.word "async"] ts
  take [.word "function",.star,.lp,.rp,.lc] (← sameLine t)

def iterator := take [.word "var",.word "it",.eq,.word "g",.lp,.rp,.semi]

def method := take [.word "it",.dot,.word "return",.lp,.word "brokenPromise",.rp]

def done := take [.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp,.semi]

def arrow (ts : Tokens) := do take [.arrow,.lc] (← sameLine ts)

def fields (name : String) (ts : Tokens) : Option (Expected × Tokens) := do
  let (v,t) ← AsyncGen.scalar (← field name "value" ts)
  let (d,t) ← boolean (← field name "done" (← endAssertion t))
  return (⟨v,d⟩,← endAssertion t)

def message (name : String) (ts : Tokens) : Option (Values.Text × Tokens) := do
  let (expected,t) ← text (← field name "message" ts)
  return (expected,← endAssertion t)

def reject (blocked : Bool) (ts : Tokens) : Option (Values.Text × Tokens) := do
  let t ← take [.dot,.word "then",.lp,.lp,.rp] (← method ts)
  let t ← trap (← arrow t)
  let t ← arrow (← take [.rc,.comma,.word "err"] t)
  let t ← if blocked then endAssertion (← take [.word "assert",.lp,.word "unblocked"] t)
    else some t
  let (expected,t) ← message "err" t
  return (expected,← done (← take [.rc,.rp] t))

def unopened (ts : Tokens) : Option Program := do
  let t ← trap (← generator ts)
  let (source,t) ← poison (← iterator (← take [.rc,.semi] t))
  let (expected,[]) ← reject false t | none
  return ⟨source,.unopened,expected⟩

end JsProof.Test262.AsyncGeneratorGetter.Read
