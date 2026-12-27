import Test262AsyncGeneratorRequestsSyntax

/-!
The deferred producer constructs its pending promise during the first request. Its resolver is invoked only after all listeners are installed. Preserve the restricted productions around async, yield, return, postfix increment and arrow.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorRequests.Read
open Destructuring.Read (take)
open AsyncGeneratorQueue.Read (sameLine same field endAssertion boolean keyword)

def generator (ts : Tokens) : Option Tokens := do
  take [.word "function",.star,.word "g",.lp,.rp,.lc]
    (← sameLine (← take [.word "async"] ts))

def literals (ts : Tokens) : Option (Pair × Tokens) := do
  let (a,t) ← keyword "yield" ts
  let (b,t) ← keyword "yield" t
  return (⟨a,b⟩,← take [.rc] t)

def deferred (ts : Tokens) : Option Tokens := do
  let t ← take [.word "var",.word "yieldorder",.eq,.number 0,.semi,.word "var",
    .word "resolveLatePromise",.semi,.word "function",.word "resolveLater",.lp,.rp,.lc,
    .word "return"] ts
  let t ← take [.word "new",.word "Promise",.lp,.word "resolve"] (← sameLine t)
  let t ← take [.arrow,.lc,.word "resolveLatePromise",.eq,.word "resolve",.semi,.rc,
    .rp,.semi,.rc] (← sameLine t)
  let t ← take [.word "yield"] (← generator t)
  let t ← take [.word "resolveLater",.lp,.rp,.semi,.word "yield"] (← sameLine t)
  take [.increment,.word "yieldorder",.semi,.rc] (← sameLine t)

def source (ts : Tokens) : Option (Producer × Tokens) := do
  if let some t := deferred ts then return (.deferred,t)
  let t ← take [.word "var",.word "order",.eq,.number 0,.semi] ts
  let (xs,t) ← literals (← generator t)
  return (.literal xs,t)

def iterator := take [.word "var",.word "iter",.eq,.word "g",.lp,.rp,.semi]

def request := take [.word "iter",.dot,.word "next",.lp,.rp]

def submission (name : String) (ts : Tokens) : Option Tokens := do
  take [.semi] (← request (← take [.word "var",.word name,.eq] ts))

def submissions (ts : Tokens) : Option Tokens := do
  submission "item3" (← submission "item2" (← submission "item1" ts))

def item : Reader Item
  | ⟨.word "item1",_⟩ :: rest => some (.first,rest)
  | ⟨.word "item2",_⟩ :: rest => some (.second,rest)
  | ⟨.word "item3",_⟩ :: rest => some (.third,rest)
  | _ => none

def callback := take [.dot,.word "then",.lp,.word "function",.lp,.word "result",.rp,.lc]

def fields (ts : Tokens) : Option (Fields × Tokens) := do
  let (order,t) ← AsyncGen.scalar ts
  let (value,t) ← AsyncGen.scalar (← field "result" "value" (← endAssertion t))
  let (done,t) ← boolean (← field "result" "done" (← endAssertion t))
  return (⟨order,value,done⟩,← endAssertion t)

def watch (ts : Tokens) : Option (Watch × Tokens) := do
  let (ref,t) ← item ts
  let t ← sameLine (← take [.word "resolvedorder"] (← callback t))
  let t ← same (← take [.increment,.semi] t)
  let (f,t) ← fields (← take [.word "resolvedorder",.comma] t)
  return (⟨ref,f⟩,← take [.rc,.rp] t)

def release := take [.word "resolveLatePromise",.lp,.increment,.word "yieldorder",.rp,.semi]

def joined (ts : Tokens) : Option Program := do
  let (source,t) ← source ts
  let t ← submissions (← iterator t)
  let t ← take [.word "var",.word "resolvedorder",.eq,.number 0,.semi,
    .word "Promise",.dot,.word "all",.lp,.lb] t
  let (a,t) ← watch t
  let (b,t) ← watch (← take [.comma] t)
  let (c,t) ← watch (← take [.comma] t)
  let t ← take [.rb,.rp,.dot,.word "then",.lp,.word "function",.lp,.rp,.lc,
    .word "$DONE",.lp,.rp,.semi,.rc,.comma,.word "$DONE",.rp,.semi] t
  match source with
  | .literal _ => guard t.isEmpty
  | .deferred => guard (← release t).isEmpty
  return .joined source ⟨a,b,c⟩

end JsProof.Test262.AsyncGeneratorRequests.Read
