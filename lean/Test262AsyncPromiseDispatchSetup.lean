import Test262AsyncPromiseDispatchLex

/-!
Constrain the declaration order, lexical bindings, assignment receivers
and exact argument lists. In the subclass case, acquiring both bound
methods must precede either write. Accepted probes include the property
being measured, its executable expectation and an optional inert message.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseDispatch
open AsyncPromiseIter (take quoted noBreak number asciiKey)

def boundPromise (ts : Tokens) := save "boundPromiseResolve" "Promise" "resolve" ts

def boundThen (ts : Tokens) := save "boundThen" "promise" "then" ts

def assign (owner key : String) (ts : Tokens) :=
  take [.word owner,.dot,.word key,.eq] ts

def countCalls (owner dest count : String) (ts : Tokens) : Option Tokens := do
  let ts ← beginFunction (← assign owner "resolve" ts)
  boundCall dest (← increment count ts)

def numbered : Reader Setup := fun ts => do
  let custom := take [.word "class",.word "Custom",.word "extends",.word "Promise",.lc,.rc] ts
  let (xs,ts) ← array "values" (.numeral 0) (custom.getD ts)
  if custom.isSome then
    let ts ← counter "presolveCallCount" (← counter "cresolveCallCount" ts)
    let ts ← boundPromise (← save "boundCustomResolve" "Custom" "resolve" ts)
    let ts ← countCalls "Custom" "boundCustomResolve" "cresolveCallCount" ts
    let tail ← countCalls "Promise" "boundPromiseResolve" "presolveCallCount" ts
    return (.numbered true xs,tail)
  let ts ← boundPromise (← counter "callCount" ts)
  let tail ← countCalls "Promise" "boundPromiseResolve" "callCount" ts
  return (.numbered false xs,tail)

def getter : Reader Setup := fun ts => do
  let declared := array "promises" (.rejected 0) ts
  let (xs,ts) := declared.getD ([],ts)
  -- Empty input has one canonical spelling in this profile, Promise.any([]).
  guard (declared.isNone || !xs.isEmpty)
  let ts ← counter "callCount" (← counter "getCount" (← boundPromise ts))
  let ts ← take [.word "Object",.dot,.word "defineProperty",.lp,.word "Promise",.comma,
    asciiKey "resolve",.comma,.lc,.word "configurable",.colon,.word "true",.comma,
    .word "get",.lp,.rp,.lc] ts
  let ts ← beginFunction (← returning (← increment "getCount" ts))
  let ts ← boundCall "boundPromiseResolve" (← increment "callCount" ts)
  return (.getter xs,← take [.rc,.rc,.rp,.semi] ts)

def eachPromise : Reader Setup := fun ts => do
  let (xs,ts) ← array "promises" .resolved ts
  guard (!xs.isEmpty)
  let ts ← take [.word "promises",.dot,.word "forEach",.lp,.word "promise"]
    (← counter "callCount" ts)
  let ts ← boundThen (← take [.lc] (← arrow ts))
  let ts ← beginFunction (← assign "promise" "then" ts)
  let ts ← take [.word "this",.comma,.word "promises",.lb,.word "callCount",.rb]
    (← assertSame ts)
  let ts ← boundCall "boundThen" (← increment "callCount" (← endAssert ts))
  return (.forEach xs.length,← take [.rc,.rp,.semi] ts)

def functionTest (name : String) (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "typeof",.word name,.comma,asciiKey "function"] (← assertSame ts)
  endAssert ts

def thenProbe : Reader Setup := fun ts => do
  let ts ← take [.word "Promise",.dot,.word "resolve",.lp,.rp,.semi] (← declaration "promise" ts)
  let ts ← counter "callCount" (← boundThen ts)
  let ts ← take [.word "function",.lp,.word "resolver",.comma,.word "rejectElement",.rp,.lc]
    (← assign "promise" "then" ts)
  let ts ← endAssert (← take [.word "this",.comma,.word "promise"] (← assertSame ts))
  let (n,ts) ← lengthTest "resolver" (← functionTest "resolver" ts)
  let (m,ts) ← lengthTest "rejectElement" (← functionTest "rejectElement" ts)
  let ts ← take [.increment,.semi] (← noBreak (← take [.word "callCount"] ts))
  let ts ← take [.word "boundThen",.lp,.word "resolver",.comma,.word "rejectElement",
    .rp,.semi,.rc,.semi] (← returning ts)
  return (.thenProbe n m,ts)

def resolveProbe (ts : Tokens) : Option (Nat × Tokens) := do
  let ts ← beginFunction (← assign "Promise" "resolve" (← boundPromise ts))
  let (n,ts) ← lengthTest "args" ts
  let ts ← endAssert (← take [.word "this",.comma,.word "Promise"] (← assertSame ts))
  return (n,← boundCall "boundPromiseResolve" ts)

end JsProof.Test262.AsyncPromiseDispatch
