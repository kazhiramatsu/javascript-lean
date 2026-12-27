import Test262AsyncGeneratorQueueSetup

/-!
A following throw of Test262Error is only unreachable when resume is abrupt. In contrast it is always unreachable after the final return or throw. All bodies must still be parsed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorQueue.Read
open Destructuring.Read (take)

def trap (ts : Tokens) : Option Tokens := do
  let t ← sameLine (← take [.word "throw"] ts)
  take [.semi] (← stringArg (← take [.word "new",.word "Test262Error"] t))

def keyword (name : String) (ts : Tokens) : Option (Values.Datum × Tokens) := do
  let (value,t) ← AsyncGen.scalar (← sameLine (← take [.word name] ts))
  return (value,← take [.semi] t)

def exit (decl : Declaration) (ts : Tokens) : Option (Cleanup × Tokens) := do
  if let some (value,t) := keyword "return" ts then
    return (.returning value,(trap t).getD t)
  if let some (value,t) := keyword "yield" ts then
    return (.yielding value,t)
  let t ← take [.semi] (← named decl (← sameLine (← take [.word "throw"] ts)))
  return (.throwing,(trap t).getD t)

def handler (decl : Declaration) (ts : Tokens) : Option (Cleanup × Tokens) := do
  if let some t := take [.word "finally",.lc] ts then
    let (cleanup,t) ← exit decl t
    return (cleanup,← take [.rc] t)
  let t ← same (← take [.word "catch",.lp,.word "err",.rp,.lc] ts)
  let t ← endAssertion (← named decl (← take [.word "err",.comma] t))
  let (value,t) ← keyword "return" t
  return (.recover value,← take [.rc] t)

def programBody (decl : Declaration) (ts : Tokens) : Option (SourceBody × Tokens) := do
  let t ← sameLine (← take [.word "var",.word "g",.eq,.word "async"] ts)
  let t ← take [.word "function",.star,.lp,.rp,.lc] t
  if let some rest := take [.rc,.semi] t then return (.empty,rest)
  if let some t := trap t then return (.trap,← take [.rc,.semi] t)
  let nested := take [.word "try",.lc] t
  let (value,t) ← keyword "yield" (nested.getD t)
  let t ← trap t
  if !nested.isSome then return (.one value .propagate,← take [.rc,.semi] t)
  let (cleanup,t) ← handler decl (← take [.rc] t)
  return (.one value cleanup,← take [.rc,.semi] t)

end JsProof.Test262.AsyncGeneratorQueue.Read
