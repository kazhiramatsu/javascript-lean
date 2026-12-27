import Test262AsyncDelegateForm

/- All handlers, nested requests, assertion operands and the final
synchronous count check are part of the accepted source. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncDelegate
open Destructuring.Read (take)

def assertAt (name : String) :=
  take [.word "assert",.dot,.word "sameValue",.lp,.word name]

def numberCheck (name : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let ⟨.number n,_⟩ :: rest ← take [.comma] (← assertAt name ts) | none
  return (n,← message rest)

def asserted (name value : String) (ts : Tokens) : Option Tokens := do
  message (← take [.comma,.word value] (← assertAt name ts))

def reportTail :=
  take [.rc,.rp,.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp,.semi]

def afterError (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "iter",.dot,.word "next",.lp,.rp,.dot,.word "then",.lp,
    .lp,.lc,.word "done",.comma,.word "value",.rc,.rp] ts
  let ts ← asserted "done" "true" (← take [.lc] (← arrow ts))
  let ts ← reportTail (← asserted "value" "undefined" ts)
  take [.rc,.rp,.dot,.word "catch",.lp,.word "$DONE",.rp,.semi] ts

def rejectHandler (s : Setup) (ts : Tokens) : Option (Observer × Tokens) := do
  let ts ← raiseTest (← take [.lc] (← arrow ts))
  let ts ← arrow (← take [.rc,.comma,.word "v"] ts)
  let ts ← assertAt "v" (← take [.lc] ts)
  let (expected,ts) ← if let some rest := take [.dot,.word "constructor",.comma,.word "TypeError"] ts then
    some (Expected.typeError,rest)
  else do
    guard s.reason
    pure (Expected.reason,← take [.comma,.word "reason"] ts)
  let ts ← message ts
  let (count,ts) ← match numberCheck "calls" ts with
    | none => some (none,ts)
    | some (n,tail) => do
      guard s.calls
      pure (some n,tail)
  return (.reject expected count,← afterError ts)

def observe (s : Setup) (ts : Tokens) : Option (Observer × Tokens) := do
  let ts ← take [.word "iter",.dot,.word "next",.lp,.rp,.dot,.word "then",.lp,.lp] ts
  if let some tail := take [.rp] ts then return ← rejectHandler s tail
  let ts ← arrow (← take [.lc,.word "value",.comma,.word "done",.rc,.rp] ts)
  let (n,ts) ← numberCheck "value" (← take [.lc] ts)
  let ts ← asserted "done" "false" ts
  return (.yieldValue n,← reportTail ts)

def afterCount (form : Form) (ts : Tokens) : Option Tokens := do
  let .classMethod _ isStatic true := form | return ts
  let ts ← own [.word "C",.dot,.word "prototype"] ts
  let ts ← own [.word "C"] ts
  if isStatic then return ts
  own [.word "c"] ts

def parse (ts : Tokens) : Option Program := do
  let (s,ts) ← setup ts
  let (form,ts) ← generator ts
  let (observer,ts) ← observe s ts
  let (n,tail) ← numberCheck "callCount" ts
  let [] ← afterCount form tail | none
  return ⟨s,form,observer,n⟩

end JsProof.Test262.AsyncDelegate
