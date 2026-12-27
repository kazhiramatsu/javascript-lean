import Test262AsyncPromiseFinallyLex

/-!
Capture the numeric expectations and the selected resolver. All uses of the selected resolver have to designate the same formal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseFinally
open PromiseMethod (take)

def readSeed : Reader Seed := fun ts => do
  if let some tail := take [.word "new",.word "FooPromise",.lp,.word "r"] ts then
    return (.create,← arrow [.word "r",.lp,.rp,.rp] tail)
  let ⟨.word method,_⟩ :: ts ← take [.word "FooPromise",.dot] ts | none
  guard (method == "resolve" || method == "reject")
  return (if method == "resolve" then .resolve else .reject,← take [.lp,.rp] ts)

def readCount : Reader File := fun ts => do
  let ts ← take [.word "var",.word "count",.eq,.number 0,.semi,.word "class",
    .word "FooPromise",.word "extends",.word "Promise",.lc,.word "constructor",.lp,
    .word "resolve",.comma,.word "reject",.rp,.lc,.word "count"] ts
  let ts ← narrow [.increment,.semi,.word "return"] ts
  let (seed,ts) ← readSeed (← narrow [.word "super",.lp,.word "resolve",.comma,.word "reject",
    .rp,.semi,.rc,.rc] ts)
  let ts ← arrow [.lc,.rc,.rp] (← take [.dot,.word "finally",.lp,.lp,.rp] ts)
  let (n,ts) ← sameNumber [.word "count"] (← observerArrow (seed == .reject) ts)
  return (.count seed n,← host (← take [.rc,.rp] ts))

def readResolving : Reader File := fun ts => do
  let ⟨.number n,_⟩ :: ts ← take [.word "Promise",.dot,.word "resolve",.lp] ts | none
  let ts ← take [.rp,.dot,.word "then",.lp,.word "function",.lp,.rp,.lc,.word "return"] ts
  let ts ← narrow [.word "Promise",.dot,.word "resolve",.lp,.rp,.semi,.rc,.rp] ts
  let ts ← thenOverride true (← host ts)
  let (which,ts) ← (match constructorChecks "reject" ts with
    | some rest => some (true,rest)
    | none => (constructorChecks "resolve" ts).map (fun rest => (false,rest)))
  let name := if which then "reject" else "resolve"
  let (arity,ts) ← sameNumber [.word name,.dot,.word "length"] ts
  let (fnName,ts) ← sameName [.word name,.dot,.word "name"] ts
  return (.resolving n which ⟨arity,fnName⟩,← thenReturn true ts)

end JsProof.Test262.AsyncPromiseFinally
