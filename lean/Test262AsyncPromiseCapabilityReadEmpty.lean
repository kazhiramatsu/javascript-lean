import Test262AsyncPromiseCapabilityLex

/-!
These constructors synchronously supply a pair of callable functions. One returns a new Promise with a throwing resolver, the other a separate object only during then.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseCapability
open PromiseMethod (take message)

def capabilityConstructor (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "var",.word "thrown",.eq,.word "new",.word "Test262Error",.lp,.rp,
    .semi,.word "var",.word "P",.eq,.word "function",.lp,.word "executor",.rp,
    .lc,.word "return"] ts
  let ts ← nextLineRestricted [.word "new",.word "Promise",.lp,.word "function",.lp,
    .word "_",.comma,.word "reject",.rp,.lc,.word "executor",.lp,.word "function",
    .lp,.rp,.lc,.word "throw"] ts
  nextLineRestricted [.word "thrown",.semi,.rc,.comma,.word "reject",.rp,.semi,
    .rc,.rp,.semi,.rc,.semi] ts

def resolverMethod : Reader Bool := fun ts => do
  if let some tail := useIntrinsic ts then return (false,tail)
  let ts ← take [.word "P",.dot,.word "resolve",.eq,.word "function",.lp,.rp,.lc,
    .word "throw"] ts
  return (true,← nextLineRestricted [.word "new",.word "Test262Error",.lp,.rp,.semi,.rc,.semi] ts)

def readEmpty : Reader File := fun ts => do
  let (poison,ts) ← resolverMethod (← capabilityConstructor ts)
  let ⟨.word op,_⟩ :: ts ← take [.word "Promise",.dot] ts | none
  guard (op == "all" || op == "allSettled")
  let ts ← thenBlock (← take [.dot,.word "call",.lp,.word "P",.comma,.lb,.rb,.rp] ts)
  let (wrong,ts) ← failure ts
  let (mismatch,ts) ← identity "reason" "thrown" (← take [.comma] ts)
  return (.empty (op == "allSettled") poison wrong mismatch,← take [.rp,.semi] ts)

def readDerived : Reader File := fun ts => do
  let ts ← take [.word "var",.word "createBadPromise",.eq,.word "false",.semi,.word "var",
    .word "object",.eq,.lc,.rc,.semi,.word "class",.word "P",.word "extends",.word "Promise",
    .lc,.word "constructor",.lp,.word "executor",.rp,.lc,.word "if",.lp,
    .word "createBadPromise",.rp,.lc,.word "executor",.lp,.word "function",.lp,.word "v",
    .rp,.lc] ts
  let ts ← message (← take [.word "object"] (← same "v" ts))
  let ts ← take [.comma,.word "function",.lp,.word "e",.rp,.lc,.word "$DONE",.lp,.word "e",
    .rp,.semi,.rc,.rp,.semi,.word "return"] (← success ts)
  let ts ← nextLineRestricted [.word "object",.semi,.rc,.word "return"] ts
  let ts ← nextLineRestricted [.word "super",.lp,.word "executor",.rp,.semi,.rc,.rc] ts
  let ts ← take [.word "var",.word "p",.eq,.word "P",.dot,.word "resolve",.lp,
    .word "object",.rp,.semi,.word "createBadPromise",.eq,.word "true",.semi,
    .word "var",.word "q",.eq,.word "p",.dot,.word "then",.lp,.rp,.semi,
    .word "createBadPromise",.eq,.word "false",.semi] ts
  return (.derived,← message (← take [.word "object"] (← same "q" ts)))

end JsProof.Test262.AsyncPromiseCapability
