import Test262AsyncPromiseCapabilityLex

/-!
The three paths distinguish a callable then, a restored static identity override and a constructor returning an existing promise. The argument passed to the saved resolve must be the promise itself.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseCapability
open PromiseMethod (take)

def readCustom : Reader File := fun ts => do
  let ts ← take [.word "var",.word "value",.eq,.lc,.rc,.semi,.word "var",.word "thenableValue",
    .eq,.lc,.word "then",.colon,.word "function",.lp,.word "resolve",.rp,.lc,
    .word "resolve",.lp,.word "value",.rp,.semi,.rc,.rc,.semi] ts
  let ts ← take [.word "var",.word "thenable",.eq,.word "new",.word "Promise",.lp,
    .word "function",.lp,.word "resolve",.rp,.lc,.word "resolve",.lp,.rp,.semi,.rc,.rp,.semi] ts
  let ts ← take [.word "thenable",.dot,.word "then",.eq,.word "function",.lp,.word "resolve",.rp,
    .lc,.word "resolve",.lp,.word "thenableValue",.rp,.semi,.rc,.semi] ts
  let ts ← thenBlock (← take [.word "Promise",.dot,.word "race",.lp,.lb,.word "thenable",.rb,.rp] ts)
  let (mismatch,ts) ← identity "val" "value" ts
  let (wrong,ts) ← failure (← take [.comma] ts)
  return (.custom mismatch wrong,← take [.rp,.semi] ts)

def selfGuard (race : Bool) : Reader File := fun ts => do
  let (wrong,ts) ← failure (← thenBlock ts)
  let (missing,ts) ← unlessBody (← take [.comma,.word "function",.lp,.word "value",.rp,.lc,
    .word "if",.lp,.bang,.word "value",.rp,.lc] ts)
  let (classError,ts) ← unlessBody (← take [.word "if",.lp,.word "value",.dot,.word "constructor",
    .word "!==",.word "TypeError",.rp,.lc] ts)
  return (.self race wrong missing classError,← take [.rp,.semi] (← success ts))

def readRaceSelf : Reader File := fun ts => do
  let ts ← take [.word "var",.word "self",.comma,.word "resolve",.semi,
    .word "var",.word "builtinResolve",.eq,.word "Promise",.dot,.word "resolve",.semi] ts
  let ts ← take [.word "var",.word "thenable",.eq,.lc,.word "then",.colon,.word "function",.lp,
    .word "r",.rp,.lc,.word "resolve",.eq,.word "r",.semi,.rc,.rc,.semi] ts
  let ts ← take [.word "try",.lc,.word "Promise",.dot,.word "resolve",.eq,.word "function",.lp,
    .word "v",.rp,.lc,.word "return"] ts
  let ts ← nextLineRestricted [.word "v",.semi,.rc,.semi,.word "self",.eq,.word "Promise",
    .dot,.word "race",.lp,.lb,.word "thenable",.rb,.rp,.semi,.rc] ts
  let ts ← take [.word "finally",.lc,.word "Promise",.dot,.word "resolve",.eq,
    .word "builtinResolve",.semi,.rc,.word "resolve",.lp,.word "self",.rp,.semi,.word "self"] ts
  selfGuard true ts

def readResolveSelf : Reader File := fun ts => do
  let ts ← take [.word "var",.word "resolve",.comma,.word "reject",.semi,.word "var",
    .word "promise",.eq,.word "new",.word "Promise",.lp,.word "function",.lp,.word "_resolve",
    .comma,.word "_reject",.rp,.lc,.word "resolve",.eq,.word "_resolve",.semi,.word "reject",
    .eq,.word "_reject",.semi,.rc,.rp,.semi] ts
  let ts ← take [.word "var",.word "P",.eq,.word "function",.lp,.word "executor",.rp,.lc,
    .word "executor",.lp,.word "resolve",.comma,.word "reject",.rp,.semi,.word "return"] ts
  let ts ← nextLineRestricted [.word "promise",.semi,.rc,.semi,.word "Promise",.dot,
    .word "resolve",.dot,.word "call",.lp,.word "P",.comma,.word "promise",.rp] ts
  selfGuard false ts

end JsProof.Test262.AsyncPromiseCapability
