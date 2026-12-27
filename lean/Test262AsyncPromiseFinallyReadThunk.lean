import Test262AsyncPromiseFinallyLex

/-!
The two wrappers select different formal parameters and forward different argument lists. The source supplies the descriptor table and each observed invocation arity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseFinally
open PromiseMethod (take message)

def readExpected : Reader Expected := fun ts => do
  let ⟨.number n,_⟩ :: ts ← take [.lc,.word "length",.colon] ts | none
  let ⟨.str name,_⟩ :: ts ← take [.comma,.word "name",.colon] ts | none
  return (⟨n,name⟩,← take [.rc] ts)

def readGuarded (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "class",.word "MyError",.word "extends",.word "Error",.lc,.rc,
    .word "var",.word "myError",.eq,.word "new",.word "MyError",.lp,.rp,.semi,
    .word "Promise",.dot,.word "reject",.lp,.word "myError",.rp] ts
  let ts ← take [.dot,.word "finally",.lp,.word "function",.lp,.rp,.lc,.rc,.rp,
    .dot,.word "then",.lp,.word "function",.lp,.word "value",.rp,.lc,.word "$DONE",.lp] ts
  let ⟨.str _,_⟩ :: ts := ts | none
  take [.plus,.word "value",.rp,.semi,.rc,.comma,.word "function",.lp,.word "reason",.rp,
    .lc,.word "if",.lp,.word "reason",.same,.word "myError",.rp,.lc,.word "$DONE",
    .lp,.rp,.semi,.rc,.word "else",.lc,.word "$DONE",.lp,.word "reason",.rp,.semi,.rc,
    .rc,.rp,.semi] ts

def readValue (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "var",.word "value",.eq,.lc,.rc,.semi,.word "Promise",.dot,
    .word "resolve",.lp,.word "value",.rp,.dot,.word "finally",.lp,.word "function",
    .lp,.rp,.lc,.rc,.rp,.dot,.word "then",.lp,.lp,.rp] ts
  arrow [.word "$DONE",.lp,.rp,.comma,.word "$DONE",.rp,.semi] ts

def tableLookup (field : String) (ts : Tokens) : Option Tokens := do
  let ts ← same [.word "resolve",.dot,.word field] ts
  message (← take [.word "expected",.lb,.word "calls",.rb,.dot,.word field] ts)

def arityBranches (reject : Bool) : Reader (Nat × Nat) := fun ts => do
  let ts ← take [.word "if",.lp,.word "calls",.same,.number 0,.rp,.lc] ts
  if !reject then
    let ts ← message (← take [.word "value"] (← same [.word "resolve",.lp,.rp] ts))
    return ((0,0),← take [.rc] ts)
  let ts ← message (← take [.word "assert",.dot,.word "throws",.lp,
    .word "MyError",.comma,.word "resolve"] ts)
  let (first,ts) ← sameNumber [.word "arguments",.dot,.word "length"] ts
  let ts ← constructorChecks "reject" (← take [.rc,.word "else",.lc] ts)
  let (second,ts) ← sameNumber [.word "arguments",.dot,.word "length"] ts
  return ((first,second),← take [.rc] ts)

def readThunk (reject : Bool) : Reader File := fun ts => do
  let ts ← if reject then readGuarded ts else readValue ts
  let (zero,ts) ← readExpected (← take [.word "var",.word "calls",.eq,.number 0,.semi,
    .word "var",.word "expected",.eq,.lb] ts)
  let (one,ts) ← readExpected (← take [.comma] ts)
  let ts ← thenOverride reject (← take [.rb,.semi] ts)
  let ts ← if reject then some ts else constructorChecks "resolve" ts
  let ts ← tableLookup "name" (← tableLookup "length" ts)
  let ((a,b),ts) ← arityBranches reject ts
  let ts ← take [.word "calls",.addEq,.number 1,.semi] ts
  return (.thunk reject [zero,one] a b,← thenReturn reject ts)

end JsProof.Test262.AsyncPromiseFinally
