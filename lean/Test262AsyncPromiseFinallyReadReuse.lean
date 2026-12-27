import Test262AsyncPromiseFinallyLex

/-!
Both producers must use the same static method. The cleanup returns the second promise. The receiver filter, callback selection and comparison are linked to the same bindings and index.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseFinally
open PromiseMethod (take message)

def readStored (reject : Bool) (i : Nat) (ts : Tokens) : Option Tokens := do
  let invoke := [JsProof.Test262.Runtime.Lexeme.word "mp2Calls",.lb,.number i,.rb,.dot,
    .word "resolve",.lp,.rp]
  if !reject then return ← message (← take [.word "mp1Value"] (← same invoke ts))
  let ts ← take [.word "var",.word "thrown",.eq,.word "false",.semi,.word "try",.lc] ts
  let ts ← take (invoke ++ [.semi,.rc,.word "catch",.lp,.word "error",.rp,.lc,
    .word "thrown",.eq,.word "true",.semi]) ts
  let ts ← message (← take [.word "mp1Value"] (← same [.word "error"] ts))
  message (← take [.rc,.word "assert",.lp,.word "thrown"] ts)

def readLogged (reject : Bool) : Reader (Nat × Nat × Nat) := fun ts => do
  let (total,ts) ← sameNumber [.word "thenCalls",.dot,.word "length"] ts
  let ts ← take [.word "var",.word "mp2Calls",.eq,.word "thenCalls",.dot,.word "filter",
    .lp,.word "c"] ts
  let ts ← arrow [.word "c",.dot,.word "promise",.same,.word "mp2",.rp,.semi] ts
  let (hits,ts) ← sameNumber [.word "mp2Calls",.dot,.word "length"] ts
  let ⟨.number i,_⟩ :: ts ← take [.word "assert",.dot,.word "sameValue",.lp,
    .word "mp2Calls",.lb] ts | none
  let ts ← message (← take [.rb,.dot,.word "reject",.comma,.word "undefined"] ts)
  return ((total,hits,i),← readStored reject i ts)

def readReuse : Reader File := fun ts => do
  let ts ← take [.word "class",.word "MyPromise",.word "extends",.word "Promise",.lc,.rc,
    .word "var",.word "mp1Value",.eq,.lc,.rc,.semi] ts
  let ⟨.word method,_⟩ :: ts ← take [.word "var",.word "mp1",.eq,.word "MyPromise",.dot] ts | none
  guard (method == "resolve" || method == "reject")
  let reject := method == "reject"
  let ⟨.number n,_⟩ :: ts ← take [.lp,.word "mp1Value",.rp,.semi,.word "var",.word "mp2",
    .eq,.word "MyPromise",.dot,.word method,.lp] ts | none
  let ts ← thenOverride true (← take [.rp,.semi,.word "var",.word "thenCalls",.eq,.lb,.rb,.semi] ts)
  let ts ← thenReturn true (← take [.word "thenCalls",.dot,.word "push",.lp,.lc,.word "promise",
    .colon,.word "this",.comma,.word "resolve",.comma,.word "reject",.rc,.rp,.semi] ts)
  let ts ← arrow [.word "mp2",.rp] (← take [.word "mp1",.dot,.word "finally",.lp,.lp,.rp] ts)
  let ((total,hits,i),ts) ← readLogged reject (← observerArrow reject ts)
  return (.reuse reject n total hits i,← host (← take [.rc,.rp] ts))

end JsProof.Test262.AsyncPromiseFinally
