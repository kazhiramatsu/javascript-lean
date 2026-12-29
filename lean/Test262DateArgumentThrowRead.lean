import Test262DateArgumentThrowRun
import Test262DateCoercionRead

set_option backward.match.sparseCases false
namespace JsProof.Test262.DateArgumentThrow
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (take word)
open EnumerateOwnFlag (endAssert)

abbrev lexAll := DateCoercion.lexAll

def body (t : Tokens) : Option Tokens := do
  let ⟨.word "new",false⟩::t ← take [.word "throw"] t | none
  take [.word "Test262Error",.lp,.rp,.semi,.rc] t

def getterTail (t : Tokens) : Option Tokens := do
  let t ← take [.comma,.word "Symbol",.dot,.word "toPrimitive",.comma,.lc,
    .word "get",.colon,.word "function",.lp,.rp,.lc] t
  take [.rc,.rp,.semi] (← body t)

def setup (x : String) (ts : Tokens) : Option (Site × Tokens) := do
  if let some t := take [.lc,.rc,.semi] ts then
    return (.method,← take [.semi] (← body (← DateCoercion.method x t)))
  let t ← take [.word "Object",.dot,.word "defineProperty",.lp,.lc,.rc] ts
  return (.getter,← getterTail t)

def assertion (x : String) (ts : Tokens) : Option Bool := do
  let (e,t) ← word (← take [.word "assert",.dot,.word "throws",.lp] ts)
  guard (e == "Test262Error" || e == "TypeError")
  let t ← DateCoercion.call x (← take [.comma,.word "function",.lp,.rp,.lc] t)
  let [] ← endAssert (← take [.semi,.rc] t) | none
  return e == "Test262Error"

def parse (ts : Tokens) : Option Program := do
  let (x,t) ← DateCoercion.binding DateCoercion.reserved ts
  let (site,t) ← setup x (← take [.eq] t)
  return ⟨site,← assertion x t⟩

end JsProof.Test262.DateArgumentThrow
