import Test262DateInstantBrandRun

/-!
Support one immutable capture followed by a single symbol or saved
arguments binding. The only permitted call receiver reference is the
binding selected by that initialization or Date.prototype itself.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateInstantBrand
open TemporalLex
open DateInstantProperty (method)

abbrev lexAll := TemporalLex.lexAll

def receiver (symbol : Bool) : Reader Receiver
  | ⟨.big n,_⟩::t => some (.common (.scalar (.big (Int.ofNat n))),t)
  | ⟨.js (.word "function"),_⟩::t => do
    return (.function,← take [.lp,.rp,.lc,.rc] t)
  | ⟨.js (.word "Date"),_⟩::t => do
    return (.prototype,← take [.dot,.word "prototype"] t)
  | ts => do
    let (x,t) ← DateBrand.Read.receiver symbol ts
    return (.common x,t)

def calls : Bool → Nat → Tokens → Option (List Call)
  | _,_,[] => some []
  | _,0,_ => none
  | symbol,n+1,t => do
    let (err,t) ← word (← take [.word "assert",.dot,.word "throws",.lp] t)
    guard (err == "TypeError" || err == "RangeError")
    let t ← take [.comma,.word "function",.lp,.rp,.lc,.word method.key,
      .dot,.word "call",.lp] t
    let (x,t) ← receiver symbol t
    let rest ← calls symbol n (← endTest (← take [.rp,.semi,.rc] t))
    return ⟨x,err == "TypeError"⟩::rest

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "var",.word method.key,.eq,.word "Date",.dot,
    .word "prototype",.dot,.word method.key,.semi] ts
  let (symbol,t) ← DateBrand.Read.environment t
  let (expected,t) ← string (← take [.word "assert",.dot,.word "sameValue",.lp,
    .word "typeof",.word method.key,.comma] t)
  let tests ← calls symbol t.length (← endTest t)
  guard (!tests.isEmpty)
  return ⟨symbol,expected,tests⟩

end JsProof.Test262.DateInstantBrand
