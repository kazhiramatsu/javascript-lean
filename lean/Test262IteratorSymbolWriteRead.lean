import Test262IteratorSymbolWriteRun

/-! Reserve the global names used by the assignment and assertions
even if the local declaration comes later. A mutable global Symbol
is the sole ambient write. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorSymbolWrite
open BoundInvocation (scalar Input)
open PrototypeGuards (consume lines)
open JsProof.Test262.Runtime (Tokens)

def lexAll := IteratorMapped.lexAll

def ending : Input → Bool
  | [.rp,.semi] | [.comma,.str _,.rp,.semi] => true
  | _ => false

def decode (ts : Input) : Option Program := do
  let .word err :: t ← consume [.word "Symbol",.eq,.word "undefined",.semi,
    .word "assert",.dot,.word "throws",.lp] ts | none
  guard (err == "TypeError" || err == "RangeError")
  let t ← consume [.comma,.lp,.rp,.arrow,.word "Symbol",.dot,.word "iterator",.rp,.semi] t
  let (name,t) ← IteratorMapped.declaration t
  guard (!["assert","Symbol","TypeError","RangeError","undefined"].contains name)
  let (xs,t) ← IteratorEager.literal t
  let t ← consume [.semi,.word "assert",.dot,.word "sameValue",.lp,.word name] t
  let (mapper,t) ← IteratorMapped.mapper t
  let (expected,t) ← scalar
    (← consume [.dot,.word "next",.lp,.rp,.dot,.word "value",.comma] t)
  guard (ending t)
  return ⟨err == "TypeError",xs,mapper,expected⟩

def parse (ts : Tokens) : Option Program := do
  guard (lines ts && IteratorInputs.arrows ts)
  decode (ts.map Runtime.Token.lexeme)

end JsProof.Test262.IteratorSymbolWrite
