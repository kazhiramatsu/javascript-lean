import Test262FunctionLiteralClosureRead

/-! Read two calls of the same factory and the subsequent reads of the callback member via callg. Unary signs belong to their precise positions in the expression tree. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionLiteralClosure
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionReturn (Env Frame enter)
open Values (Number)
open FunctionHeritage (take tight startOf assertion)

def minus : Tokens → Bool × Tokens
  | ⟨.minus,_⟩::ts => (true,ts)
  | ts => (false,ts)

def callback (name : String) (ts : Tokens) : Option (Bool × Tokens) := do
  let t ← take [.word "var",.word name,.eq,.word "make",.lp,.word "function",
    .lp,.word "c",.rp,.lc] ts
  let (neg,t) := minus (← returning t)
  return (neg,← take [.word "c",.star,.word "z",.semi,.rc,.rp,.semi] t)

def callg (name : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let ⟨.number n,_⟩::t ← take [.word "callg",.lp,.word name,.comma] ts | none
  return (n,← take [.rp,.semi] t)

def callbacks (ts : Tokens) : Option Program := do
  let t ← take [.word "var",.word "actual",.semi,.word "var",.word "expect",.semi,
    .word "function",.word "make",.lp,.word "g",.rp,.lc,.word "var",.word "o",.eq,.lc,
    .word "f",.colon,.word "function",.lp,.word "a",.comma,.word "b",.rp,.lc] ts
  let t ← take [.word "a",.star,.word "b",.semi,.rc,.comma,.word "g",.colon,.word "g",.rc,.semi]
    (← returning t)
  let t ← take [.word "o",.semi,.rc,.word "var",.word "z",.eq] (← returning t)
  let (neg,⟨.number z,_⟩::t) := minus t | none
  let (x,t) ← callback "x" (← take [.semi] t)
  let (y,t) ← callback "y" t
  let t ← take [.word "function",.word "callg",.lp,.word "o",.comma,.word "c",.rp,.lc] t
  let t ← take [.word "o",.dot,.word "g",.lp,.word "c",.rp,.semi,.rc,.semi,
    .word "actual",.eq] (← returning t)
  let (left,t) ← callg "x" t
  let (other,t) := minus (← take [.word "expect",.eq] t)
  let (right,t) ← callg "y" t
  assertion t
  return .callback ⟨neg,z,x,y,left,right,other⟩

end JsProof.Test262.FunctionLiteralClosure
