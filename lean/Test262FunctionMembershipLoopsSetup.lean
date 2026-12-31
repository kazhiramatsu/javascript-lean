import Test262FunctionMembershipLoopsTokens

/-! Only constant arrows are admitted. A line terminator before the arrow or after return cannot be silently consumed. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionMembershipLoops
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight truth tag Picked ordinary hooks readAt)
open FunctionMembership (callable localFn overrideFn method own fn plainObj Defined installed)
open Values (Number)

def define (base : List Lexeme) (writable answer : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "Object",.dot,.word "defineProperty",.lp] ts
  let t ← take (base ++ [.comma] ++ FunctionMembership.symPath ++ [.comma,.lc]) t
  let t ← if writable then take [.word "writable",.colon,.word "true",.comma] t else some t
  let t ← tight (← take [.word "value",.colon,.lp,.rp] t)
  take [.arrow,.word (if answer then "true" else "false"),.rc,.rp,.semi] t

def init (s : String) : List Lexeme := [.word "let",.word s,.eq,.number 0,.semi]

def shortBlock : Reader := fun ts => do
  let t ← take [.lc,.word "function",.word "Test",.lp,.rp,.lc,.word "this",.dot,
    .word "x",.eq,.number 1,.semi,.rc] ts
  let t ← define [.word "Test"] true false t
  let t ← tight (← take [.word "function",.word "x",.lp,.word "t",.rp,.lc,.word "return"] t)
  let t ← take [.word "t",.word "instanceof",.word "Test",.semi,.rc,
    .word "function",.word "y",.lp,.rp,.lc,.word "let",.word "t",.eq,
    .word "new",.word "Test",.semi,.word "let",.word "b",.eq,.word "true",.semi] t
  let (n,t) ← counter t
  let t ← tight (← take [.lc,.word "b",.eq,.word "b",.both,.word "x",.lp,.word "t",
    .rp,.semi,.rc,.word "return"] t)
  let t ← take [.word "b",.semi,.rc,.word "function",.word "z",.lp,.rp,.lc] t
  let (m,t) ← counter (← take (init "f" ++ init "t") t)
  let (want,t) ← FunctionMembership.compare [.word "y",.lp,.rp] t
  return (.short n m want,← take [.rc,.word "z",.lp,.rp,.semi,.rc] t)

end JsProof.Test262.FunctionMembershipLoops
