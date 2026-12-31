import Test262FunctionMembershipLoopsSetup

/-! The comparison operands and both expected counters come from the source. Bare increments retain the postfix line restriction. -/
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

def conditional (ts : Tokens) : Option (Nat × Tokens) := do
  let (n,t) ← numberAt [.word "if",.lp,.word "i",.word "=="] ts
  return (n,← take [.rp] t)

def increase (s : String) (ts : Tokens) : Option Tokens := do
  let t ← tight (← take [.lc,.word s] ts)
  take [.increment,.semi,.rc] t

def tally (s : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let (n,t) ← numberAt [.word s,.comma] (← take FunctionMembership.same ts)
  return (n,← take [.rp,.semi] t)

def movingBlock : Reader := fun ts => do
  let t ← take [.lc,.word "function",.word "a",.lp,.rp,.lc,.word "function",
    .word "b",.lp,.rp,.lc,.rc,.semi,.word "b",.dot,.word "__proto__",.eq,
    .word "a",.dot,.word "prototype",.semi,.word "return"] ts
  let t ← take [.word "b",.semi,.rc,.semi,.word "let",.word "c",.eq,.word "new",
    .word "a",.lp,.rp,.semi] (← tight t)
  let (n,t) ← counter (← take (init "t" ++ init "f" ++ init "e") t)
  let (a,t) ← conditional (← take [.lc] t)
  let (b,t) ← conditional (← define [.word "a",.dot,.word "prototype"] true true t)
  let t ← take [.word "Object",.dot,.word "setPrototypeOf",.lp,.word "c",.comma,
    .word "Function",.dot,.word "prototype",.rp,.semi,.word "if",.lp,.number 1,
    .word "instanceof",.word "c",.rp] t
  let t ← increase "f" (← take [.word "else"] (← increase "t" t))
  let (yes,t) ← tally "t" (← take [.rc] t)
  let (no,t) ← tally "f" t
  return (.moving n a b yes no,← take [.rc] t)

end JsProof.Test262.FunctionMembershipLoops
