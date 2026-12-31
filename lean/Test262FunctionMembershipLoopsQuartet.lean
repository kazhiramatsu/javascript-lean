import Test262FunctionMembershipLoopsPair

/-! All four distinct bindings must appear in the array in the order of their literal initializers. -/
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

def groupBlock : Reader := fun ts => do
  let t ← take ([.lc] ++ empty "a" ++ empty "b" ++ empty "c" ++ empty "d" ++ empty "e") ts
  let t ← define [.word "a"] false true t
  let t ← define [.word "b"] false true t
  let t ← define [.word "c"] false true t
  let t ← define [.word "d"] false true t
  let (one,t) ← roundAt (← take [.word "let",.word "funcs",.eq,.lb,.word "a",.comma,
    .word "b",.comma,.word "c",.comma,.word "d",.rb,.semi] t)
  let (n,t) ← sparse t
  let (again,t) ← roundAt (← take [.lc] t)
  return (.group n one again,← take [.rc,.rc] t)

end JsProof.Test262.FunctionMembershipLoops
