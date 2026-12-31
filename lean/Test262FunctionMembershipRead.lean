import Test262FunctionMembershipHeader

/-! The two for-of loops read the same unmodified binding. The absent and the callable custom method case are between them in source order. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionMembership
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight truth tag Picked ordinary hooks readAt)

def beginLoop := [Lexeme.word "for",.lp,.word "let",.word "nonCallable",.word "of",
  .word "nonCallables",.rp,.lc]

def loops : Reader := fun ts => do
  let (xs,t) ← elements 8 (← take [.word "const",.word "nonCallables",.eq,.lb] ts)
  let t ← take beginLoop (← finish t)
  let (a,t) ← compare [.word "nonCallable",.word "instanceof",.word "Function"] t
  let (b,t) ← compare [.word "nonCallable",.word "instanceof",.word "Object"] t
  let (error,t) ← throwsBlock (← take [.rc] t)
  let t ← take [.word "function",.word "foo",.lp,.rp,.lc,.rc,.semi,
    .word "let",.word "obj",.eq,.lc,.rc,.semi,.word "foo",.word "instanceof",.word "obj",
    .semi,.rc,.rp,.semi,.word "let",.word "o",.eq,.lc] t
  let (answer,t) ← methodBody t
  let (v,t) ← atom (← take same (← finish (← take [.rc] t)))
  let (want,t) ← result (← take [.word "instanceof",.word "o"] t)
  let (direct,t) ← compare (builtinCall ++ [.word "nonCallable",.comma,.word "Object",.rp])
    (← take beginLoop t)
  return (.primitives ⟨xs,a,b,direct,error,answer,v,want⟩,← take [.rc] t)

end JsProof.Test262.FunctionMembership
