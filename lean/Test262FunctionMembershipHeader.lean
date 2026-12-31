import Test262FunctionMembershipCalls

/-! Closed lexical bindings prevent shadowing of assert, Symbol or the constructors. A block-local obj may shadow the unused outer obj. -/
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

abbrev Reader := Tokens → Option (Test × Tokens)

def first : Reader := fun ts => do
  let (start,t) ← truth (← take [.word "let",.word "passed",.eq] ts)
  let (foo,t) ← truth (← take [.semi,.word "let",.word "obj",.eq,.lc,.word "foo",.colon] t)
  let t ← take [.rc,.semi,.word "let",.word "C",.eq,.word "function",.lp,.rp,.lc,.rc,.semi,
    .word "Object",.dot,.word "defineProperty",.lp,.word "C",.comma] t
  let t ← take (symPath ++ [.comma,.lc,.word "value",.colon,.word "function",.lp,
    .word "inst",.rp,.lc,.word "passed",.eq,.word "inst",.dot,.word "foo",.semi]) t
  let (b,t) ← returning t
  let (want,t) ← compare [.word "obj",.word "instanceof",.word "C"] (← take [.rc,.rp,.semi] t)
  let (seen,t) ← compare [.word "passed"] t
  return (.define ⟨start,foo,b,want,seen⟩,t)

def customBlock : Reader := fun ts => do
  let (b,t) ← methodBody (← take [.lc,.word "let",.word "obj",.eq,.lc] ts)
  let t := (take [.comma] t).getD t
  let t ← take [.rc,.semi,.word "let",.word "whatevs",.eq,.lc,.rc,.semi] t
  let (want,t) ← compare [.word "whatevs",.word "instanceof",.word "obj"] t
  return (.userHook b want,← take [.rc] t)

def newBlock : Reader := fun ts => do
  let t ← take [.lc,.word "function",.word "zzzz",.lp,.rp,.lc,.rc,.semi,.word "let",
    .word "xxxx",.eq,.word "new",.word "zzzz",.lp,.rp,.semi] ts
  let (a,t) ← compare [.word "xxxx",.word "instanceof",.word "zzzz"] t
  let (b,t) ← compare ([.word "zzzz"] ++ computed ++ [.lp,.word "xxxx",.rp]) t
  return (.construct a b,← take [.rc] t)

end JsProof.Test262.FunctionMembership
