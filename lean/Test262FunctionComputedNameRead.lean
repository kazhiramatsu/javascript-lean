import Test262FunctionComputedNameParse

/-! Both the object literal and the anonymous base class must have property definitions and nonempty tests. No trailing statements are ignored. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionComputedName
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionStorage (infoName)

open JsProof.Test262.Runtime (Tokens)

def parse (ts : Tokens) : Option Program := do
  let (obj,t) ← properties 24 (← take [.word "var",.word "obj",.eq,.lc] ts)
  let (a,t) ← checks 32 (← take [.semi] t)
  let (c,t) ← elements 24 (← take [.word "let",.word "dummy",.eq,.word "class",.lc] t)
  let (b,[]) ← checks 32 (← take [.semi,.word "let",.word "dum",.eq,
    .word "new",.word "dummy",.lp,.rp,.semi] t) | none
  guard (!obj.isEmpty && !c.isEmpty && !a.isEmpty && !b.isEmpty)
  return ⟨obj,a,c,b⟩

end JsProof.Test262.FunctionComputedName
