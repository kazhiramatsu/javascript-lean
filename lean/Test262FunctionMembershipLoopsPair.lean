import Test262FunctionMembershipLoopsMove

/-! Array(n) has one numeric argument and an unused loop binding. The dense-array case uses its own declared binding instead. -/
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

def empty (s : String) := [Lexeme.word "function",.word s,.lp,.rp,.lc,.rc,.semi]

def sparse (ts : Tokens) : Option (Nat × Tokens) := do
  let (n,t) ← numberAt [.word "for",.lp,.word "let",.word "_",.word "of",.word "Array",.lp] ts
  return (n,← take [.rp,.rp] t)

def paired := FunctionMembership.compare [.word "b",.word "instanceof",.word "a"]

def pairBlock : Reader := fun ts => do
  let t ← take ([.lc] ++ empty "a" ++ empty "b") ts
  let (one,t) ← paired (← define [.word "a"] true true t)
  let (n,t) ← sparse t
  let (again,t) ← paired t
  return (.pair n one again,← take [.rc] t)

def roundAt (ts : Tokens) : Option (Bool × Tokens) := do
  let t ← take [.word "for",.lp,.word "let",.word "f",.word "of",.word "funcs",.rp] ts
  FunctionMembership.compare [.word "e",.word "instanceof",.word "f"] t

end JsProof.Test262.FunctionMembershipLoops
