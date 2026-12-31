import Test262FunctionMembershipLoopsQuartet

/-! Consume one or more blocks in lexical order. Every token must be consumed and a block cannot be repeated. -/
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

def blocks : List Reader → Tokens → Option Program
  | [],[] => some []
  | [],_ => none
  | r::rs,ts =>
    match r ts with
    | none => blocks rs ts
    | some (s,t) => (s :: ·) <$> blocks rs t

def parse (ts : Tokens) : Option Program := do
  let t ← take ([.word "const",.word "OriginalHasInstance",.eq] ++
    FunctionMembership.intrinsic ++ [.semi]) ts
  let s::ss ← blocks [shortBlock,movingBlock,pairBlock,groupBlock] t | none
  return s::ss

end JsProof.Test262.FunctionMembershipLoops
