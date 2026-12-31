import Test262FunctionMembershipRead

/-! Direct calls have up to two arguments. Omitted arguments are undefined. An arrow on the right must have no line terminator before its arrow token. -/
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

def item (ts : Tokens) : Option (Item × Tokens) := do
  match ts with
  | ⟨.word "Object",_⟩::t => return (.objectCtor,t)
  | ⟨.word "Function",_⟩::t => return (.functionCtor,t)
  | ⟨.word "Array",_⟩::t => return (.arrayCtor,t)
  | ⟨.word "undefined",_⟩::t => return (.missing,t)
  | ⟨.word "null",_⟩::t => return (.null,t)
  | _ =>
    if let some t := take [.lp,.lc,.rc,.rp] ts then return (.record,t)
    let t ← tight (← take [.lp,.rp] ts)
    return (.closure,← take [.arrow,.number 1] t)

def argumentsOf (ts : Tokens) : Option (Item × Item × Tokens) := do
  if let some t := take [.rp] ts then return (.missing,.missing,t)
  let (r,t) ← item ts
  if let some u := take [.rp] t then return (r,.missing,u)
  let (x,u) ← item (← take [.comma] t)
  match r,x with
  | .record,.record | .closure,.closure => none
  | _,_ => return (r,x,← take [.rp] u)

def directTest : Reader := fun ts => do
  let (r,x,t) ← argumentsOf (← take builtinCall (← take same ts))
  let (want,t) ← result t
  return (.directCall ⟨r,x,want⟩,t)

end JsProof.Test262.FunctionMembership
