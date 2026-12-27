import Test262FunctionOriginTerms

/-!
All behavioral statements and receiver expressions are consumed.
Only complete statements with explicit semicolon terminators are admitted.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.FunctionOrigin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open ProtoRealm.Read (take word name supplied)

def assertion (ts : Tokens) : Option (Command × Tokens) := do
  if let some t := take [.lp] ts then
    let fresh := take [.word "new"] t
    let (x,t) ← name (fresh.getD t)
    let t ← if fresh.isSome then take [.lp,.rp] t else some t
    let ((r,b),t) ← global (← take [.word "instanceof"] t)
    return (.instanceOf x fresh.isSome r b,← take [.rp,.semi] t)
  let t ← take [.dot,.word "sameValue",.lp] ts
  if let some tail := take [.word "Object",.dot,.word "getPrototypeOf",.lp] t then
    let (x,tail) ← name tail
    let own := take [.dot,.word "prototype"] tail
    let (rhs,tail) ← expected (← take [.rp,.comma] (own.getD tail))
    return (.parent x own.isSome rhs,← take [.rp,.semi] tail)
  let (x,t) ← name t
  let ⟨.number n,_⟩::rest ← take [.dot,.word "calls",.comma] t | none
  return (.counter x n,← take [.rp,.semi] rest)

def statement (ts : Tokens) : Option (Command × Tokens) := do
  if let some t := take [.word "var"] ts then
    let (x,t) ← name t
    if let some tail := take [.semi] t then return (.declare x .reserve,tail)
    let (r,t) ← recipe (← take [.eq] t)
    return (.declare x r,t)
  if let some t := take [.word "assert"] ts then return ← assertion t
  let (x,t) ← name ts
  if let some tail := take [.dot,.word "prototype",.eq] t then
    let (.literal v,tail) ← supplied tail | none
    return (.replace x v,← take [.semi] tail)
  if let some tail := take [.dot,.word "calls",.eq,.number 0,.semi] t then return (.begin x,tail)
  if let some tail := take [.dot,.word "next",.lp,.rp,.semi] t then return (.resume x,tail)
  let (f,t) ← name (← take [.eq] t)
  return (.invoke x f,← take [.lp,.rp,.semi] t)

def commands : Nat → Tokens → Option (List Command)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (c,t) ← statement ts
    return c :: (← commands n t)
end Read

def parse (ts : Tokens) : Option Program := do return ⟨← Read.commands 64 ts⟩
end JsProof.Test262.FunctionOrigin
