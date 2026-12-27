import Test262ErrorFamilyTerms

/-!
Full consumption, checked statement endings and all literal fields.
The grammar permits direct descendants only, with an empty class body.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ErrorFamily
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open GeneratorMeta.Read (take word finish label)

def statement (ts : Tokens) : Option (Command × Tokens) := do
  if let some t := take [.word "class"] ts then
    let (x,t) ← binding t
    let (n,t) ← word (← take [.word "extends"] t)
    return (.extend x (← Family.read n),← take [.lc,.rc] t)
  if let some t := take [.word "var"] ts then
    let (x,t) ← binding t
    let (arg,t) ← term 12 (← take [.eq] t)
    return (.declare x arg,← finish t)
  if let some t := take [.word "assert",.dot,.word "sameValue",.lp] ts then
    let (a,t) ← term 12 t
    let (b,t) ← term 12 (← take [.comma] t)
    return (.same a b,← finish (← label t))
  if let some t := take [.word "assert",.lp] ts then
    let (a,t) ← term 12 t
    return (.truth a,← finish (← label t))
  if let some t := take [.word "verifyProperty",.lp] ts then
    let (v,t) ← term 12 t
    let (k,t) ← string (← take [.comma] t)
    let (q,t) ← descriptor (← take [.comma] t)
    return (.verify v k q,← finish (← take [.rp] t))
  if let some (x,t) := binding ts then
    let (v,t) ← string (← take [.dot,.word "prototype",.dot,.word "message",.eq] t)
    return (.customize x v,← finish t)
  let (.make true x m,t) ← referenceTerm ts | none
  return (.invoke (.make true x m),← finish t)

def commands : Nat → Tokens → Option (List Command)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (c,rest) ← statement ts
    return c :: (← commands n rest)
end Read

def parse (ts : Tokens) : Option Program := do return ⟨← Read.commands 48 ts⟩
end JsProof.Test262.ErrorFamily
