import Test262SearchEffectsBodies

/-! Accessors are defined through Object.defineProperty. Inputs only use
one of value, get or set and an optional configurable literal. Restrictions
on the old descriptor are checked before updating the heap. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 9000

namespace JsProof.Test262.SearchEffects.Parser
open Objects

private def start : Reader (Term × Key)
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: xs => do
    let (base,.comma :: .text s :: .comma :: .lc :: tail) ← term xs | none
    guard (storage base && SearchScripts.protectedKey s)
    return ((base,.string s),tail)
  | _ => none

private def close : Reader (Option Bool)
  | .rc :: .rp :: .semi :: tail | .comma :: .rc :: .rp :: .semi :: tail =>
    some (none,tail)
  | .comma :: .word "configurable" :: .colon :: .word b :: .rc :: .rp :: .semi :: tail
  | .comma :: .word "configurable" :: .colon :: .word b :: .comma :: .rc :: .rp :: .semi :: tail => do
    guard (b = "true" ∨ b = "false")
    return (some (b == "true"),tail)
  | _ => none

private def returnedMethods : Reader Body
  | .word "return" :: xs => do
    let (entries,rest) ← methods xs
    match rest with
    | .rc :: tail | .semi :: .rc :: tail => return (.object entries,tail)
    | _ => none
  | _ => none

private def installs : Reader Body
  | xs => do
    let ((base,k),.word "get" :: .colon :: tail) ← start xs | none
    let (reader,rest) ← function tail
    let (config,more) ← close rest
    let (after,done) ← program more
    return (.install base k reader config after,done)

private def getter : Reader Body
  | .word "function" :: .lp :: .rp :: .lc :: xs => do
    if let some result := returnedMethods xs then return result
    if let some result := installs xs then return result
    let (p,rest) ← program xs
    return (.simple p,rest)
  | _ => none

private def member : Reader Member
  | .word "get" :: .colon :: xs => do
    let (b,tail) ← getter xs
    return (.getter b,tail)
  | .word "set" :: .colon :: .word "function" :: .lp :: .rp :: .lc :: .rc :: xs =>
    some (.setter,xs)
  | .word "value" :: .colon :: xs => do
    let (v,tail) ← term xs
    return (.data v,tail)
  | _ => none

def definition (xs : Tokens) : Option (Definition × Tokens) := do
  let ((base,k),rest) ← start xs
  let (d,more) ← member rest
  let (config,tail) ← close more
  return (⟨base,k,d,config⟩,tail)

end JsProof.Test262.SearchEffects.Parser
