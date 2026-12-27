import Test262AccessorFormula

/-! Ordinary conditionals with nearest-if association, left-to-right
effects, and early returns share CallbackScripts.Body. A returned
conditional expression becomes a branch ending in the chosen return. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.AccessorScripts.Parser
open CallbackScripts

private def action : Reader Action
  | .word "delete" :: .word id :: xs => do
    guard (localName id)
    let (k,tail) ← property xs
    return (.remove id k,← CallbackScripts.Parser.endOp tail)
  | .word id :: .question :: xs
  | .word id :: .word "+=" :: .decimal 1 :: xs => do
    guard (localName id)
    return (.increment id,← CallbackScripts.Parser.endOp xs)
  | .word id :: .gt :: xs => do
    guard (localName id)
    let (v,tail) ← formula xs
    return (.assign id v,← CallbackScripts.Parser.endOp tail)
  | .word id :: xs => do
    guard (localName id)
    let (k,.gt :: more) ← property xs | none
    let (v,tail) ← formula more
    return (.write id k v,← CallbackScripts.Parser.endOp tail)
  | _ => none

private def terminal : Reader Body
  | .word "return" :: .semi :: tail => some (.finish .empty,tail)
  | .word "return" :: .rc :: tail => some (.finish .empty,.rc :: tail)
  | .word "return" :: xs => do
    let (e,more) ← formula xs
    if let .word "?" :: rest := more then
      let (yes,.colon :: after) ← formula rest | none
      let (no,tail) ← formula after
      return (.branch e (.finish (.value yes)) (.finish (.value no)),← CallbackScripts.Parser.endOp tail)
    return (.finish (.value e),← CallbackScripts.Parser.endOp more)
  | .word "throw" :: .word "new" :: .word name :: .lp :: .rp :: xs
  | .word "throw" :: .word "new" :: .word name :: .lp :: .text _ :: .rp :: xs => do
    return (.finish (.fail (← SearchEffects.Parser.errorKind name)),← CallbackScripts.Parser.endOp xs)
  | xs => do
    let (a,tail) ← action xs
    return (.actions [a],tail)

private def body : Nat → Bool → Reader Body
  | 0, _, _ => none
  | _+1, false, .rc :: tail => some (.actions [],tail)
  | fuel+1, false, xs => do
    let (first,tail) ← body fuel true xs
    if let .rc :: rest := tail then return (first,rest)
    let (more,rest) ← body fuel false tail
    return (.seq first more,rest)
  | fuel+1, true, .lc :: xs => body fuel false xs
  | fuel+1, true, .word "if" :: .lp :: xs => do
    let (cond,.rp :: tail) ← formula xs | none
    let (yes,after) ← body fuel true tail
    if let .word "else" :: rest := after then
      let (no,ending) ← body fuel true rest
      return (.branch cond yes no,ending)
    return (.branch cond yes (.actions []),after)
  | _+1, true, xs => terminal xs

private def parameter : Reader String
  | .word id :: xs => if localName id then some (id,xs) else none
  | _ => none

def callback : Reader Callback
  | .lp :: xs => do
    let (params,.lc :: rest) ← SearchScripts.Parser.args parameter xs.length xs | none
    guard params.Nodup
    let (code,tail) ← body (2*rest.length+1) false rest
    return (⟨params,code⟩,tail)
  | _ => none

end JsProof.Test262.AccessorScripts.Parser
