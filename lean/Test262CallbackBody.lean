import Test262CallbackFormula

/-! A body may update existing locals and reachable numeric properties.
Repeated formals are rejected in both Script modes. The restricted
return, throw and postfix token boundaries were checked by the lexer. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 9000

namespace JsProof.Test262.CallbackScripts.Parser

def parameter : Reader String
  | .word id :: xs => if formalName id then some (id,xs) else none
  | _ => none

def endOp : Tokens → Option Tokens
  | .semi :: xs => some xs
  | .rc :: xs => some (.rc :: xs)
  | _ => none

def action : Reader Action
  | .word "delete" :: .word id :: xs => do
    guard (readableName id)
    let (k,rest) ← property xs
    return (.remove id k,← endOp rest)
  | .word id :: .question :: xs => do
    guard (variableName id)
    return (.increment id,← endOp xs)
  | .word id :: .gt :: xs => do
    guard (variableName id)
    let (v,tail) ← formula xs
    return (.assign id v,← endOp tail)
  | .word id :: xs => do
    guard (readableName id)
    let (k,.gt :: rest) ← property xs | none
    let (v,tail) ← formula rest
    return (.write id k v,← endOp tail)
  | _ => none

private def finish : Reader Return
  | .rc :: xs | .word "return" :: .semi :: .rc :: xs => some (.empty,xs)
  | .word "return" :: xs => do
    let (result,tail) ← formula xs
    let .rc :: rest ← endOp tail | none
    return (.value result,rest)
  | .word "throw" :: .word "new" :: .word ctor :: .lp :: .rp :: xs
  | .word "throw" :: .word "new" :: .word ctor :: .lp :: .text _ :: .rp :: xs => do
    let .rc :: rest ← endOp xs | none
    return (.fail (← SearchEffects.Parser.errorKind ctor),rest)
  | _ => none

private def body (params : List String) (rev : List Action) : Nat → Reader Callback
  | 0, _ => none
  | fuel+1, xs => do
    if let some (result,tail) := finish xs then return (⟨params,.seq (.actions rev.reverse) (.finish result)⟩,tail)
    let (effect,tail) ← action xs
    body params (effect :: rev) fuel tail

def callback : Reader Callback
  | .lp :: xs => do
    let (params,.lc :: rest) ← SearchScripts.Parser.args parameter xs.length xs | none
    guard params.Nodup
    body params [] rest.length rest
  | _ => none

end JsProof.Test262.CallbackScripts.Parser
