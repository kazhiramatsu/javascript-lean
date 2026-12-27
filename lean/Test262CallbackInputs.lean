import Test262CallbackBody

/-! Direct methods require an Array holder. The .call form independently
evaluates the holder and explicit receiver. Additional arguments are
parsed and executed in order even when their values are ignored. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 9000

namespace JsProof.Test262.CallbackScripts.Parser
open Objects

def base : Reader Term
  | .word id :: xs =>
    if variableName id || callbackName id then some (.name id,xs)
    else SearchEffects.Parser.term (.word id :: xs)
  | xs => SearchEffects.Parser.term xs

def input : Reader Input
  | .word id :: xs => do
    if variableName id || callbackName id then
      if let some (key,tail) := property xs then return (.basic (.read (.name id) key),tail)
      return (.basic (.basic (.name id)),xs)
    SearchEffects.Parser.input (.word id :: xs)
  | xs => SearchEffects.Parser.input xs

def method : String → Option ArrayCallback.Method
  | "every" => some .every
  | "some" => some .someOf
  | "forEach" => some .forEach
  | "find" => some .find
  | "findIndex" => some .findIndex
  | "findLast" => some .findLast
  | "findLastIndex" => some .findLastIndex
  | "map" => some .map
  | "filter" => some .filter
  | "reduce" => some .reduce
  | "reduceRight" => some .reduceRight
  | _ => none

private def suffixCall (holder : Input) (m : ArrayCallback.Method) : Reader Call
  | .lp :: xs => do
    let (items,rest) ← SearchScripts.Parser.args input xs.length xs
    return (⟨m,holder,none,items⟩,rest)
  | .dot :: .word "call" :: .lp :: xs => do
    let (receiver :: items,rest) ← SearchScripts.Parser.args input xs.length xs | none
    return (⟨m,holder,some receiver,items⟩,rest)
  | _ => none

private def owns : Reader Expr
  | .word id :: .dot :: .word "hasOwnProperty" :: .lp :: .decimal i :: .rp :: xs => do
    guard (variableName id && i ≤ 2^53)
    return (.hasOwn (.name id) (.key (Assign.indexKey i)),xs)
  | _ => none

def expr : Reader Expr
  | xs => do
    if let some pair := owns xs then return pair
    let (v,tail) ← input xs
    match tail with
    | .dot :: .word name :: rest => do
      let (c,after) ← suffixCall v (← method name) rest
      return (.call c,after)
    | _ => return (.input v,tail)

end JsProof.Test262.CallbackScripts.Parser
