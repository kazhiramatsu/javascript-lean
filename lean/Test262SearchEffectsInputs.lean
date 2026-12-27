import Test262SearchEffectsDefine

/-! The direct call grammar shares the original array literal, primitive,
argument and key readers. Hook objects are allowed both as arguments and
as the length or indexed data of a fresh object. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 9000

namespace JsProof.Test262.SearchEffects.Parser
open Objects

def item : Reader Item
  | .word "new" :: .word "Con" :: .lp :: .rp :: xs => some (.child,xs)
  | .word "function" :: .lp :: .rp :: .lc :: .rc :: xs => some (.function,xs)
  | xs => do
    if let some (entries,tail) := methods xs then return (.methods entries,tail)
    let (v,rest) ← term xs
    return (.term v,rest)

private def fields : Nat → Reader (List (Key × Item))
  | _, .rc :: xs => some ([],xs)
  | n+1, xs => do
    let (k,.colon :: rest) ← SearchScripts.Parser.key xs | none
    let (v,tail) ← item rest
    match tail with
    | .rc :: after => return ([(k,v)],after)
    | .comma :: after => do
      let (pairs,more) ← fields n after
      return ((k,v) :: pairs,more)
    | _ => none
  | _,_ => none

def input : Reader Input
  | .word "new" :: .word "Array" :: .lp :: xs
  | .word "Array" :: .lp :: xs => do
    let (items,rest) ← SearchScripts.Parser.args item xs.length xs
    return (.construct items,rest)
  | .lc :: xs => do
    if let some (entries,tail) := methods (.lc :: xs) then return (.item (.methods entries),tail)
    let (entries,tail) ← fields xs.length xs
    return (.record entries,tail)
  | xs => do
    if let some (v,tail) := SearchScripts.Parser.input xs then return (.basic v,tail)
    let (v,tail) ← item xs
    return (.item v,tail)

private def suffixCall (holder : Input) (m : ArraySearch.Method) : Reader Call
  | .lp :: xs => do
    let (items,rest) ← SearchScripts.Parser.args input xs.length xs
    return (⟨m,holder,none,items⟩,rest)
  | .dot :: .word "call" :: .lp :: xs => do
    let (receiver :: items,rest) ← SearchScripts.Parser.args input xs.length xs | none
    return (⟨m,holder,some receiver,items⟩,rest)
  | _ => none

def expr : Reader Expr
  | xs => do
    let (v,tail) ← input xs
    match tail with
    | .dot :: .word name :: rest => do
      let (c,after) ← suffixCall v (← SearchScripts.Parser.method name) rest
      return (.search c,after)
    | _ => return (.input v,tail)

end JsProof.Test262.SearchEffects.Parser
