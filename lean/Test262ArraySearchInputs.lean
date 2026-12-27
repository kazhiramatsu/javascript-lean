import Test262ArraySearchTerm

/-! Elisions, trailing commas and distinct nested identities are retained.
A .call dispatch evaluates its method holder separately from the explicit
receiver. Every extra argument is read and evaluated before the search. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SearchScripts.Parser
open Objects Values

private def slots : Nat → Reader (List (Option Term))
  | _, .rb :: rest => some ([],rest)
  | n+1, .comma :: xs => do
    let (vs,tail) ← slots n xs
    return (none :: vs,tail)
  | n+1, xs => do
    let (item,tail) ← term xs
    match tail with
    | .rb :: rest => return ([some item],rest)
    | .comma :: rest => do
      let (items,after) ← slots n rest
      return (some item :: items,after)
    | _ => none
  | _,_ => none

def args {α : Type} (one : Reader α) : Nat → Reader (List α)
  | _, .rp :: xs => some ([],xs)
  | n+1, xs => do
    let (item,tail) ← one xs
    match tail with
    | .rp :: rest => return ([item],rest)
    | .comma :: rest => do
      let (items,after) ← args one n rest
      return (item :: items,after)
    | _ => none
  | _,_ => none

private def fields : Nat → Reader (List (Key × Term))
  | _, .rc :: xs => some ([],xs)
  | n+1, xs => do
    let (k,.colon :: rest) ← key xs | none
    let (v,tail) ← term rest
    match tail with
    | .rc :: after => return ([(k,v)],after)
    | .comma :: after => do
      let (pairs,more) ← fields n after
      return ((k,v) :: pairs,more)
    | _ => none
  | _,_ => none

def input : Reader Input
  | .lb :: xs => do
    let (items,rest) ← slots xs.length xs
    guard (items.length ≤ Arrays.maxLength)
    return (.array items,rest)
  | .lc :: xs => do
    let (items,rest) ← fields xs.length xs
    return (.record items,rest)
  | .word "new" :: .word "Array" :: .lp :: xs => do
    let (items,rest) ← args term xs.length xs
    return (.construct true items,rest)
  | .word "Array" :: .lp :: xs => do
    let (items,rest) ← args term xs.length xs
    return (.construct false items,rest)
  | xs => do
    let (v,rest) ← term xs
    match property rest with
    | none => return (.basic v,rest)
    | some (k,more) => return (.read v k,more)

def method : String → Option ArraySearch.Method
  | "indexOf" => some .indexOf
  | "lastIndexOf" => some .lastIndexOf
  | "includes" => some .includes
  | _ => none

def suffixCall (holder : Input) (m : ArraySearch.Method) : Reader Call
  | .lp :: xs => do
    let (items,rest) ← args input xs.length xs
    return (⟨m,holder,none,items⟩,rest)
  | .dot :: .word "call" :: .lp :: xs => do
    let (receiver :: items,rest) ← args input xs.length xs | none
    return (⟨m,holder,some receiver,items⟩,rest)
  | _ => none

def expr : Reader Expr
  | xs => do
    let (v,tail) ← input xs
    match tail with
    | .dot :: .word name :: rest => do
      let (c,after) ← suffixCall v (← method name) rest
      return (.search c,after)
    | _ => return (.input v,tail)

end JsProof.Test262.SearchScripts.Parser
