import Test262IntlLocaleConvertRealm
import ObjectIntlOptions
import Test262IntlDateFractionSyntax

/-!
Decode getter and method syntax separately. Every throw and return checks the following line boundary. Only the exact ordinary constructors, hint check and loop using assert.throws are admitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleConvert
open Values Objects


open IntlDateFraction (take immediate)
open Intl.Options (ascii)
abbrev Tokens := Runtime.Tokens
abbrev Words := List Runtime.Lexeme
abbrev lexAll := IntlDateFraction.lexAll
abbrev Program := List Trial

def declaration (n : String) : Words := [.word "function",.word n,.lp,.rp,.lc,.rc]
def symbolWords : Words := [.lb,.word "Symbol",.dot,.word "toPrimitive",.rb]

def raising (wrong : Bool) (ts : Tokens) : Option Tokens := do
  let name := if wrong then "WrongCustomError" else "CustomError"
  immediate [.word "new",.word name,.lp,.rp,.semi,.rc] (← take [.word "throw"] ts)

def ordinary (name : String) (getter : Bool) : Words :=
  (if getter then [.word "get"] else []) ++ [.word name,.lp,.rp,.lc]

def poisoned (isGetter : Bool) (ts : Tokens) : Option (Trial × Tokens) := do
  let tail ← raising true (← take [.comma] (← raising false ts) >>= take (ordinary "valueOf" true))
  return (if isGetter then .textGet else .textCall,tail)

def secondSlot (obj : Bool) (ts : Tokens) : Option (Trial × Tokens) := do
  let t ← take [.comma] ts
  let get := match t with | ⟨.word "get",_⟩::_ => true | _ => false
  let tail ← raising false (← take (ordinary "valueOf" get) t)
  return (if obj then (if get then .skipGet else .skipCall)
    else (if get then .missGet else .missCall),tail)

def trial (ts : Tokens) : Option (Trial × Tokens) := do
  match ts with
  | ⟨.word "get",_⟩::⟨.lb,_⟩::_ =>
    let t ← take ([.word "get"] ++ symbolWords ++ [.lp,.rp,.lc]) ts
    return (.exoticGet,← raising false t)
  | ⟨.lb,_⟩::_ =>
    let t ← take (symbolWords ++ [.lp,.word "hint",.rp,.lc,.word "assert",.dot,.word "sameValue",
      .lp,.word "hint",.comma,.str (ascii "string"),.rp,.semi]) ts
    return (.exoticCall,← raising false t)
  | ⟨.word "get",_⟩::_ => poisoned true (← take (ordinary "toString" true) ts)
  | ⟨.word "toString",_⟩::⟨.colon,_⟩::⟨.word "undefined",_⟩::t => secondSlot false t
  | _ =>
    let t ← take (ordinary "toString" false) ts
    match t with
    | ⟨.word "return",_⟩::u => secondSlot true (← immediate [.lc,.rc,.rc] u)
    | _ => poisoned false t

def read : Nat → IntlDateFraction.Reader Program
  | _,⟨.rb,_⟩::ts => some ([],ts)
  | k+1,⟨.lc,_⟩::ts => do
    let (x,t) ← trial ts
    let (rest,tail) ← read k (← take [.rc,.comma] t)
    return (x::rest,tail)
  | _,_ => none

def parse (ts : Tokens) : Option Program := do
  let t ← take (declaration "CustomError" ++ declaration "WrongCustomError" ++
    [.word "const",.word "errors",.eq,.lb]) ts
  let (xs,t) ← read 8 t
  let [] ← take [.semi,.word "for",.lp,.word "const",.word "input",.word "of",.word "errors",.rp,
    .lc,.word "assert",.dot,.word "throws",.lp,.word "CustomError",.comma,.word "function",
    .lp,.rp,.lc,.word "new",.word "Intl",.dot,.word "Locale",.lp,.word "input",.rp,.semi,.rc,
    .rp,.semi,.rc] t | none
  return xs

end JsProof.Test262.IntlLocaleConvert
