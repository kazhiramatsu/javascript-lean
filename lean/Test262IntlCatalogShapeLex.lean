import Test262IntlCatalogEntryRead

/-!
Only the two complete flag-free regular expressions in the
shape checks are allowed. Comments still go through the common
script lexer, and neither marker can be forged by an identifier.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCatalogShape
open Values Objects


open IntlNumeral.Read (Raw sourceToken template Words)
open PromiseMethod (take)
abbrev Tokens := Runtime.Tokens
abbrev Group := Intl.Catalogue.Kind
abbrev Program := Group

namespace Read

def after : Raw → Raw → Option Raw
  | [],ts => some ts
  | x::xs,y::ys => if x = y then after xs ys else none
  | _::_,[] => none

def special (line : Bool) (c : Char) (cs : Raw) :
    Option (Runtime.Lex.Part × Raw) := do
  if c = '/' then
    if let some t := after (bytes "^[a-z0-9]{3,8}(-[a-z0-9]{3,8})*$/") cs then
      return (.symbol (.word "#type"),t)
    if let some t := after (bytes "^[A-Z]{3}$/") cs then
      return (.symbol (.word "#code"),t)
  sourceToken line c cs

def scan : Nat → Bool → Raw → Option Tokens
  | _,_,[] => some []
  | 0,_,_::_ => none
  | n+1,line,c::cs => do
    let (p,t) ← special line c cs
    return p.emit line (← scan n p.after t)

def other : Group → String
  | .calendars => "otherCalendars"
  | .collations => "otherCollations"
  | .currencies => "otherCurrencies"
  | .numerals => "otherNumberingSystems"
  | .units => "otherUnits"
  | .zones => "otherTimeZones"

def assertion (initial : Words) (ts : Tokens) : Option Tokens := do
  let t ← take ([.word "assert"] ++ initial) ts
  let ⟨.comma,_⟩::⟨.str _,_⟩::t := t | none
  take [.rp,.semi] t

def arrays (k : Group) (ts : Tokens) : Option Tokens := do
  let list := Runtime.Lexeme.word k.array
  let second := Runtime.Lexeme.word (other k)
  let t ← assertion [.lp,.word "Array",.dot,.word "isArray",.lp,list,.rp] ts
  let t ← assertion [.dot,.word "sameValue",.lp,.word "Object",.dot,.word "getPrototypeOf",
    .lp,list,.rp,.comma,.word "Array",.dot,.word "prototype"] t
  let t ← take [.word "const",second,.eq,.word "Intl",.dot,.word "supportedValuesOf",
    .lp,.str (Intl.Options.ascii k.name),.rp,.semi] t
  let t ← assertion [.dot,.word "notSameValue",.lp,second,.comma,list] t
  let t ← assertion [.dot,.word "compareArray",.lp,list,.comma,second,.dot,.word "sort",.lp,.rp] t
  assertion [.dot,.word "sameValue",.lp,.word "new",.word "Set",.lp,list,.rp,.dot,.word "size",
    .comma,list,.dot,.word "length"] t

end Read

def lexAll (body : String) : Result Tokens :=
  match Read.scan (body.utf8ByteSize+1) false (bytes body) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported supportedValuesOf shape token"
end JsProof.Test262.IntlCatalogShape
