import Test262IntlSpeedLex

/-!
The verifier function is parsed with the same helper as other
NumberFormat profiles. Distinguish the two ways of iterating and the
order of format versus formatToParts. Arrow parameters cannot be
followed by an intervening line terminator before the arrow.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSpeed
open Values Objects


open Intl.Sign (Site)
open Intl.Speed (UnitName)
open PromiseMethod (take)
namespace Read

def outer (second : String) : Words :=
  [.word "for",.lp,.word "const",.lb,.word "number",.comma,.word second,.rb,
    .word "of",.word "tests",.rp,.lc]

def inner : Words :=
  [.word "for",.lp,.word "const",.lb,.word "unitDisplay",.comma,.word "expected",.rb,
    .word "of",.word "Object",.dot,.word "entries",.lp,.word "expectedData",.rp,.rp,.lc]

def construct (u : UnitName) (ts : Tokens) : Option (Site × Tokens) := do
  let ⟨.str tag,_⟩::t ← take [.word "const",.word "nf",.eq,.word "new",.word "Intl",.dot,
    .word "NumberFormat",.lp] ts | none
  let l ← Intl.Sign.locale tag
  let t ← take [.comma,.lc,.word "style",.colon,lit "unit",.comma,.word "unit",.colon,lit u.label,
    .comma,.word "unitDisplay",.rc,.rp,.semi] t
  return (l,t)

def formatCall (parts : Bool) : Words :=
  [.word "nf",.dot,.word (if parts then "formatToParts" else "format"),.lp,.word "number",.rp]

def checkCall (parts : Bool) : Words :=
  (if parts then [.word "verifyFormatParts",.lp] else IntlSignParts.Read.same) ++
    formatCall parts ++ [.comma,.word "expected"]

def tail (parts : Bool) (ts : Tokens) : Option Site := do
  let (l,t) ← construct .speed (← take (outer "expectedData" ++ inner) ts)
  let [] ← take (checkCall parts ++ [.rp,.semi,.rc,.rc]) t | none
  guard (l = .en ∨ l = .de ∨ l = .ko)
  return l

def stringCase (ts : Tokens) : Option Program := do
  let (xs,t) ← rows IntlNumeral.Read.text ts
  return .string (← tail false t) xs

def partsCase (ts : Tokens) : Option Program := do
  let (xs,t) ← rows output (← take IntlSignParts.Read.helper ts)
  return .parts (← tail true t) xs

def arrow (f k : String) (ts : Tokens) : Option Tokens := do
  let ⟨.arrow,false⟩::t ← take (IntlSignParts.Read.same ++ [.word "result",.dot,.word f,
    .lp,.lp,.lc,.word k,.rc,.rp]) ts | none
  take [.word k] t

def meter (ts : Tokens) : Option Program := do
  let (xs,t) ← IntlNumeral.Read.rows number 6 (← take [.word "const",.word "numbers",.eq,.lb] ts)
  let t ← take [.semi,.word "const",.word "displays",.eq,.lb,lit "short",.comma,
    lit "narrow",.comma,lit "long"] t
  let (.en,t) ← construct .meter (← take [.rb,.semi,.word "for",.lp,.word "const",
    .word "unitDisplay",.word "of",.word "displays",.rp,.lc] (IntlNumeral.Read.comma t)) | none
  let t ← take ([.word "for",.lp,.word "const",.word "number",.word "of",.word "numbers",
    .rp,.lc,.word "const",.word "result",.eq] ++ formatCall true ++ [.semi]) t
  let t ← arrow "map" "value" t
  let t ← take ([.rp,.dot,.word "join",.lp,lit "",.rp,.comma] ++ formatCall false ++ [.rp,.semi]) t
  let t ← arrow "some" "type" t
  let [] ← take [.same,lit "unit",.rp,.comma,.word "true",.rp,.semi,.rc,.rc] t | none
  return .meter xs
end Read

def parse (ts : Tokens) := Read.stringCase ts <|> Read.partsCase ts <|> Read.meter ts
end JsProof.Test262.IntlSpeed
