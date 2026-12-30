import Test262IntlDateFractionSyntax
import ObjectIntlDateCalendar

/-!
Read both inputs and all assertions. Every factory call names the right bound string. Only the two explicit Plain families and a separate Instant mismatch are accepted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateCalendar
open Values Objects


open IntlDateFraction (Reader take arrow)
open Intl.Options (ascii)
open Intl.DateCalendar (japanese)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := IntlDateFraction.lexAll

def argument (name : String) (ts : Tokens) : Option (Text × Tokens) := do
  let ⟨.str value,_⟩::rest ← take [.word "const",.word name,.eq] ts | none
  return (value,← take [.semi] rest)

def fromValue (kind name : String) :=
  take [.word "Temporal",.dot,.word kind,.dot,.word "from",.lp,.word name,.rp]

def selected : Reader Bool
  | ⟨.word "formatRange",_⟩::ts => some (false,ts)
  | ⟨.word "formatRangeToParts",_⟩::ts => some (true,ts)
  | _ => none

def assertion (mismatch date : Bool) (ts : Tokens) : Option (Bool × Tokens) := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,
    .word (if mismatch then "TypeError" else "RangeError"),.comma,.lp,.rp] ts
  let (parts,t) ← selected (← take [.word "dtf",.dot] (← arrow t))
  let family := if date then "PlainDate" else "PlainDateTime"
  let t ← fromValue (if mismatch then "Instant" else family) "t1" (← take [.lp] t)
  let t ← fromValue family "t2" (← take [.comma] t)
  let t ← if mismatch then some t else take [.dot,.word "withCalendar",.lp,.str japanese,.rp] t
  return (parts,← take [.rp,.rp,.semi] t)

structure Program where
  first : Text
  second : Text
  parts : Bool
  mismatch : Bool
  deriving Lean.ToExpr,Repr

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "const",.word "dtf",.eq,.word "new",.word "Intl",.dot,
    .word "DateTimeFormat",.lp,.rp,.semi] ts
  let (x,t) ← argument "t1" t
  let (y,t) ← argument "t2" t
  match assertion true false t with
  | some (parts,[]) => return ⟨x,y,parts,true⟩
  | _ =>
    let (parts,t) ← assertion false false t
    let (other,[]) ← assertion false true t | none
    guard (parts = other)
    return ⟨x,y,parts,false⟩

end JsProof.Test262.IntlDateCalendar
