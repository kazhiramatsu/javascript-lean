import ObjectIntlZoneClockTable
import Test262IntlLocaleCut
import Test262IntlDateFractionSyntax

/-!
Read each time zone and its corresponding expected fields independently.
The only substitutions allowed in assertion messages name the callback
arguments. Do not silently insert ASI boundaries into a chain.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlZoneClock
open Values (Text Number)
open Objects


open Intl.Options (ascii)
open Intl.ZoneClock (Row Check)
open JsProof.Test262.Runtime (Lexeme)
open IntlDateFraction (take arrow Reader)

abbrev Tokens := Runtime.Tokens

def same := "`${offsetZone} vs. ${gmtZone}:`"
def part (name : String) := "`" ++ name ++ " in ${timeZone} time zone:`"

def next : IntlLocaleCut.Step := fun line c cs =>
  if c = '`' then
    IntlDateFraction.extra same (c::cs) <|>
    IntlDateFraction.extra (part "hour") (c::cs) <|>
    IntlDateFraction.extra (part "minute") (c::cs)
  else Runtime.Lex.read false line c cs

def lexAll := IntlLocaleCut.lexAll next

def text : Reader Text
  | ⟨.str s,_⟩::t => some (s,t)
  | _ => none

def rows (parts : Bool) : Nat → Nat → Reader (List Row)
  | _,_,⟨.rc,_⟩::t => some ([],t)
  | 0,_,_ => none
  | budget+1,i,ts => do
    let (z,t) ← text ts
    let t ← take [.colon] t
    let (expected,t) ← if parts then do
        let (h,t) ← text (← take [.lc,.word "hour",.colon] t)
        let (m,t) ← text (← take [.comma,.word "minute",.colon] t)
        pure (Check.parts i h m,← take [.rc] t)
      else do
        let (s,t) ← text t
        pure (Check.same s,t)
    let (tail,rest) ← rows parts budget (i+1) (← take [.comma] t)
    return (⟨z,expected⟩::tail,rest)

def date (ts : Tokens) : Option (Text × Tokens) := do
  let (s,t) ← text (← take [.word "let",.word "date",.eq,.word "new",.word "Date",.lp] ts)
  return (s,← take [.rp,.semi] t)

def entries (table left right : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "Object",.dot,.word "entries",.lp,.word table,.rp,.dot,.word "forEach",
    .lp,.lp,.lb,.word left,.comma,.word right,.rb,.rp] ts
  take [.lc] (← arrow t)

def filter (name : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "let",.word name,.eq,.word "res",.dot,.word "filter",.lp,.lp,.word "t",.rp] ts
  let t ← take [.word "t",.dot,.word "type",.same,.str (ascii name),.rp,.lb,.number 0,.rb,.dot,
    .word "value"] (← arrow t)
  match t with
  | ⟨.semi,_⟩::t => return t
  | ⟨_,true⟩::_ => return t
  | _ => none

def claim (name : String) : List Lexeme :=
  [.word "assert",.dot,.word "sameValue",.lp,.word name,.comma,.word "expected",.dot,.word name,
    .comma,.word (part name),.rp,.semi]

def format (formatter key : String) : List Lexeme :=
  [.word "let",.word formatter,.eq,.word "new",.word "Intl",.dot,.word "DateTimeFormat",.lp,
    .str (ascii "en"),.comma,.lc,.word "timeZone",.colon,.word key,.comma,.word "dateStyle",.colon,
    .str (ascii "short"),.comma,.word "timeStyle",.colon,.str (ascii "short"),.rc,.rp,.semi]
end JsProof.Test262.IntlZoneClock
