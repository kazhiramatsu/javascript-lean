import Test262IntlLocaleCut
import Test262IntlDateFractionSyntax
import ObjectIntlClockDigitsRows

/-!
The input table and the seven local civil fields remain independent of the
four display patterns. The table declaration uses ASI at a true line break.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlClockDigits
open Values (Text Number)
open Objects


open Intl.ClockDigits (Kind Form Row)
open Intl.Options (ascii)
open IntlDateFraction (take Reader)
open JsProof.Test262.Runtime (Lexeme)

abbrev Tokens := Runtime.Tokens
abbrev Program := Intl.ClockDigits.Program

def tail : Form → String
  | .plain => "NoFractional"
  | .fractional => "Fractional"
  | .two => "TwoDigit"
  | .seconds => "AllNumeric"

def note : Form → String
  | .plain => "without fractionalSecondDigits"
  | .fractional => "with fractionalSecondDigits"
  | .two => "all time units in 2-digit"
  | .seconds => "one numeric-styled unit"

def message (f) := "`${locale}: display " ++ note f ++ "`"

def next : IntlLocaleCut.Step := fun line c cs =>
  if c = '`' then
    IntlDateFraction.extra (message .plain) (c::cs) <|>
    IntlDateFraction.extra (message .fractional) (c::cs) <|>
    IntlDateFraction.extra (message .two) (c::cs) <|>
    IntlDateFraction.extra (message .seconds) (c::cs)
  else Runtime.Lex.read false line c cs

def lexAll := IntlLocaleCut.lexAll next

def number : Reader Int
  | ⟨.number n,_⟩::t => some (Int.ofNat n,t)
  | _ => none

def stamp (ts : Tokens) : Option (Dates.Parts × Tokens) := do
  let (y,t) ← number (← take [.word "const",.word "time",.eq,.word "new",.word "Date",.lp] ts)
  let (month,t) ← number (← take [.comma] t)
  let (d,t) ← number (← take [.comma] t)
  let (h,t) ← number (← take [.comma] t)
  let (m,t) ← number (← take [.comma] t)
  let (s,t) ← number (← take [.comma] t)
  let (ms,t) ← number (← take [.comma] t)
  return (⟨y,month,d,h,m,s,ms⟩,← take [.rp,.semi] t)

def text : Reader Text
  | ⟨.str val,_⟩::t => some (val,t)
  | _ => none

def rows : Nat → Reader (List Row)
  | _,⟨.rb,_⟩::t => some ([],t)
  | 0,_ => none
  | n+1,ts => do
    let (locale,t) ← text (← take [.lb] ts)
    let (a,t) ← text (← take [.comma] t)
    let (b,t) ← text (← take [.comma] t)
    let (c,t) ← text (← take [.comma] t)
    let (d,t) ← text (← take [.comma] t)
    let (rs,t) ← rows n (← take [.rb,.comma] t)
    return (⟨locale,a,b,c,d⟩::rs,t)
end JsProof.Test262.IntlClockDigits
