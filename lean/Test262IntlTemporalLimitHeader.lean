import Test262IntlTemporalLimitArguments
import ObjectIntlTemporalLimitLookup
import Test262IntlDateFractionSyntax
import Test262IntlLocaleCut

/-!
Read the loop, calendar shorthand, constructor argument positions and
the optional implicit source parameter. Preserve sign tokens, restricted
productions and the requirement for a complete Script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalLimit
open Values (Text Number)
open Objects


open Intl.TemporalLimit
open Intl.Options (ascii)
open IntlTemporalEra (Form)

open IntlDateFraction (take immediate arrow)
open JsProof.Test262.Runtime (Lexeme)

abbrev Tokens := Runtime.Tokens
abbrev Words := List Lexeme
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def next : IntlLocaleCut.Step := fun line ch cs =>
  match ch,cs with
  | '|','|'::'='::_ => none
  | '|','|'::rest => some (.symbol (.word "||"),rest)
  | c,t => Runtime.Lex.read false line c t

def lexAll := IntlLocaleCut.lexAll next

def helper (pair : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "findPart",.lp,.word "parts",.comma,
    .word "expectedType"] ts
  let t ← if pair then take [.comma,.word "expectedSource"] t else some t
  let t ← take [.rp,.lc,.word "return"] t
  let t ← immediate [.word "parts",.dot,.word "find",.lp,.lp,.lc,.word "type"] t
  let t ← if pair then take [.comma,.word "source"] t else some t
  let t ← arrow (← take [.rc,.rp] t)
  let t ← take [.word "type",.same,.word "expectedType"] t
  let t ← if pair then take [.both,.word "source",.same,.word "expectedSource"] t else some t
  take [.rp,.dot,.word "value",.semi,.rc] t

def loop := take [.word "var",.word "calendars",.eq,.lb,.str Calendar.iso.id,.comma,
  .str Calendar.gregorian.id,.rb,.semi,.word "for",.lp,.word "var",.word "calendar",
  .word "of",.word "calendars",.rp,.lc,.word "var",.word "dtf",.eq,.word "new",.word "Intl",
  .dot,.word "DateTimeFormat",.lp,.str (ascii "en"),.comma,.lc,.word "calendar",.rc,.rp,.semi]

def sign (z : Int) : Words :=
  if z < 0 then [.minus,.number z.natAbs] else [.number z.natAbs]

def numbersIn : List Int → Tokens → Option Tokens
  | [],t => some t
  | n::xs,t => do
    let t ← take (sign n) t
    let t ← if xs.isEmpty then some t else take [.comma] t
    numbersIn xs t

def operand (s : Shape) (high explicit : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "new",.word "Temporal",.dot,.word s.family.name,.lp] ts
  let t ← numbersIn (numbers s high) t
  let t ← if explicit then take [.comma,.word "calendar"] t else some t
  take [.rp] t

def boundName (high : Bool) := if high then "max" else "min"

def name (s : Shape) (high : Bool) := boundName high ++ s.id

def target (s : Shape) (parts : Bool) :=
  (match s with
    | .date => "date"
    | .dateTime => "dateTime"
    | .yearMonth => "yearMonth") ++ (if parts then "Parts" else "Result")

def operandName (m : Form) (s : Shape) (high : Bool) :=
  if m.range then target s m.parts else name s high

def assign (key : String) := take [.word "var",.word key,.eq]

def setup (s : Shape) (high : Bool) (ts : Tokens) : Option Tokens := do
  take [.semi] (← operand s high true (← assign (name s high) ts))

def single (m : Form) (s : Shape) (high : Bool) (ts : Tokens) : Option Tokens := do
  let t ← assign (name s high) ts
  let t ← take [.word "dtf",.dot,.word m.method,.lp] t
  take [.rp,.semi] (← operand s high true t)

def pairCall (m : Form) (s : Shape) (ts : Tokens) : Option Tokens := do
  let t ← setup s true (← setup s false ts)
  let t ← assign (target s m.parts) t
  take [.word "dtf",.dot,.word m.method,.lp,.word (name s false),.comma,
    .word (name s true),.rp,.semi] t

end JsProof.Test262.IntlTemporalLimit
