import Test262IntlDayPeriodCollect
import ObjectIntlSubsecondParts

/-!
Read complete seven-argument date constructors and the option
bags shared by all four methods. Keep omitted and undefined distinct
and bind the two rejected constructors including the arrow boundary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSubsecond
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open Intl.Subsecond
open PromiseMethod (take Reader)
open Intl.Options (ascii)

abbrev Tokens := Runtime.Tokens
abbrev Words := List Lexeme
open IntlDayPeriod (str)

def stamp (name : String) (ts : Tokens) : Option (Stamp × Tokens) := do
  let ts ← take [.word "const",.word name,.eq,.word "new",.word "Date",.lp,
    .number 2019,.comma,.number 7,.comma,.number 10,.comma,.number 1,.comma] ts
  let ⟨.number m,_⟩::⟨.comma,_⟩::⟨.number s,_⟩::⟨.comma,_⟩::⟨.number x,_⟩::ts := ts | none
  let ts ← take [.rp,.semi] ts
  return (⟨m,s,x⟩,ts)

def create (value : Option Lexeme) : Words :=
  [.word "new",.word "Intl",.dot,.word "DateTimeFormat",.lp,str "en",.comma,.lc,
    .word "minute",.colon,str "numeric",.comma,.word "second",.colon,str "numeric"] ++
  (match value with
  | none => []
  | some d => [.comma,.word "fractionalSecondDigits",.colon,d]) ++ [.rc,.rp,.semi]

def statement (initial : Bool) (s : Setting) :=
  (if initial then [Lexeme.word "let"] else []) ++ [.word "dtf",.eq] ++
  create (match s with
    | .omitted => none
    | .undef => some (.word "undefined")
    | _ => s.digits.map .number)

def thrown (n : Nat) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma,.lp,.rp] ts
  let t ← IntlDateFraction.arrow t
  let t ← take ([.lc] ++ create (some (.number n)) ++ [.rc,.comma]) t
  let msg := "fractionalSecondDigits " ++ toString n ++ " should throw RangeError for out of range"
  take [str msg,.rp,.semi] t

def rejectBoth (ts : Tokens) : Option Tokens := do thrown 4 (← thrown 0 ts)

def message (parts : Bool) (s : Setting) : Lexeme :=
  match s.digits with
  | none => str ("no fractionalSecondDigits" ++ if parts then " round down" else "")
  | some n => str (toString n ++ " fractionalSecondDigits round down")

def settings (extra : Bool) : List Setting :=
  (if extra then [.omitted] else []) ++ [.undef,.one,.two,.three]
end JsProof.Test262.IntlSubsecond
