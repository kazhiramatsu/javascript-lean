import ObjectIntlTemporalArabicDigits
import Test262IntlTemporalLimitHeader

/-!
The Arabic-Indic Script starts at the upper endpoint. Keep the three
literal queries and require their receiver, order and full messages.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalArabic
open Values (Text Number)
open Objects


open Intl.TemporalArabic
open Intl.Options (ascii)
open Intl.TemporalWall (included)

open IntlDateFraction (take)
open IntlTemporalLimit (operand assign name)
open JsProof.Test262.Runtime (Lexeme)

abbrev Tokens := Runtime.Tokens

def next : IntlLocaleCut.Step := fun line c cs => Runtime.Lex.read false line c cs
def lexAll := IntlLocaleCut.lexAll next

structure Program where
  highDay : Text
  highMonth : Text
  lowDay : Text
  deriving Repr, Lean.ToExpr

def fields : List (String × String) :=
  [("year","numeric"),("month","numeric"),("day","numeric"),("calendar","iso8601")]

def pairs : List (String × String) → Tokens → Option Tokens
  | [],ts => some ts
  | (k,v)::rest,ts => do
    let t ← take [.word k,.colon,.str (ascii v)] ts
    let t ← if rest.isEmpty then some t else take [.comma] t
    pairs rest t

def header (ts : Tokens) : Option Tokens := do
  let t ← take [.word "new",.word "Intl",.dot,.word "DateTimeFormat",.lp,.str (ascii "ar-EG"),
    .comma,.lc] (← assign "dtf" ts)
  take [.rc,.rp,.semi] (← pairs fields t)

def key (high : Bool) := if high then "result" else "minResult"

def call (high : Bool) (ts : Tokens) : Option Tokens := do
  let t ← operand .date high false (← assign (name .date high) ts)
  let t ← assign (key high) (← take [.semi] t)
  take [.word "dtf",.dot,.word "format",.lp,.word (name .date high),.rp,.semi] t

def check (high : Bool) (message : String) (ts : Tokens) : Option (Text × Tokens) := do
  let ⟨.str x,_⟩::t ← take [.word "assert",.lp,.word (key high),.dot,
    .word "includes",.lp] ts | none
  let t ← take [.rp,.comma,.str (ascii (message ++ ", got: ")),.plus,.word (key high),.rp,.semi] t
  return (x,t)

def parse (ts : Tokens) : Option Program := do
  let t ← call true (← header ts)
  let (a,t) ← check true "max date should include day 13 in Arabic-Indic digits" t
  let (b,t) ← check true "max date should include month 9 in Arabic-Indic digit" t
  let (c,[]) ← check false "min date should include day 19 in Arabic-Indic digits"
    (← call false t) | none
  return ⟨a,b,c⟩

def verify (p : Program) :=
  decide (p.highDay = day true ∧ p.highMonth = month true ∧ p.lowDay = day false)

end JsProof.Test262.IntlTemporalArabic
