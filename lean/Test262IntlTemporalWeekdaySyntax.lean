import Test262IntlTemporalLimitHeader
import ObjectIntlTemporalWeekdayValue

/-!
Two English option bags, the explicit civil bounds, and the original
array of weekday names. Keep all names and expected days as data in
the parsed program. Restrict the punctuation extensions to comparisons.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalWeekday
open Values (Text Number)
open Objects


open Intl.TemporalLimit (Calendar Shape)
open Intl.TemporalWeekday
open Intl.Options (ascii)
open IntlTemporalEra (Form)

open IntlDateFraction (take immediate)
open JsProof.Test262.Runtime (Lexeme)
open IntlTemporalLimit (operand name assign boundName)

abbrev Tokens := Runtime.Tokens
abbrev Words := List Lexeme
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def next : IntlLocaleCut.Step := fun line ch cs =>
  match ch,cs with
  | '>','='::rest => some (.symbol (.word ">="),rest)
  | '>','>'::_ | '<','<'::_ | '<','='::_ | '<','!'::_ => none
  | '>',rest => some (.symbol (.word ">"),rest)
  | '<',rest => some (.symbol (.word "<"),rest)
  | c,t => Runtime.Lex.read false line c t

def lexAll := IntlLocaleCut.lexAll next

structure Program where
  form : Form
  long : List Text
  short : List Text
  lowDay : Text
  highDay : Text
  deriving Repr, Lean.ToExpr

def string : Reader Text
  | ⟨.str x,_⟩::ts => some (x,ts)
  | _ => none

def words : Nat → Reader (List Text)
  | 0,t => some ([],t)
  | n+1,t => do
    let (a,t) ← string t
    let t ← if n = 0 then some t else take [.comma] t
    let (b,t) ← words n t
    return (a::b,t)

def array (short : Bool) (ts : Tokens) : Option (List Text × Tokens) := do
  let t ← assign (if short then "shortWeekdays" else "weekdays") ts
  let (xs,t) ← words 7 (← take [.lb] t)
  return (xs,← take [.rb,.semi] t)

def options (short : Bool) : List (String × String) :=
  [("weekday",if short then "short" else "long"),("year","numeric"),
    ("month",if short then "numeric" else "long"),("day","numeric")] ++
    (if short then [("hour","numeric"),("minute","numeric")] else []) ++ [("calendar","iso8601")]

def fields : List (String × String) → Tokens → Option Tokens
  | [],t => some t
  | (k,v)::more,t => do
    let t ← take [.word k,.colon,.str (ascii v)] t
    let t ← if more.isEmpty then some t else take [.comma] t
    fields more t

def formatter (short : Bool) (ts : Tokens) : Option Tokens := do
  let t ← assign (if short then "dtfDateTime" else "dtf") ts
  let t ← take [.word "new",.word "Intl",.dot,.word "DateTimeFormat",.lp,
    .str (ascii "en"),.comma,.lc] t
  take [.rc,.rp,.semi] (← fields (options short) t)

def bound (s : Shape) (h : Bool) (ts : Tokens) : Option Tokens := do
  take [.semi] (← operand s h false (← assign (name s h) ts))

def invocation (m : Form) (high : Bool) (key : String) (ts : Tokens) : Option Tokens := do
  let t ← bound .date high ts
  let t ← if m.range then bound .date true t else some t
  let t ← take [.word "dtf",.dot,.word m.method,.lp,.word (name .date high)] (← assign key t)
  let t ← if m.range then take [.comma,.word "maxDate"] t else some t
  take [.rp,.semi] t

end JsProof.Test262.IntlTemporalWeekday
