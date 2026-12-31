import Test262IntlTemporalStyleArguments
import Test262IntlDateFractionSyntax
import Test262IntlLocaleCut

/-!
Templates become tokens retaining both backticks and all interior
bytes. Only the exact side-effect-free expressions in the following
reader can consume them. No trivia stripping occurs inside a template.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalStyle
open Values (Text Number)
open Objects


open Intl.TemporalStyle
open Intl.DatePlain (Shape)
open Intl.Options (ascii)

open IntlDateFraction (take arrow)
open JsProof.Test262.Runtime (Lexeme)

abbrev Tokens := Runtime.Tokens
abbrev Words := List Lexeme
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def template : List Char → List Char → Option (Runtime.Lex.Part × List Char)
  | _,[] => none
  | acc,c::cs =>
    if c = '`' then some (.symbol (.word (String.ofList ((c::acc).reverse))),cs)
    else if c = '\\' || c.toNat < 32 || c.toNat > 126 then none
    else template (c::acc) cs

def next : IntlLocaleCut.Step := fun line ch cs =>
  match ch,cs with
  | '?','?'::_ | '?','.'::_ => none
  | '?',rest => some (.symbol (.word "?"),rest)
  | '`',rest => template ['`'] rest
  | c,t => Runtime.Lex.read false line c t

def lexAll := IntlLocaleCut.lexAll next

def key (time : Bool) := if time then "timeStyle" else "dateStyle"
def labelOf (time : Bool) := if time then "ensureTimeField" else "ensureDateField"

def fragment (time : Bool) := key time ++ "=${" ++ key time ++ "}"
def msg (s : String) := Lexeme.word ("`" ++ s ++ "`")
def dynamic (time : Bool) := msg (fragment time ++ ": ${field} ${verb} appear")

def fields (time : Bool) : List String :=
  if time then ["hour","minute","second","millisecond","microsecond","nanosecond"]
  else ["year","month","day"]

def styleList (time : Bool) :=
  take [.word "const",.word (key time ++ "s"),.eq,.lb,.str (ascii "full"),.comma,
    .str (ascii "long"),.comma,.str (ascii "medium"),.comma,.str (ascii "short"),.comma,
    .rb,.semi]

def header (ts : Tokens) : Option Tokens := do
  let t ← take [.word "const",.word "locale",.eq,.str (ascii "en-US"),.semi,.word "const",
    .word "timeZone",.eq,.str (ascii zone),.semi] ts
  styleList true (← styleList false t)

def candidate : String → Option Shape
  | "date" => some .date
  | "datetime" => some .dateTime
  | "monthday" => some .monthDay
  | "time" => some .time
  | "yearmonth" => some .yearMonth
  | _ => none

def literals : List TemporalConstruct.Literal → Tokens → Option Tokens
  | [],ts => some ts
  | x::xs,ts => do
    let t ← match x with
      | .integer (.ofNat n) => take [.number n] ts
      | .text s => take [.str s] ts
      | _ => none
    let t ← if xs.isEmpty then some t else take [.comma] t
    literals xs t

def start (ts : Tokens) : Option (Shape × Tokens) := do
  let ⟨.word "const",_⟩::⟨.word name,_⟩::t ← header ts | none
  let s ← candidate name
  guard (name = label s)
  let t ← take [.eq,.word "new",.word "Temporal",.dot,.word s.family.name,.lp] t
  return (s,← take [.rp,.semi] (← literals (args s) t))

end JsProof.Test262.IntlTemporalStyle
