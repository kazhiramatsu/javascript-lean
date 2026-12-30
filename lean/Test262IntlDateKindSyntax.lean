import Test262TemporalConstruct
import ObjectIntlDateKindRange
import ObjectIntlOptions

/-!
The two source programs have distinct constructor orders. Keep every original argument, exact method name and locale. The range-to-parts matrix has the same diagnostic prefix as the range matrix.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateKind
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open Temporal (Family)
open TemporalConstruct (Input)
open Intl.Options (ascii)

abbrev Tokens := TemporalLex.Tokens

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,'!'::'='::'='::cs => return ⟨.js (.word "#ne"),line⟩::(← scan n false cs)
  | n+1,line,'<'::cs => return ⟨.js (.word "#lt"),line⟩::(← scan n false cs)
  | n+1,line,c::cs => do
    if let some (v,t) := AsyncMeta.decimalBig c cs then
      return ⟨.big v,line⟩::(← scan n false t)
    let (p,t) ← Runtime.Lex.read false line c cs
    match p with
    | .space next => scan n next t
    | .symbol token => return ⟨.js token,line⟩::(← scan n false t)

def lexAll (s : String) : Result Tokens :=
  if s.utf8ByteSize > 8192 then reject "syntax" "large date range program" else
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | none => reject "syntax" "unsupported date range token"
  | some t => .ok t

def method (parts : Bool) := if parts then "formatRangeToParts" else "formatRange"

inductive Scenario where
  | grid (epochMilliseconds : Nat)
  | count
  deriving Repr, Lean.ToExpr

def Scenario.order : Scenario → List Family
  | .grid _ => [.instant,.date,.dateTime,.monthDay,.time,.yearMonth,.zonedDateTime]
  | .count => [.date,.dateTime,.time,.yearMonth,.monthDay,.zonedDateTime,.instant]

def Scenario.fields : Scenario → Bool
  | .grid _ => true
  | .count => false

def label : Family → String
  | .date => "plaindate"
  | .dateTime => "plaindatetime"
  | .time => "plaintime"
  | .instant => "instant"
  | .monthDay => "plainmonthday"
  | .yearMonth => "plainyearmonth"
  | .zonedDateTime => "zoneddatetime"
  | .duration => "duration"

structure Program where
  parts : Bool
  choice : Scenario
  items : List Input
  deriving Repr, Lean.ToExpr

namespace Read
open TemporalLex (take arrow Reader)

def arguments (named : Bool) : List Family → Reader (List Input)
  | [],t => some ([],t)
  | f::fs,ts => do
    let t ← take (if named then [.word (label f),.colon] else []) ts
    let (input,t) ← TemporalConstruct.construct t
    guard (input.family = f)
    let t ← take (if named && fs.isEmpty then [] else [.comma]) t
    let (more,t) ← arguments named fs t
    return (input::more,t)

def selected : Reader Bool
  | ⟨.js (.word "formatRange"),_⟩::t => some (false,t)
  | ⟨.js (.word "formatRangeToParts"),_⟩::t => some (true,t)
  | _ => none

def acceptedReturn : Tokens → Option Tokens
  | ⟨.js (.word "NaN"),false⟩::t => some t
  | _ => none

def handler (name value : String) (ts : Tokens) := do
  let t ← take [.word "Object",.dot,.word "entries",.lp,.word "instances",.rp,.dot,
    .word "forEach",.lp,.lp,.lb,.word name,.comma,.word value,.rb,.rp] ts
  take [.lc] (← arrow t)

end Read

end JsProof.Test262.IntlDateKind
