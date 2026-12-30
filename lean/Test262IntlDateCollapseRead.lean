import ObjectIntlDateCollapse
import Test262IntlDateFractionRead

/-!
Each block creates its own Date objects. Compare the first endpoint to the correct single-date call. In the parts form, the extra message argument of the compare call is ignored by the two-parameter function.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateCollapse
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open IntlDateFraction (take zip Reader method)
open Intl.Options (ascii)
abbrev Tokens := IntlDateFraction.Tokens
abbrev lexAll := IntlDateFraction.lexAll

inductive Choice where
  | date | time | both | style
  deriving Repr,Lean.ToExpr,DecidableEq

def Choice.fields : Choice → List (String × String)
  | .date => [("year","numeric"),("month","short"),("day","numeric")]
  | .time => [("minute","numeric"),("second","numeric")]
  | .both => [("month","short"),("day","numeric"),("minute","numeric")]
  | .style => [("dateStyle","long"),("timeStyle","short")]

def Choice.label : Choice → String
  | .date => "date options"
  | .time => "time options"
  | .both => "date-time options"
  | .style => "dateStyle/timeStyle"

def options : List (String × String) → List Lexeme
  | [] => []
  | (x,y)::xs => [.word x,.colon,.str (ascii y)] ++
    (if xs.isEmpty then [] else .comma :: options xs)

def trial (parts same : Bool) (choice : Choice) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "dtf",.eq,.word "new",.word "Intl",.dot,.word "DateTimeFormat",.lp,
    .str (ascii "en"),.comma,.lc] ts
  let t ← take (options choice.fields ++ [.rc,.rp,.semi]) t
  let t ← if parts then take [.word "compare",.lp] t
    else take [.word "assert",.dot,.word "sameValue",.lp] t
  let x := if same then "date" else "date1"
  let y := if same then "date" else "date2"
  take [.word "dtf",.dot,.word (method true parts),.lp,.word x,.comma,.word y,.rp,.comma,
    .word "dtf",.dot,.word (method false parts),.lp,.word x,.rp,.comma,
    .str (ascii ("same output with " ++ choice.label)),.rp,.semi] t

def suite (parts same : Bool) (ts : Tokens) : Option Tokens := do
  let t ← trial parts same .date (← take [.word "let"] ts)
  let t ← trial parts same .time t
  let t ← trial parts same .both t
  take [.rc] (← trial parts same .style t)

def natural : Reader Int
  | ⟨.number n,_⟩::t => some (Int.ofNat n,t)
  | _ => none

def date (x : String) (ts : Tokens) : Option (Dates.Parts × Tokens) := do
  let (year,t) ← natural (← take [.word "const",.word x,.eq,.word "new",.word "Date",.lp] ts)
  let (month,t) ← natural (← take [.comma] t)
  let (day,t) ← natural (← take [.comma] t)
  let (hour,t) ← natural (← take [.comma] t)
  let (minute,t) ← natural (← take [.comma] t)
  let (second,t) ← natural (← take [.comma] t)
  let (ms,t) ← natural (← take [.comma] t)
  return (⟨year,month,day,hour,minute,second,ms⟩,← take [.rp,.semi] t)

structure Program where
  parts : Bool
  repeated : Dates.Parts
  left : Dates.Parts
  right : Dates.Parts
  deriving Repr,Lean.ToExpr

def reader (parts : Bool) (ts : Tokens) : Option Program := do
  let t ← if parts then zip false ts else some ts
  let (a,t) ← date "date" (← take [.lc] t)
  let t ← suite parts true t
  let (b,t) ← date "date1" (← take [.lc] t)
  let (c,t) ← date "date2" t
  let t ← suite parts false t
  guard t.isEmpty
  return ⟨parts,a,b,c⟩

def parse (ts : Tokens) : Option Program := reader false ts <|> reader true ts

end JsProof.Test262.IntlDateCollapse
