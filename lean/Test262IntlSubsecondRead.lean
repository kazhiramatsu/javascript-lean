import Test262IntlSubsecondSyntax

/-!
Single-date assertions. Diagnostic templates permit only the exact
message substitution. Check both length branches, all type and value
reads in order, both throwing constructors and every formatter call.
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

open IntlDayPeriod (str value test diagnostic)

def templates := ["length should be 3, ","length should be 5, ",
  "minute part value. ","minute part type. ","literal part value. ","literal part type. ",
  "second part value. ","second part type. ","fractionalSecond part value. ",
  "fractionalSecond part type. "]

def next : IntlLocaleCut.Step := fun line c cs =>
  if c = '`' then templates.findSome? fun s => IntlDateFraction.extra (diagnostic s) (c::cs)
  else PromiseMethod.extra line c cs

def lexAll := IntlLocaleCut.lexAll next

def pairTests (i : Nat) (key : String) (v : Lexeme) :=
  test (value i "value") [v] (key ++ " part value. ") ++
  test (value i "type") [str key] (key ++ " part type. ")

def helper : Words :=
  [.word "function",.word "assertParts",.lp,.word "parts",.comma,.word "minute",.comma,
    .word "second",.comma,.word "fractionalSecond",.comma,.word "message",.rp,.lc,
    .word "if",.lp,.word "fractionalSecond",.same,.word "null",.rp,.lc] ++
    test [.word "parts",.dot,.word "length"] [.number 3] "length should be 3, " ++
    [.rc,.word "else",.lc] ++
    test [.word "parts",.dot,.word "length"] [.number 5] "length should be 5, " ++ [.rc] ++
    pairTests 0 "minute" (.word "minute") ++ pairTests 1 "literal" (str ":") ++
    pairTests 2 "second" (.word "second") ++
    [.word "if",.lp,.word "fractionalSecond",.word "!==",.word "null",.rp,.lc] ++
    pairTests 3 "literal" (str ".") ++ pairTests 4 "fractionalSecond" (.word "fractionalSecond") ++
    [.rc,.rc]

inductive Expect where
  | text (value : Text)
  | fields (minute second : Text) (part : Option Text)
  deriving Lean.ToExpr, DecidableEq, Repr

def readExpected (parts : Bool) (ts : Tokens) : Option (Expect × Tokens) := do
  let ⟨.str first,_⟩::ts := ts | none
  if !parts then return (.text first,ts)
  let ⟨.comma,_⟩::⟨.str second,_⟩::⟨.comma,_⟩::⟨last,_⟩::ts := ts | none
  match last with
  | .word "null" => return (.fields first second none,ts)
  | .str v => return (.fields first second (some v),ts)
  | _ => none

def one (parts : Bool) (s : Setting) (name : String) (ts : Tokens) :
    Option (Expect × Tokens) := do
  let start := if parts then [Lexeme.word "assertParts",.lp]
    else [.word "assert",.dot,.word "sameValue",.lp]
  let ts ← take (start ++ [.word "dtf",.dot,.word (if parts then "formatToParts" else "format"),
    .lp,.word name,.rp,.comma]) ts
  let (p,ts) ← readExpected parts ts
  let ts ← take [.comma,message parts s,.rp,.semi] ts
  return (p,ts)

abbrev Pairs := List (Expect × Expect)
def entries (parts : Bool) : Bool → List Setting → Tokens → Option Pairs
  | _,[],[] => some []
  | initial,s::ss,ts => do
    let ts ← take (statement initial s) ts
    let (a,ts) ← one parts s "d1" ts
    let (b,ts) ← one parts s "d2" ts
    return (a,b)::(← entries parts false ss ts)
  | _,_,_ => none

structure Program where
  left : Stamp
  right : Stamp
  parts : Bool
  expected : Pairs
  deriving Lean.ToExpr, Repr

def parse (ts : Tokens) : Option Program := do
  let (a,ts) ← stamp "d1" ts
  let (b,ts) ← stamp "d2" ts
  let parts := ts.head?.any fun t => decide (t.lexeme = .word "function")
  let ts ← if parts then (take helper ts).bind rejectBoth else some ts
  let ps ← entries parts true (settings parts) ts
  return ⟨a,b,parts,ps⟩
end JsProof.Test262.IntlSubsecond
