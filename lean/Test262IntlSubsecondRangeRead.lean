import Test262IntlSubsecondRangeLex

/-!
Read each answer independently. A literal separator in a source
expectation stays literal. Only the exact unquoted separator variable
can provide the shared dynamic string.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSubsecondRange
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open Intl.Subsecond
open Intl.Subsecond.Range
open PromiseMethod (take Reader)
open Intl.Options (ascii)
open IntlDayPeriod (str)
open IntlSubsecond (Words)
open IntlSubsecond (settings stamp rejectBoth statement)

open Intl.NumberSpan (Origin)

def readOrigin (s : Text) : Option Origin :=
  if s = ascii "shared" then some .shared
  else if s = ascii "startRange" then some .start
  else if s = ascii "endRange" then some .finish
  else none

def value : Lexeme → Option Fragment
  | .word "usDateRangeSeparator" => some .separator
  | .str t => some (.text t)
  | _ => none

def readRow (ts : Tokens) : Option (Cell × Tokens) := do
  let ts ← take [.lc,.word "type",.colon] ts
  let ⟨.str k,_⟩::ts := ts | none
  let ts ← take [.comma,.word "value",.colon] ts
  let ⟨v,_⟩::ts := ts | none
  let ts ← take [.comma,.word "source",.colon] ts
  let ⟨.str s,_⟩::⟨.rc,_⟩::ts := ts | none
  return (⟨k,← value v,← readOrigin s⟩,ts)

def readTable : Nat → Tokens → Option (List Cell × Tokens)
  | 0,_ => none
  | n+1,ts => do
    let (p,ts) ← readRow ts
    match ts with
    | ⟨.rb,_⟩::ts => return ([p],ts)
    | ⟨.comma,_⟩::ts =>
      let (ps,ts) ← readTable n ts
      return (p::ps,ts)
    | _ => none

inductive Answer where
  | text (message : Message)
  | parts (rows : List Cell)
  deriving DecidableEq, Repr, Lean.ToExpr

def readMessage : Lexeme → Option Message
  | .str t => some (.once t)
  | .word token => interpolate token
  | _ => none

def check (parts : Bool) (s : Setting) (d : String) (ts : Tokens) :
    Option (Answer × Tokens) := do
  let start := if parts then [Lexeme.word "compare",.lp]
    else [.word "assert",.dot,.word "sameValue",.lp]
  let ts ← take (start ++ [.word "dtf",.dot,
    .word (if parts then "formatRangeToParts" else "formatRange"),
    .lp,.word "d1",.comma,.word d,.rp,.comma]) ts
  if parts then
    let ⟨.lb,_⟩::ts := ts | none
    let (ps,ts) ← readTable 11 ts
    return (.parts ps,← take [.rp,.semi] ts)
  let ⟨v,_⟩::ts := ts | none
  return (.text (← readMessage v),← take [.comma,IntlSubsecond.message false s,.rp,.semi] ts)

abbrev Pairs := List (Answer × Answer)
def entries (parts : Bool) : Bool → List Setting → Tokens → Option Pairs
  | _,[],[] => some []
  | initial,s::ss,ts => do
    let ts ← take (statement initial s) ts
    let (a,ts) ← check parts s "d2" ts
    let (b,ts) ← check parts s "d3" ts
    return (a,b)::(← entries parts false ss ts)
  | _,_,_ => none

structure Program where
  x : Stamp
  y : Stamp
  z : Stamp
  parts : Bool
  expected : Pairs
  deriving Repr, Lean.ToExpr

def parse (ts : Tokens) : Option Program := do
  let ts ← extract ts
  let parts := ts.head?.any fun t => decide (t.lexeme = .word "function")
  let ts ← if parts then helper ts else some ts
  let (x,ts) ← stamp "d1" ts
  let (y,ts) ← stamp "d2" ts
  let (z,ts) ← stamp "d3" ts
  let ts ← if parts then rejectBoth ts else some ts
  let expected ← entries parts true (settings false) ts
  return ⟨x,y,z,parts,expected⟩
end JsProof.Test262.IntlSubsecondRange
