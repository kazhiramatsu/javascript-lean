import Test262TemporalDay
import ObjectStringSegment
import Test262NumericText

/-!
The two loop heads supply their month number differently. A destructured
pair has independent first and second components. A for-of over strings
uses Number(code.slice(1)) in the assertion. Keep that check separate
from the calendar projection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalSeries
open Objects.Temporal Objects.Temporal.Civil

open TemporalMerge (Params Expected)
open TemporalDay (Trial Statement)
open GeneratorMeta (ascii)
abbrev Tokens := TemporalLex.Tokens

structure Row where
  month : Nat
  code : Code
  deriving Lean.ToExpr

def Row.convert (row : Row) :=
  NumericText.toNumber (Objects.Strings.Segment.slice.answer (ascii row.code.text) (.natural 1) none)

inductive Mode where
  | each
  | codes (year : Int) (day : Nat) (replacement : Int)
  deriving Lean.ToExpr

structure Loop where
  mode : Mode
  id : String
  rows : List Row
  reject : Bool
  expect : View
  paired : Bool
  deriving Lean.ToExpr

def Loop.replace (l : Loop) (r : Row) : Civil.Update :=
  match l.mode with
  | .each => .code r.code
  | .codes _ _ y => .year y

def Loop.first (l : Loop) (r : Row) : Trial :=
  let view := { l.expect with month := r.month, monthCode := r.code.text }
  ⟨l.replace r,l.reject,some ⟨view,false⟩⟩

def Loop.second (l : Loop) (r : Row) : Trial :=
  ⟨l.replace r,true,none⟩

def Loop.localDate (year : Int) (day : Nat) (row : Row) : Fields :=
  { year := some year, day := some day, monthCode := some row.code }

inductive Action where
  | plain (s : Statement)
  | loop (l : Loop)
  deriving Lean.ToExpr

structure Program where
  params : Params
  actions : List Action
  deriving Lean.ToExpr

-- There is no other free variable in either kind of template.
-- No escapes, line continuation, tagged template or arbitrary expression.
def template : Nat → List Char → List Char → Nat → Option (Runtime.Lexeme × List Char)
  | _,'`'::cs,acc,n => some (if n == 0 then .str (acc.reverse.map Char.toNat)
      else .word "#monthMessage",cs)
  | k+1,'$'::'{'::'m'::'o'::'n'::'t'::'h'::'C'::'o'::'d'::'e'::'}'::cs,acc,n =>
    template k cs acc (n+1)
  | k+1,c::cs,acc,n =>
    if c.isAlphanum || c == '-' || c == ' ' then template k cs (c::acc) n else none
  | _,_,_,_ => none

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,c::cs => do
    if c = '`' then
      let (x,t) ← template 160 cs [] 0
      return ⟨.js x,line⟩ :: (← scan fuel false t)
    let (p,t) ← Runtime.Lex.read false line c cs
    match p with
    | .space next => scan fuel next t
    | .symbol x => return ⟨.js x,line⟩ :: (← scan fuel false t)

def lexAll (s : String) := scan (s.utf8ByteSize+1) false (bytes s)

end JsProof.Test262.TemporalSeries
