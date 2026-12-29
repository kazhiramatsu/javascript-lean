import Test262TemporalDay

/-!
A chain reads expected fields from the first inCal object. The next
method receives the previous result instead. Literal fields, including
one independently provided era label, remain separate from those reads.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalChain
open Objects.Temporal Objects.Temporal.Civil

open TemporalMerge (Params Expected)
abbrev Tokens := TemporalLex.Tokens

inductive Edit where
  | day (value : Nat)
  | month (value : Nat)
  | year (value : Int)
  deriving Lean.ToExpr

def Edit.input : Edit → Fields
  | .day n => {day := some n}
  | .month n => {month := some n}
  | .year y => {year := some y}

def Edit.name : Edit → String
  | .day _ => "afterWithDay"
  | .month _ => "afterWithMonth"
  | .year _ => "afterWithYear"

structure Assertion where
  edit : Edit
  year : Option Int
  month : Option (Nat × String)
  day : Option Nat
  time : Option Time
  eraName : Option String
  eraYear : Option Int
  deriveDay : Bool
  deriving Lean.ToExpr

def Assertion.expected (a : Assertion) (original : View) : Expected :=
  let (m,c) := a.month.getD (original.month,original.monthCode)
  let era := original.era.map fun e =>
    Era.mk (a.eraName.getD e.name) (a.eraYear.getD e.year)
  ⟨⟨a.year.getD original.year,m,c,a.day,a.time,era⟩,a.deriveDay⟩

structure Program where
  params : Params
  first : Fields
  other : Option Fields
  changes : List Assertion
  deriving Lean.ToExpr

-- The only supported interpolation is the first binding of an entry.
def message (s : String) (cs : List Char) : Option (List Char) :=
  let literal := bytes ("${name} after setting " ++ s ++ "`")
  if literal.isPrefixOf cs then some (cs.drop literal.length) else none

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,c::cs => do
    if c = '`' then
      let tail ← message "day" cs <|> message "month" cs <|> message "year" cs
      return ⟨.js (.word "#entryMessage"),line⟩ :: (← scan n false tail)
    let (token,tail) ← Runtime.Lex.read false line c cs
    match token with
    | .space next => scan n next tail
    | .symbol x => return ⟨.js x,line⟩ :: (← scan n false tail)

def lexAll (s : String) : Result Tokens :=
  match scan (s.utf8ByteSize + 1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported calendar chain token"

end JsProof.Test262.TemporalChain
