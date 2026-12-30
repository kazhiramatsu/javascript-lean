import Test262TemporalWeekGrid
import Test262TemporalTypesArray

/-!
Distinguish receiver literals evaluated before iteration from numeric records whose receiver is constructed in the loop body. The outer and inner array shapes and the expected property are retained.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthGrid
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalAccessor (Site Realm Source Live Converted Obtained)
open TemporalWeekGrid (Home Extra Receiver)
open TemporalLex (Reader take word)
open GeneratorMeta (key V ascii)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Available)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalWeekGrid.lexAll

inductive Item where
  | single (src : Source)
  | pair (src : Source) (expect : Nat)
  | numbers (values : List Nat)
  deriving Lean.ToExpr

inductive Pattern where
  | single (name : String) (value : Nat)
  | pair (name : String)
  | fields (utc : Bool) (tail : List Literal)
  deriving Lean.ToExpr

inductive Shape where
  | bare (src : Source) | pair (src : Source)
  | fields (values : List Nat) (utc : Bool) (tail : List Literal)
  deriving Lean.ToExpr

structure Row where
  shape : Shape
  name : String
  expect : Nat
  deriving Lean.ToExpr

def input (xs : List Nat) (tail : List Literal) : Source :=
  .construct ⟨.dateTime,(xs.map fun x => Literal.integer (Int.ofNat x)) ++ tail⟩

def Row.source (a : Row) : Source :=
  match a.shape with
  | .bare x | .pair x => x
  | .fields xs _ tail => input xs tail

def Row.early (a : Row) :=
  match a.shape with
  | .fields .. => false
  | _ => true

def Row.nested (a : Row) :=
  match a.shape with
  | .bare _ => false
  | _ => true

def Row.field (a : Row) :=
  match a.shape with
  | .bare _ => "daysInWeek"
  | _ => "daysInMonth"

def Row.utc (a : Row) :=
  match a.shape with
  | .fields _ use _ => use
  | _ => false

def Row.observation (a : Row) : TemporalWeekGrid.Row :=
  ⟨⟨a.source,a.utc⟩,.inline,a.field,.integer a.expect,true⟩

def Row.site (a : Row) : Site := a.observation.site

def number (n : Nat) : V := .primitive (.number (.ofNat n))

def Row.data (a : Row) (i : ObjectId) : List V :=
  match a.shape with
  | .bare _ => []
  | .pair _ => [.object i,number a.expect]
  | .fields xs _ _ => (xs ++ [a.expect]).map number

def Row.inputs (a : Row) : List String :=
  if a.utc then ["y","m","d"] else ["year","month","day","hour","minute","second"]

def resolve (pat : Pattern) (item : Item) : Option Row := do
  match pat,item with
  | .single id expected,.single src => return ⟨.bare src,id,expected⟩
  | .pair id,.pair src expected => return ⟨.pair src,id,expected⟩
  | .fields utc tail,.numbers vs =>
    let xs := vs.dropLast
    let expected ← vs.getLast?
    guard (xs.length = if utc then 3 else 6)
    return ⟨.fields xs utc tail,"plainDateTime",expected⟩
  | _,_ => none

structure Program where
  first : Row
  rest : List Row
  deriving Lean.ToExpr

def Program.rows (p : Program) := p.first :: p.rest
def Program.site (p : Program) := p.first.site

end JsProof.Test262.TemporalMonthGrid
