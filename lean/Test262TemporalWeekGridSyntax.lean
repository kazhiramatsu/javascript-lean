import Test262TemporalAccessor
import Test262TemporalInfinityLex
import Test262TemporalDayEdgeNumbers
import ObjectTemporalRenderISO

/-!
Represent one assertion, a counted lexical loop, or a sequence of assignments of UTC instants. Keep the counter in the syntax so all iterations must be checked.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWeekGrid
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalAccessor (Site Source Realm Live Lookup Converted Obtained)
open Projection (Scalar)
open TemporalLex (Reader take word string endTest)
open GeneratorMeta (key V ascii)

abbrev Tokens := TemporalLex.Tokens

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,'<'::'='::cs => do
    return ⟨.js (.word "#le"),line⟩ :: (← scan n false cs)
  | n+1,line,'+'::'+'::cs => do
    return ⟨.js (.word "#increment"),line⟩ :: (← scan n false cs)
  | n+1,line,'*'::'*'::cs => do
    return ⟨.js (.word "#pow"),line⟩ :: (← scan n false cs)
  | n+1,line,'`'::cs => do
    let (s,t) ← TemporalInfinity.template [] cs
    return ⟨.js (.word (TemporalInfinity.mark s)),line⟩ :: (← scan n false t)
  | n+1,line,c::cs => do
    if digit c then
      let (k,t) ← if c = '0' then TemporalAccessor.finishNumber 0 cs else
        TemporalAccessor.tailNumber (c.toNat-48) cs
      return ⟨k,line⟩ :: (← scan n false t)
    let (p,t) ← Runtime.Lex.read false line c cs
    match p with
    | .space next => scan n next t
    | .symbol k => return ⟨.js k,line⟩ :: (← scan n false t)

def lexAll (s : String) : JsProof.Result Tokens :=
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported calendar field token"

structure Receiver where
  input : Source
  utc : Bool
  deriving Lean.ToExpr

def Receiver.family (x : Receiver) := if x.utc then Family.zonedDateTime else x.input.family

inductive Name where
  | inline
  | fixed (id : String)
  | globalVar (epoch : TemporalDayEdge.Expr)
  deriving Lean.ToExpr

structure Row where
  receiver : Receiver
  binding : Name
  field : String
  expected : Scalar
  render : Bool
  deriving Lean.ToExpr

def Row.site (a : Row) : Site := ⟨a.receiver.family,a.field⟩

inductive Quantity where
  | constant (n : Nat)
  | index (extra : Nat)
  deriving Lean.ToExpr

def Quantity.get (k : Nat) : Quantity → Nat
  | .constant n => n
  | .index n => n+k

structure Loop where
  initial : Nat
  last : Nat
  name : String
  family : Family
  year : Nat
  month : Nat
  extra : Nat
  rest : List Literal
  zone : Bool
  field : String
  expect : Quantity
  deriving Lean.ToExpr

def Loop.atIndex (l : Loop) (k : Nat) : Row :=
  let args := .integer l.year :: .integer l.month :: .integer (l.extra+k) :: l.rest
  ⟨⟨.construct ⟨l.family,args⟩,l.zone⟩,.fixed l.name,l.field,
    .integer (l.expect.get k),true⟩

inductive Block where
  | once (row : Row)
  | count (loop : Loop)
  deriving Lean.ToExpr

def Block.first : Block → Row
  | .once a => a
  | .count l => l.atIndex l.initial

structure Program where
  first : Block
  rest : List Block
  scale : Option TemporalDayEdge.Expr
  deriving Lean.ToExpr

def Program.blocks (p : Program) := p.first :: p.rest
def Program.site (p : Program) := p.first.first.site

end JsProof.Test262.TemporalWeekGrid
