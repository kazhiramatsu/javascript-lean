import Test262ArrayFlatSpeciesSyntax
import ObjectArrayFlatSchedule

/-!
A sparse source can contain integer data properties and an abrupt getter.
Length can be absent as a numeric value or be a getter with a one-use
state transition. Unknown property forms are not treated as holes.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayFlatLike
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorMutate (setValue assigned)
open Assignments (ascii)

open Compound.ArithmeticNumber (sum product)
open ArrayFlat (Term Reads Reply)
open ArrayFlatSpecies.Read (arrayTerm)
open ArrayAt.Read (series)
open IteratorBuild.Read (equal)
open IteratorMutate (increment)

abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
def lexAll := ArrayFlat.lexAll

inductive Fault where
  | symbol | read | number | text | special
  deriving Repr, Lean.ToExpr, DecidableEq

structure Reject where
  fault : Fault
  harness : Bool
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Width where
  | known (n : Nat)
  | missing
  | once (n : Nat) (message : Text)
  deriving Repr, Lean.ToExpr, DecidableEq

structure Record where
  width : Width
  entries : List (Nat × Number)
  poison : Option (Nat × Text)
  deriving Repr, Lean.ToExpr, DecidableEq

structure Attempt where
  declaration : Option Bool
  item : Record
  want : Term
  deriving Repr, Lean.ToExpr, DecidableEq

structure Mapper where
  constant : Nat
  scale : Nat
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Program where
  | failures (errors : List Reject)
  | sparse (mapper : Mapper) (tests : List Attempt)
  deriving Repr, Lean.ToExpr, DecidableEq

namespace Read

def function (x name : String) (t : Tokens) : Option Tokens := do
  returned (← take [.word "function",.word name,.lp,.word x,.rp,.lc] t)

def identity (name : String) (ts : Tokens) : Option Tokens := do
  take [.word "e",.semi,.rc] (← function "e" name ts)

def mapper : Reader Mapper := fun t => do
  let (n,t) ← small (← take [.lb] (← function "e" "fn" t))
  let (scale,t) ← small (← take [.comma,.word "e",.word "*"] t)
  return (⟨n,scale⟩,← take [.rb,.semi,.rc] t)

def call (x f : String) : Parts :=
  [.lb,.rb,.dot,.word "flatMap",.dot,.word "call",.lp,.word x,.comma,.word f,.rp]

def throwing (t : Tokens) : Option Tokens := do
  let t ← ArrayCopy.Read.noThrowLine (← take [.lp,.rp,.lc] t)
  let t ← take [.word "new",.word "Test262Error",.lp,.rp] t
  take [.rc] t <|> take [.semi,.rc] t

def poison : Reader Fault := fun t => do
  if let some u := take [.word "get",.word "length"] t then
    return (.read,← throwing u)
  let u ← take [.word "length",.colon] t
  if let some v := take [.word "Symbol",.lp,.rp] u then return (.symbol,v)
  let u ← take [.lc] u
  if let some v := take [.word "valueOf"] u then return (.number,← take [.rc] (← throwing v))
  if let some v := take [.word "toString"] u then return (.text,← take [.rc] (← throwing v))
  let u ← take [.lb,.word "Symbol",.dot,.word "toPrimitive",.rb] u
  return (.special,← take [.rc] (← throwing u))

def failure (first : Bool) : Reader Reject := fun t => do
  let lhs := if first then binding "arr" else [.word "arr",.eq]
  let (fault,t) ← poison (← take (lhs ++ [.lc]) t)
  let t ← take [.rc,.semi] t <|> take [.comma,.rc,.semi] t
  if let some u := take (raises "Test262Error" ++ call "arr" "fn") t then
    return (⟨fault,true⟩,← endRaises u)
  let t ← take (raises "TypeError" ++ call "arr" "fn") t
  return (⟨fault,false⟩,← endRaises t)

def failures (ts : Tokens) : Option Program := do
  let t ← identity "fn" (← ArrayFlatSpecies.Read.preface ts)
  let (first,t) ← failure true t
  let (tail,[]) ← ArrayIncludes.Read.several (failure false) 10 t | none
  return .failures (first::tail)

end Read
end JsProof.Test262.ArrayFlatLike
