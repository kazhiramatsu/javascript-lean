import Test262ArrayFlatLike

/-!
Separate the length overload from construction using an iterable literal.
No names for the asserted prototype or the built-in can be shadowed.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayFlatTyped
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

open ArrayFlatLike (enter entered Entered request engine mapped observe observed Observed)

abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
def lexAll := ArrayFlat.lexAll

inductive Input where
  | length (size : Nat)
  | list (xs : List Nat)
  deriving Repr, Lean.ToExpr, DecidableEq

def Input.cells : Input → List Nat
  | .length n => List.replicate n 0
  | .list xs => xs

structure Attempt where
  input : Input
  poison : Text
  want : Term
  typed : Bool
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Ref where
  | first | typed | last | self
  deriving Repr, Lean.ToExpr, DecidableEq

structure Nested where
  size : Nat
  text : Text
  showFirst : Text
  input : Input
  poison : Text
  showLast : Text
  count : Nat
  showSelf : Text
  want : List Ref
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Program where
  | direct (cases : List Attempt)
  | nested (p : Nested)
  deriving Repr, Lean.ToExpr, DecidableEq

namespace Read

open ArrayFlatLike.Read (identity stringError call result)

def seq {α : Type} (next : Reader α) : Nat → Reader (List α)
  | 0,_ => none
  | n+1,t => do
    if let some u := take [.rb] t then return ([],u)
    let (x,u) ← next t
    if let some v := take [.rb] u then return ([x],v)
    let (ys,t) ← seq next n (← take [.comma] u)
    return (x::ys,t)

def input : Reader Input := fun t => do
  let t ← take [.word "new",.word "Int32Array",.lp] t
  if let some u := take [.lb] t then
    let (xs,t) ← seq small 12 u
    return (.list xs,← take [.rp,.semi] t)
  let (n,t) ← small t
  guard (n ≤ 12)
  return (.length n,← take [.rp,.semi] t)

def attempt : Reader Attempt := fun t => do
  let (data,t) ← input (← take [.word "ta",.eq] t)
  let (field,t) ← text (← take [.word "Object",.dot,.word "defineProperty",.lp,
    .word "ta",.comma] t)
  guard (field = ascii "constructor")
  let (msg,t) ← stringError (← take [.comma,.lc,.word "get",.lp,.rp,.lc] t)
  let t ← take ([.rc,.rp,.semi,.word "actual",.eq] ++ call "ta" "same" ++ [.semi]) t
  let (want,t) ← result t
  let (b,t) ← bool (← take (same ++ [.word "actual",.word "instanceof",
    .word "Int32Array",.comma]) t)
  return (⟨data,msg,want,b⟩,← endAssertion t)

def direct (ts : Tokens) : Option Program := do
  let t ← identity "same" ts
  let t ← take [.word "var",.word "ta",.semi,.word "var",.word "actual",.semi] t
  let (cases,[]) ← series attempt t | none
  return .direct cases

end Read
end JsProof.Test262.ArrayFlatTyped
