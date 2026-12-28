import Test262ArrayBorrow
import ObjectArrayEndsLocked
import ObjectIntegrityOrdinary
import Test262ArrayHolderObserve

/-!
A hole can resolve to a getter or setter on Array.prototype. The
receiver's length may become non-writable inside that accessor.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayHook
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

open ArrayCopy (boolProto)
open ArrayAt.Read (series)
open IteratorCells.Id (numberProto stringProto)

open ArrayBorrow (slot name)
open ArrayOrder.Read (post)
open Properties (Fields)
open IteratorMutate (increment increased)

abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
abbrev Reply := Outcome State V
def lexAll := IteratorCells.lexAll

inductive Acquire where
  | getter | setter
  deriving Lean.ToExpr, Repr, DecidableEq

inductive Protection where
  | freeze | lock
  deriving Lean.ToExpr, Repr

structure Program where
  singleton : Bool
  counter : String
  initial : Nat
  hook : Acquire
  change : Protection
  method : ArrayEnds.Method
  args : List Datum
  checkOwn : Bool
  wantSize : Nat
  wantHits : Nat
  deriving Lean.ToExpr, Repr

namespace Read

def receiver : Reader Bool := fun t => do
  let t ← take (binding "array") t
  if let some t := take [.lb,.rb,.semi] t then return (false,t)
  return (true,← take [.word "new",.word "Array",.lp,.decimal 1,.rp,.semi] t)

def declaration : Reader (String × Nat) := fun t => do
  let (x,t) ← word (← take [.word "var"] t)
  guard (x = "arrayPrototypeSet0Calls" ∨ x = "arrayPrototypeGet0Calls" ∨ x = "hits")
  let (n,t) ← small (← take [.eq] t)
  return ((x,n),← take [.semi] t)

def accessor : Reader Acquire := fun t => do
  let t ← take [.word "Object",.dot,.word "defineProperty",.lp,.word "Array",.dot,
    .word "prototype",.comma,.str (ascii "0"),.comma,.lc] t
  if let some t := take [.word "get",.lp,.rp,.lc] t then return (.getter,t)
  return (.setter,← take [.word "set",.lp,.word "_val",.rp,.lc] t)

def body (x : String) : Reader Protection := fun t => do
  let (k,t) ← word (← take [.word "Object",.dot] t)
  let t ← take [.lp,.word "array"] t
  let (change,t) ← (match k with
    | "freeze" => pure (Protection.freeze,t)
    | "defineProperty" => do
      let t ← take [.comma,.str (ascii "length"),.comma,.lc,.word "writable",.colon,.word "false",.rc] t
      pure (Protection.lock,t)
    | _ => none)
  let t ← post "++" (← take [.rp,.semi,.word x] t)
  let t ← take [.rc] t
  let t := (take [.comma] t).getD t
  return (change,← take [.rc,.rp,.semi] t)

end Read
end JsProof.Test262.ArrayHook
