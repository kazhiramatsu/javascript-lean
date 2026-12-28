import Test262ArrayCopy
import ObjectStringEntries
import ObjectLineage

/-!
Borrowed end methods, in-place sort and copying with a Boolean receiver.
The syntax keeps the argument list, receiver and expected class separate.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayBorrow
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

abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
abbrev Reply := Outcome State V
def lexAll := IteratorCells.lexAll

inductive Receiver where
  | text (s : Text)
  | fn
  | locked
  deriving Repr, Lean.ToExpr

structure Edit where
  method : ArrayEnds.Method
  receiver : Receiver
  args : List Datum
  deriving Repr, Lean.ToExpr

inductive Kind where
  | boolean | string | number | symbol | bigint
  deriving Repr, Lean.ToExpr

structure Order where
  value : Option Datum
  want : Option Kind
  deriving Repr, Lean.ToExpr

inductive Address where
  | length
  | index (i : Nat)
  deriving Repr, Lean.ToExpr

inductive Action where
  | write (k : Address) (v : Datum)
  | delete (k : Address)
  | copy (self : Bool) (call : ArrayCopy.Call) (want : Option Elements)
  deriving Repr, Lean.ToExpr

inductive Program where
  | ends (xs : List Edit)
  | sort (xs : List Order)
  | booleans (xs : List Action)
  deriving Repr, Lean.ToExpr

namespace Read

def method : Reader ArrayEnds.Method := fun t => do
  let (x,t) ← word (← take [.word "Array",.dot,.word "prototype",.dot] t)
  let t ← take [.dot,.word "call",.lp] t
  match x with
  | "push" => return (.push,t)
  | "pop" => return (.pop,t)
  | "shift" => return (.shift,t)
  | "unshift" => return (.unshift,t)
  | _ => none

def receiver : Reader Receiver := fun t => do
  if let some (s,t) := text t then
    guard (s.length ≤ 12)
    return (.text s,t)
  if let some t := take [.word "function",.lp,.rp,.lc,.rc] t then return (.fn,t)
  let (k,t) ← text (← take [.word "Object",.dot,.word "defineProperty",.lp,.lc,.rc,.comma] t)
  guard (k = ascii "length")
  return (.locked,← take [.comma,.lc,.word "writable",.colon,.word "false",.rc,.rp] t)

def edit : Reader Edit := fun t => do
  let (m,t) ← method (← ArrayAt.Read.throws t)
  let (r,t) ← receiver t
  if let some t := take [.rp] t then return (⟨m,r,[]⟩,← endRaises t)
  let (args,t) ← ArrayCopy.Read.arguments 4 (← take [.comma] t)
  return (⟨m,r,args⟩,← endRaises t)

def kind : Reader Kind := fun t => do
  let (name,t) ← word t
  match name with
  | "Boolean" => return (.boolean,t)
  | "String" => return (.string,t)
  | "Number" => return (.number,t)
  | "BigInt" => return (.bigint,t)
  | "Symbol" => return (.symbol,t)
  | _ => none

def sortCall : Reader (Option Datum) := fun t => do
  let t ← take [.lb,.rb,.dot,.word "sort",.dot,.word "call",.lp] t
  if let some t := take [.word "Symbol",.lp,.rp,.rp] t then return (none,t)
  let (x,t) ← value t
  return (some x,← take [.rp] t)

def sort : Reader Order := fun t => do
  if let some t := take (raises "TypeError") t then
    let (v,t) ← sortCall t
    return (⟨v,none⟩,← endRaises t)
  let (v,t) ← sortCall (← take [.word "assert",.lp] t)
  let (k,t) ← kind (← take [.word "instanceof"] t)
  return (⟨v,some k⟩,← endAssertion t)

end Read
end JsProof.Test262.ArrayBorrow
