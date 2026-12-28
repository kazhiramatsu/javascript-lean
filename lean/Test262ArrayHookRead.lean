import Test262ArrayHookSyntax

/-!
An argument means an explicit setter call. Reject unsupported call shapes
and unrelated declarations. Read the final expectations independently.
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

namespace Read

def method : Reader ArrayEnds.Method := fun t => do
  let (x,t) ← word (← take (raises "TypeError" ++ [.word "array",.dot]) t)
  let t ← take [.lp] t
  match x with
  | "push" => return (.push,t)
  | "pop" => return (.pop,t)
  | "shift" => return (.shift,t)
  | "unshift" => return (.unshift,t)
  | _ => none

def arguments : Reader (List Datum) := fun t => do
  if let some t := take [.rp] t then return ([],← endRaises t)
  let (v,t) ← value t
  return ([v],← endRaises (← take [.rp] t))

def missing : Parts := [.word "assert",.lp,.bang,.word "array",.dot,.word "hasOwnProperty",
  .lp,.decimal 0,.rp,.rp,.semi]

def count (field : Parts) : Reader Nat := fun t => do
  let (n,t) ← small (← take (same ++ field ++ [.comma]) t)
  return (n,← endAssertion t)

end Read

def parse (t : Tokens) : Option Program := do
  let (one,t) ← Read.receiver t
  let ((x,n),t) ← Read.declaration t
  let (hook,t) ← Read.accessor t
  let (protection,t) ← Read.body x t
  let (m,t) ← Read.method t
  let (args,t) ← Read.arguments t
  let own := take Read.missing t
  let (size,t) ← Read.count [.word "array",.dot,.word "length"] (own.getD t)
  let (hits,[]) ← Read.count [.word x] t | none
  return ⟨one,x,n,hook,protection,m,args,own.isSome,size,hits⟩

def Program.supported (p : Program) : Bool :=
  match p.hook with
  | .getter => decide (p.singleton = true ∧ (p.method = .pop ∨ p.method = .shift) ∧ p.args = [])
  | .setter => decide (p.singleton = false ∧ (p.method = .push ∨ p.method = .unshift))

end JsProof.Test262.ArrayHook
