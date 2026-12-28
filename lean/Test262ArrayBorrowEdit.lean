import Test262ArrayBorrowRealm

/-!
ECMA-262 (2025) §§23.1.3.22–23, 27 and 37. This projection of an
anonymous zero-argument function only exposes its prototype and length.
The object literal instead completes missing descriptor fields.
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

def locked := plain.put lengthKey (.data .undef false false false)
def anonymous := ArrayAt.fn.put lengthKey (.data (num 0) false false true)

theorem defaults : Properties.Applied plain lengthKey {writable := some false} locked :=
  Properties.define_iff.mp rfl

theorem same_size :
    anonymous.own lengthKey = some (.data (num 0) false false true) ∧
    locked.own lengthKey = some (.data .undef false false false) := ⟨rfl,rfl⟩

def add (h : Memory) (o : Object) : V × Memory :=
  let (i,t) := h.allocate o
  (.object i,t)

def Receiver.make (h : Memory) : Receiver → V × Memory
  | .text s => (.primitive (.text s),h)
  | .fn => add h anonymous
  | .locked => add h ArrayBorrow.locked

def Edit.request (c : Edit) (h : Memory) : ArrayUpdate.Request :=
  ⟨.ends c.method,(c.receiver.make h).1,c.args.map Value.primitive⟩

def edit (h : Memory) (c : Edit) : Option Memory := do
  guard (ArrayEdge.resolved h (name c.method) (slot c.method))
  let (status,t) ← ArrayUpdate.invoke ops.edit (c.receiver.make h).2 (c.request h) 24
  guard (decide (status = .typeError ∧ t.extra.bad = false))
  return t

def Edited (h : Memory) (c : Edit) (t : Memory) : Prop :=
  Get IteratorCells.invoke h arrayProto (key (name c.method)) (.object arrayProto) h.nodes.length
    (.normal (.object (slot c.method)),h) ∧
  Get IteratorCells.invoke h (slot c.method) (key "call") (.object (slot c.method)) h.nodes.length
    (.normal (.object callId),h) ∧
  t.extra.bad = false ∧ ∃ n,
    ArrayUpdate.Executes ops.edit (c.receiver.make h).2 (c.request h) (.typeError,t) n

theorem edited {h c t} (ok : edit h c = some t) : Edited h c t := by
  obtain ⟨_,found,next⟩ := unpack ok
  obtain ⟨⟨status,u⟩,ran,rest⟩ := unpack next
  obtain ⟨_,checks,eq⟩ := unpack rest
  obtain ⟨rfl,valid⟩ := of_decide_eq_true (guarded checks)
  cases eq
  obtain ⟨method,call⟩ := ArrayEdge.resolved_call (guarded found)
  obtain ⟨n,executes,_⟩ := ArrayUpdate.invoke_iff.mp ran
  exact ⟨method,call,valid,n,executes⟩

theorem prior_write {h i k v t u n} (writtenBefore : put h i k v = some (.normal (),t))
    (blocked : put t i lengthKey (num n) = some (.typeError,u))
    :
    Set ArrayCopy.inactive h i k v (.object i) h.nodes.length (.normal true,t) ∧
    (∃ r, Set ArrayCopy.inactive t i lengthKey (num n) (.object i) t.nodes.length r ∧
      requireOK r = (.typeError,u)) := by
  obtain ⟨⟨status,_⟩,putOk,done⟩ := written writtenBefore
  refine ⟨?_,written blocked⟩
  cases status with
  | normal b => cases b <;> cases done;exact putOk
  | _ => cases done
end JsProof.Test262.ArrayBorrow
