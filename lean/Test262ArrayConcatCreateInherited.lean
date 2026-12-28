import Test262ArrayConcatCreateRealm
import ObjectArrayDescriptor

/-!
Evaluate Object.defineProperty on Array.prototype itself. A new zero
index also changes the prototype array's length from zero to one.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatCreate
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
open IteratorCells.Id (objectCtor)
open Assignments (ascii)
open ArrayEdge.Read (throwing)
open IteratorMutate (setValue assigned)
open ArrayConcatItems (spread spreadKey symbolCtor methodKey Reads defineId)
open IteratorCells.Id (numberProto)


def attributes (n : Nat) :=
  let o := plain.put (key "value") (.fresh (num n))
  (o.put (key "writable") (.fresh (flag false))).put (key "configurable") (.fresh (flag true))

def locked (n : Nat) (h : Memory) :=
  match h.node arrayProto with
  | none => false
  | some q => decide (q.own (indexKey 0) = some (Descriptor.data (num n) false false true) ∧
      Arrays.lengthOf q = some (1,true))

def Locked (n : Nat) (h : Memory) :=
  ∃ q : Object, h.node arrayProto = some q ∧ q.own (indexKey 0) = some (Descriptor.data (num n) false false true) ∧
    Arrays.lengthOf q = some (1,true)

theorem locked_ok {n h} (ok : locked n h = true) : Locked n h := by
  rw [locked] at ok
  cases node : h.node arrayProto with
  | none => rw [node] at ok;cases ok
  | some q => rw [node] at ok;exact ⟨q,node,of_decide_eq_true ok⟩

def setup (n : Nat) : Option Memory := do
  guard (checkedField initial objectCtor (key "defineProperty") (.object defineId))
  guard (checkedField initial arrayCtor protoKey (.object arrayProto))
  let (id,u) := initial.allocate (attributes n)
  let (.normal d,t) ← Properties.toDescriptor ArrayConcatItems.handlers u u.nodes.length
    (.object id) | none
  let o ← t.node arrayProto
  guard (decide (Arrays.lengthOf o = some (0,true)))
  let q ← Arrays.element o 0 true (indexKey 0) d
  let z := t.setNode arrayProto q
  guard (locked n z)
  return z

def Installed (n : Nat) (z : Memory) :=
  let (id,u) := initial.allocate (attributes n)
  Reads initial objectCtor (key "defineProperty") (.object defineId) ∧
  Reads initial arrayCtor protoKey (.object arrayProto) ∧
  Locked n z ∧ ∃ (d : Properties.Fields) (t : Memory) (o q : Object),
    Properties.toDescriptor ArrayConcatItems.handlers u u.nodes.length (.object id) =
      some (Completion.normal d,t) ∧ d.valid = true ∧ t.node arrayProto = some o ∧
    Arrays.lengthOf o = some (0,true) ∧ Arrays.Element o 0 true (indexKey 0) d q ∧
    z = t.setNode arrayProto q

theorem installed {n z} (ok : setup n = some z) : Installed n z := by
  obtain ⟨_,method,ok⟩ := unpack ok
  obtain ⟨_,proto,ok⟩ := unpack ok
  obtain ⟨⟨status,t⟩,conversion,ok⟩ := unpack ok
  cases status with
  | normal d =>
    obtain ⟨o,node,ok⟩ := unpack ok
    obtain ⟨_,empty,ok⟩ := unpack ok
    obtain ⟨q,set,ok⟩ := unpack ok
    obtain ⟨_,attributes,ok⟩ := unpack ok
    cases ok
    exact ⟨checked_get (guarded method),checked_get (guarded proto),locked_ok (guarded attributes),
      d,t,o,q,conversion,Properties.toDescriptor_valid conversion,node,
      of_decide_eq_true (guarded empty), Arrays.element_iff.mp set,rfl⟩
  | _ => cases ok
end JsProof.Test262.ArrayConcatCreate
