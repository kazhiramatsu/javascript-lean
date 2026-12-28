import Test262ArrayConcatAccessRealm

/-!
Install the properties through descriptor conversion. Both keys lie
outside array indices and length, so array objects use ordinary definition.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatAccess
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
open ArrayConcatItems (arguments)


def handlers : Properties.Hooks State :=
  ⟨ArrayCopy.inactive,fun _ i => decide (i = ctorGetter ∨ i = symbolGetter)⟩

def define (h : Memory) (i : Nat) (k : Key) (desc : Nat) : Option Memory := do
  guard (checkedField h objectCtor (key "defineProperty") (.object defineId))
  let (.normal v,t) ← Properties.defineProperty .object handlers h h.nodes.length
    (.object i) k (.object desc) | none
  guard (decide (v = .object i))
  return t

def Defined (h : Memory) (i : Nat) (k : Key) (desc : Nat) (t : Memory) :=
  Reads h objectCtor (key "defineProperty") (.object defineId) ∧
  Properties.defineProperty .object handlers h h.nodes.length (.object i) k (.object desc) =
    some (Completion.normal (Objects.Value.object i),t)

theorem defined {h i k desc t} (ok : define h i k desc = some t) : Defined h i k desc t := by
  obtain ⟨_,method,ok⟩ := unpack ok
  obtain ⟨⟨status,_⟩,installed,ok⟩ := unpack ok
  cases status with
  | normal =>
    obtain ⟨_,eq,ok⟩ := unpack ok
    cases ok
    obtain rfl := of_decide_eq_true (guarded eq)
    exact ⟨checked_get (guarded method),installed⟩
  | _ => cases ok

def install (s : Site) (h : Memory) : Option Memory := do
  let t ← define h s.arrayId ctorKey ctorDescriptor
  guard (checkedField t symbolCtor (key "isConcatSpreadable") (.symbol spread))
  define t s.flagId spreadKey symbolDescriptor

def Installed (s : Site) (h z : Memory) :=
  ∃ t, Defined h s.arrayId ctorKey ctorDescriptor t ∧
    Reads t symbolCtor (key "isConcatSpreadable") (.symbol spread) ∧
    Defined t s.flagId spreadKey symbolDescriptor z

theorem installed {s h z} (ok : install s h = some z) : Installed s h z := by
  obtain ⟨t,first,ok⟩ := unpack ok
  obtain ⟨_,symbol,ok⟩ := unpack ok
  exact ⟨t,defined first,checked_get (guarded symbol),defined ok⟩

theorem ordinary_keys :
    ctorKey.arrayIndex = none ∧ ctorKey ≠ lengthKey ∧
    spreadKey.arrayIndex = none ∧ spreadKey ≠ lengthKey := by decide
end JsProof.Test262.ArrayConcatAccess
