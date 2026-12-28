import Test262ArrayConcatAccessPush

/-!
Reconstruct actual accessor Gets with their original receivers. The
species symbol uses the well-known symbol of this realm.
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


def hasGetter (h : Memory) (i : Nat) (k : Key) (f : Nat) :=
  match h.node i with
  | none => false
  | some o => decide (o.own k = some (Descriptor.accessor (some f) none false true))

def Called (labels : Names) (h : Memory) (i : Nat) (k : Key) (f : Nat) (t : Memory) :=
  Emitted (labels.label f) h t ∧
    Get labels.call h i k (.object i) h.nodes.length (.normal (returnedValue f),t)

theorem called {labels : Names} {h i k f t}
    (known : f = ctorGetter ∨ f = symbolGetter)
    (own : hasGetter h i k f = true)
    (run : emit (labels.label f) h = some t) :
    Called labels h i k f t := by
  have invoked : labels.call f (.object i) [] h = (.normal (returnedValue f),t) := by
    rw [Names.call,ite_eq_left ⟨known,rfl⟩,run]
  refine ⟨emitted run,?_⟩
  unfold hasGetter at own
  cases node : h.node i with
  | none => rw [node] at own;cases own
  | some o =>
    rw [node] at own
    have lt := Heap.node_lt node
    rw [← invoked]
    cases n : h.nodes.length with
    | zero => rw [n] at lt;cases lt
    | succ => exact ⟨_,.own node (of_decide_eq_true own),.getter⟩

def Names.read (labels : Names) (h : Memory) (i : Nat) (k : Key) :=
  Objects.get labels.call h i k (.object i) h.nodes.length

def Names.species (labels : Names) : ArraySpecies.Ops State :=
  {IteratorCells.species with
    isArray:=brand
    get:=fun h i k =>
      labels.read h i (if k = ArraySpecies.speciesKey then speciesKey else k)}

def Names.ops (labels : Names) : ArrayConcat.Ops State :=
  let o := ArrayConcatItems.build brand labels.call
  let e := {o.range.edit with allocate:=ArraySpecies.create labels.species}
  {o with range:={o.range with edit:=e}}
end JsProof.Test262.ArrayConcatAccess
