import Test262ArrayPrepareRead

/-!
Projected realm with a distinct ReferenceError prototype, RangeError
prototype and the actual inherited method and Function.prototype.call.
The harness does not define foo. A separate fresh object represents
each exception.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayPrepare
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodName methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (bool eq3 header returned initBool method)
def referenceProto : ObjectId := 21
def rangeProto : ObjectId := 22
def functionProto : ObjectId := 23
def callId : ObjectId := 24

def installed (m : Method) (s c g : Object) : Memory :=
  let h := realm s c plain g plain {}
  let a := IteratorCells.arrayPrototype.put (key (methodName m))
    (.data (.object methodId) true false true)
  let f := plain.put (key "call") (.data (.object callId) true false true)
  let h := (h.setNode arrayProto a).allocate {prototype:=some functionProto}
  let h := h.2.allocate plain
  let h := h.2.allocate plain
  let h := h.2.allocate f
  (h.2.allocate plain).2

theorem installed_shape (m : Method) (s c g : Object) :
    let h := installed m s c g
    h.node source = some s ∧ h.node global = some g ∧ h.node control = some c ∧
    h.node methodId = some {prototype:=some functionProto} ∧
    h.node functionProto = some (plain.put (key "call") (.data (.object callId) true false true)) ∧
    h.nodes.length = 25 := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def exception (proto : ObjectId) (h : Memory) : V × Memory :=
  let (i,t) := h.allocate {prototype:=some proto}
  (.object i,t)

theorem exception_fresh (proto : ObjectId) (h : Memory) :
    ∃ i, (exception proto h).1 = .object i ∧ h.node i = none ∧
      (exception proto h).2.node i = some {prototype:=some proto} ∧
      ∀ j o, h.node j = some o → (exception proto h).2.node j = some o :=
  ⟨_,rfl,h.allocate_fresh {prototype:=some proto},Heap.node_allocate ..,fun _ _ hit => Heap.allocate_preserves hit _⟩

def freshError (h : Memory) (e : V) (proto : ObjectId) : Bool :=
  match e with
  | .object i => (h.node i).any fun o => decide (o.prototype = some proto)
  | _ => false

theorem identifies (h : Memory) (x y : ObjectId) :
    freshError (exception x h).2 (exception x h).1 y = true ↔ x = y := by
  obtain ⟨i,eq,_,hit,_⟩ := exception_fresh x h
  rw [eq,freshError,hit]
  change decide (some x = some y) = true ↔ _
  rw [decide_eq_true_eq,Option.some.injEq]

theorem classes_distinct (h : Memory) :
    freshError (exception referenceProto h).2 (exception referenceProto h).1 rangeProto ≠ true ∧
    freshError (exception rangeProto h).2 (exception rangeProto h).1 referenceProto ≠ true :=
  ⟨fun bad => (show referenceProto ≠ rangeProto from by decide) ((identifies ..).mp bad),
   fun bad => (show rangeProto ≠ referenceProto from by decide) ((identifies ..).mp bad)⟩

def available (m : Method) (h : Memory) (i : ObjectId) :=
  decide (Indexed.read h i (key (methodName m)) = some (.object methodId))

theorem installed_get {m h i} (ok : available m h i = true) :
    Get IteratorCells.invoke h i (key (methodName m)) (.object i) h.nodes.length
      (.normal (.object methodId),h) := Indexed.get_data (of_decide_eq_true ok) _
end JsProof.Test262.ArrayPrepare
