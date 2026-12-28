import Test262ArrayInheritedRead

/-!
Prototype replacement on an ordinary empty constructor and
OrdinaryCreateFromConstructor use the same heap. A following
assignment sets the instance's own length, even when the inherited
property belongs to an array.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayInherited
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
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
open ArrayCallback.Gap (Replayed)
open ArrayPrepare (installed available functionProto callId)
abbrev Pair := ObjectId × Memory

def ctor : Object :=
  Object.put {prototype:=some functionProto} ConstructorRealm.protoKey
    (.data (.object repeated) true false false)

def construction (h : Memory) : ConstructorRealm.Ops State :=
  ⟨IteratorCells.invoke,fun _ => some ⟨root,functionProto⟩,h.nodes.length⟩

def child (h : Memory) : Option Pair := do
  let t ← setValue h control ConstructorRealm.protoKey (.object source)
  let (.normal i,u) ← ConstructorRealm.create (construction t) control t | none
  return (i,u)

def spawn (h : Memory) (width : Option V) : Option Pair := do
  let (i,t) ← child h
  match width with
  | none => return (i,t)
  | some n => return (i,← setValue t i lengthKey n)

theorem constructed {h i u} (ok : child h = some (i,u)) :
    ∃ t, Set IteratorCells.invoke h control ConstructorRealm.protoKey (.object source)
      (.object control) h.nodes.length (.normal true,t) ∧
      ConstructorRealm.Created (construction t) control t (.normal i,u) := by
  obtain ⟨t,write,rest⟩ := unpack ok
  obtain ⟨⟨result,v⟩,made,last⟩ := unpack rest
  cases result with
  | normal =>
    cases last
    exact ⟨t,assigned write,ConstructorRealm.create_iff.mp made⟩
  | _ => cases last

theorem after_child {h i u n} (ok : spawn h (some n) = some (i,u)) :
    ∃ t, child h = some (i,t) ∧
      Set IteratorCells.invoke t i lengthKey n (.object i) t.nodes.length (.normal true,u) := by
  obtain ⟨⟨_,_⟩,made,rest⟩ := unpack ok
  obtain ⟨_,write,last⟩ := unpack rest
  cases last
  exact ⟨_,made,assigned write⟩

theorem no_override {h i u} : spawn h none = some (i,u) ↔ child h = some (i,u) := by
  unfold spawn
  cases child h with
  | none => rfl
  | some pair => cases pair; rfl

def childObject : Object := ConstructorRealm.instanceObject source

def base (m : Method) (holder globals : Object) : Memory := installed m holder ctor globals

theorem inherited (m : Method) (o g : Object) :
    let h := base m o g
    ∃ i t, child h = some (i,t) ∧ h.node i = none ∧
      t.node i = some childObject ∧ t.node source = some o := by
  exact ⟨25,_,rfl,rfl,rfl,rfl⟩
end JsProof.Test262.ArrayInherited
