import Test262ArrayZeroJoin

/-!
The ordinary child, its array prototype, the object assigned to
length and the result array occupy different slots. Installing
conversions cannot replace the selected array callback method.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayZero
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
open ArrayInherited (spawn child ctor lookup)
def Receiver.width : Receiver → Width
  | .child _ w => w
  | .literal items => .primitive (.number (.ofNat items.length))

def Receiver.items : Receiver → IteratorCells.Elements
  | .child items _ | .literal items => items

def Receiver.direct : Receiver → Bool
  | .child .. => false
  | .literal .. => true

def Program.vars (p : Program) :=
  match p.start with
  | none => plain
  | some b => variableSlot plain accessedKey (flag b)

def rootObject :=
  let o := Object.put {} Conversion.valueOfKey (.data (.object inheritedNumber) true false true)
  o.put Conversion.toStringKey (.data (.object intrinsic) true false true)

def arrayObject (m : Method) :=
  let a := IteratorCells.arrayPrototype.put (key (methodName m))
    (.data (.object methodId) true false true)
  let a := a.put Conversion.toStringKey (.data (.object arrayText) true false true)
  a.put ArrayJoin.joinKey (.data (.object joinId) true false true)

/-- Slot numbers agree with IteratorCells and ArrayPrepare. Install
the six extra methods directly in the projection to avoid rebuilding
irrelevant slots when reducing the child constructor. -/
def environment (proto items width globals : Object) : Memory :=
  ⟨[rootObject,proto,IteratorCells.arrayConstructor,
    IteratorCells.stringPrototype,plain,plain,plain,IteratorCells.iteratorPrototype,
    plain,plain,plain,plain,plain,plain,plain,items,ctor,width,globals,plain,
    {prototype:=some functionProto},plain,plain,
    plain.put (key "call") (.data (.object callId) true false true),plain,
    plain,plain,plain,plain,plain,plain],{}⟩

def Program.realm (p : Program) : Memory :=
  environment (arrayObject p.method) (literal p.receiver.items) p.receiver.width.object p.vars

def Program.setup (p : Program) : Option ArrayInherited.Pair :=
  if p.receiver.direct then some (source,p.realm)
  else spawn p.realm (some p.receiver.width.raw)

theorem literal_source (p : Program) (fit : p.receiver.items.length ≤ Arrays.maxLength) :
    p.realm.node source = some (literal p.receiver.items) ∧
    Arrays.literal (some arrayProto) (p.receiver.items.map fun d => d.map Value.primitive) =
      some (literal p.receiver.items) := by
  refine ⟨rfl,?_⟩
  rw [Arrays.literal,List.length_map,ite_eq_left fit]
  rfl

theorem before_assignment (p : Program) :
    ∃ i t, child p.realm = some (i,t) ∧ p.realm.node i = none ∧
      t.node i = some ArrayInherited.childObject ∧
      t.node source = some (literal p.receiver.items) ∧ i ≠ source :=
  ⟨31,_,rfl,rfl,rfl,rfl,by decide⟩

theorem override {h t : Memory} {i width slots}
    (node : h.node i = some ArrayInherited.childObject)
    (parent : h.node source = some (literal slots)) (ne : i ≠ source)
    (write : Set IteratorCells.invoke h i lengthKey width (.object i)
      h.nodes.length (.normal true,t)) :
    t.node i = some (ArrayInherited.childObject.put lengthKey (.fresh width)) ∧
    t.node source = some (literal slots) := by
  let o := ArrayInherited.childObject.put lengthKey (.fresh width)
  have found : Search h i lengthKey h.nodes.length
      (some ⟨source,Arrays.lengthDesc slots.length true⟩) := by
    apply Search.mono (fuel:=2) _ (Nat.le_trans (by decide : 2 ≤ source+1) (Heap.node_lt parent))
    exact .parent node rfl rfl (.own parent rfl)
  have actual : Set IteratorCells.invoke h i lengthKey width (.object i) h.nodes.length
      (.normal true,h.setNode i o) := ⟨_,found,.data (.create node rfl rfl)⟩
  have same : t = h.setNode i o :=
    congrArg Prod.snd (Option.some.inj ((set_iff.mp write).symm.trans (set_iff.mp actual)))
  rw [same,Heap.node_setNode_other h ne.symm]
  exact ⟨Heap.node_setNode node _,parent⟩

theorem hidden_length {p : Program} {i h}
    (inherits : p.receiver.direct = false) (ok : p.setup = some (i,h)) :
    h.node source = some (literal p.receiver.items) ∧
    Get IteratorCells.invoke h i lengthKey (.object i) h.nodes.length
      (.normal p.receiver.width.raw,h) := by
  rw [Program.setup,inherits] at ok
  obtain ⟨t,made,write⟩ := ArrayInherited.after_child ok
  obtain ⟨j,u,actual,_,node,parent,ne⟩ := before_assignment p
  rw [made] at actual
  cases actual
  obtain ⟨assigned,kept⟩ := override node parent ne write
  have hit := (Search.own (n:=0) assigned (Object.own_put ..)).mono
    (Nat.lt_of_le_of_lt (Nat.zero_le i) (Heap.node_lt assigned))
  exact ⟨kept,_,hit,.data⟩
end JsProof.Test262.ArrayZero
