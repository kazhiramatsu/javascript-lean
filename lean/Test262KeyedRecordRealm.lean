import Test262KeyedRecordScript
import Test262KeyedIteratorRealm

/-!
Each built-in set operation is a distinct, extensible, non-constructor
function inheriting from Function.prototype. Native Set slots come only
from the constructor model. A class that adds the public protocol never
receives a collection slot.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedRecord
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open CompoundAccess (plain)

def ordinal : Operation → Nat
  | .difference => 0 | .intersection => 1 | .union => 2 | .symmetricDifference => 3
  | .subset => 4 | .superset => 5 | .disjoint => 6

def first := KeyedIterator.realm.nodes.length
def method (op : Operation) : ObjectId := first + ordinal op

def install (o : Object) (op : Operation) : Object :=
  o.put (key op.method.label) (.data (.object (method op)) true false true)

def prototype := Keyed.Op.all.foldl install (KeyedIterator.prototype .set)

def realm : World :=
  let nodes := KeyedIterator.realm.nodes ++ List.replicate 7 (ObjectBox.functionObject 1)
  let h : World := ⟨nodes,{}⟩
  h.setNode (KeyedTable.proto .set) prototype

def builtin (i : ObjectId) : Bool := first ≤ i && i < first+7

def callable (h : World) (i : ObjectId) : Bool :=
  builtin i || ObjectBox.callable h i ||
    (KeyedTable.first ≤ i && i < KeyedTable.first+4) ||
    (KeyedTable.first+8 ≤ i && i ≤ KeyedTable.callId) ||
    (KeyedIterator.first ≤ i && i < KeyedIterator.first+8)

structure State where
  data : KeyedTable.State := {heap := realm}
  classInfo : Option (Shape × AssignmentProperty.Layout) := none
  shapes : List ObjectId := []

def State.heap (s : State) := s.data.heap

def State.update (s : State) (h : World) := {s with data := {s.data with heap := h}}

def State.bind (s : State) (x : String) (v : V) : Option State := do
  guard (ObjectBox.lookup s.heap x).isNone
  return s.update (ObjectBox.put s.heap x v)

def State.declareClass (s : State) (shape : Shape) : Option State := do
  guard s.classInfo.isNone
  let parent : ClassDefinition.Parent :=
    ⟨ObjectBox.Brand.function.prototype,some ObjectBox.Brand.ordinary.prototype⟩
  let (cls,t) ← ClassBuild.build s.heap "MySetLike" parent
  return {(s.update t) with classInfo := some (shape,cls)}

def State.assign (s : State) (id : ObjectId) (k : Key) (v : V) : Option State := do
  let (.normal true,t) ← Objects.set plain.calls s.heap id k v (.object id) s.heap.nodes.length | none
  return s.update t

def Assigned (s : State) (id : ObjectId) (k : Key) (v : V) (t : State) :=
  ∃ h, Objects.Set plain.calls s.heap id k v (.object id) s.heap.nodes.length
    (.normal true,h) ∧ t = s.update h

def function (s : State) (yes : Bool) : V × State :=
  if yes then
    let (i,h) := s.heap.allocate (ObjectBox.functionObject 0)
    let t := {h with extra := {h.extra with functions := (i,.undef)::h.extra.functions}}
    (.object i,s.update t)
  else (.undef,s)

def fields (s : State) (i : ObjectId) (shape : Shape) : Option State := do
  let s ← s.assign i Keyed.sizeKey (.primitive shape.size)
  let (has,t) := function s shape.has
  let u ← t.assign i Keyed.hasKey has
  let (keys,h) := function u shape.keys.isSome
  let z ← h.assign i Keyed.keysKey keys
  return {z with shapes := i::z.shapes}

def Fields (s : State) (i : ObjectId) (shape : Shape) (z : State) :=
  ∃ a has b c ks d t, Assigned s i Keyed.sizeKey (.primitive shape.size) a ∧
    function a shape.has = (has,b) ∧ Assigned b i Keyed.hasKey has c ∧
    function c shape.keys.isSome = (ks,d) ∧ Assigned d i Keyed.keysKey ks t ∧
    z = {t with shapes := i::t.shapes}

variable {s t : State} {i : ObjectId} {k : Key} {v : V} {shape : Shape}

theorem assign_iff : s.assign i k v = some t ↔ Assigned s i k v t := by
  constructor
  · intro ok
    obtain ⟨⟨r,_⟩,set,ok⟩ := unpack ok
    cases r with
    | normal b =>
      cases b <;> cases ok
      exact ⟨_,set_iff.mpr set,rfl⟩
    | _ => cases ok
  · rintro ⟨_,set,rfl⟩;exact repack (set_iff.mp set) rfl

theorem fields_iff : fields s i shape = some t ↔ Fields s i shape t := by
  constructor
  · intro ok
    obtain ⟨_,size,ok⟩ := unpack ok
    obtain ⟨_,has,ok⟩ := unpack ok
    obtain ⟨_,keys,done⟩ := unpack ok
    cases done
    exact ⟨_,_,_,_,_,_,_,assign_iff.mp size,rfl,assign_iff.mp has,rfl,assign_iff.mp keys,rfl⟩
  · rintro ⟨_,_,_,_,_,_,_,size,fun1,has,fun2,keys,rfl⟩
    refine repack (assign_iff.mpr size) ?_
    rw [fun1]
    refine repack (assign_iff.mpr has) ?_
    rw [fun2]
    exact repack (assign_iff.mpr keys) rfl
end JsProof.Test262.KeyedRecord
