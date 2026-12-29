import ObjectDateMethod
import Test262TemporalLex

/-!
Resolution of the inherited call and the exception constructor uses ordinary
property search. A fresh TypeError carries no [[DateValue]] slot.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateRealm
open Objects Objects.Dates
open GeneratorMeta (V key num str ascii flag)

open IntrinsicOwn (Reads HasSlot)
open TemporalBuiltin (ValueSlot PrototypeSlot)

structure Realm where
  ctor : ObjectId
  proto : ObjectId
  fn : ObjectId
  functionProto : ObjectId
  call : ObjectId
  typeProto : ObjectId
  typeCtor : ObjectId
  objectProto : ObjectId
  arrayProto : ObjectId
  calls : IntrinsicType.Callability

variable {S : Type} {r : Realm} {m : Method} {w t : World S}

structure Live (r : Realm) (m : Method) (w : World S) : Prop where
  ctor : PrototypeSlot w.heap r.ctor r.proto
  method : ValueSlot w.heap r.proto m.name r.fn
  function : ∃ o, w.heap.node r.fn = some o ∧ o.own (key "call") = none ∧
    o.prototype = some r.functionProto
  inherited : ValueSlot w.heap r.functionProto "call" r.call
  callable : r.calls r.fn = true
  invocable : r.calls r.call = true
  instantiable : r.calls r.ctor = true
  base : ValueSlot w.heap r.typeProto "constructor" r.typeCtor
  bare : w.internal r.proto = none

theorem keeps {i k d} (pres : w.extendsHeap t) (own : HasSlot w.heap i k d) :
    HasSlot t.heap i k d := by
  obtain ⟨o,node,slot⟩ := own
  exact ⟨o,(pres.2 i o node).1,slot⟩

theorem Live.preserved (pre : Live r m w) (pres : w.extendsHeap t) : Live r m t := by
  obtain ⟨o,node,own,parent⟩ := pre.function
  obtain ⟨_,proto,_⟩ := pre.method
  exact ⟨keeps pres pre.ctor,keeps pres pre.method,⟨o,(pres.2 _ _ node).1,own,parent⟩,
    keeps pres pre.inherited,pre.callable,pre.invocable,pre.instantiable,keeps pres pre.base,
    (pres.2 _ _ proto).2.trans pre.bare⟩

def Captured (r : Realm) (m : Method) (w : World S) : Prop :=
  Reads w.heap r.ctor (key "prototype") (.object r.proto) ∧
  Reads w.heap r.proto (key m.name) (.object r.fn) ∧
  IntrinsicType.typeOf r.calls (.object r.fn) = str "function"

theorem Live.captured (pre : Live r m w) : Captured r m w := by
  refine ⟨HasSlot.read pre.ctor,HasSlot.read pre.method,?_⟩
  rw [IntrinsicType.typeOf,pre.callable]
  rfl

def Loaded (r : Realm) (w : World S) : Prop :=
  r.calls r.call = true ∧ ∀ call, Get call w.heap r.fn (key "call") (.object r.fn) 2
    (.normal (.object r.call),w.heap)

theorem Live.loaded (pre : Live r m w) : Loaded r w := by
  obtain ⟨_,node,own,parent⟩ := pre.function
  obtain ⟨_,base,slot⟩ := pre.inherited
  exact ⟨pre.invocable,fun _ => ⟨_,Search.parent node own parent (.own base slot),.data⟩⟩

def errorObject (r : Realm) : Object := {prototype := some r.typeProto}

def raise (r : Realm) (w : World S) : Objects.Completion V × World S :=
  (.throwValue (.object w.heap.nodes.length),w.push (errorObject r) none)

def Caught (r : Realm) (w t : World S) : Prop :=
  ∃ i, raise r w = (.throwValue (.object i),t) ∧
    w.heap.node i = none ∧ t.heap.node i = some (errorObject r) ∧
    t.internal i = none ∧
    ∀ call, Get call t.heap i (key "constructor") (.object i) 2
      (.normal (.object r.typeCtor),t.heap)

theorem caught (pre : Live r m w) : ∃ t, Caught r w t ∧ w.extendsHeap t := by
  obtain ⟨fresh,node,slot,pres⟩ := World.pushed w (errorObject r) none
  obtain ⟨_,base,own⟩ := (pre.preserved pres).base
  refine ⟨_,⟨_,rfl,fresh,node,slot,?_⟩,pres⟩
  exact fun _ => ⟨_,Search.parent node rfl rfl (.own base own),Objects.Read.data⟩

namespace Example
def realm : Realm :=
  ⟨0,1,2,3,4,5,6,7,8,fun i => i == 0 || i == 2 || i == 4 || i == 6⟩

/-- Date heaps reserve index 1 for Date.prototype and 7 for Object.prototype.
Use the Date layout even for properties with an immediately visible own hit. -/
def box (x : String) (i : ObjectId) : Object :=
  ({prototype := some realm.objectProto} : Object).put (key x) (.data (.object i) true false true)

def world (m : Method) (s : S) : World S :=
  ⟨⟨[TemporalBuiltin.Example.owner 1,box m.name 2,{prototype := some 3},box "call" 4,{},
    box "constructor" 6,{}, {},{}],s⟩,fun _ => none⟩

theorem live (m : Method) (s : S) : Live realm m (world m s) := by
  exact ⟨⟨TemporalBuiltin.Example.owner 1,rfl,Object.own_put _ _ _⟩,
    ⟨box _ _,rfl,Object.own_put _ _ _⟩,⟨{prototype := some 3},rfl,rfl,rfl⟩,
    ⟨box _ _,rfl,Object.own_put _ _ _⟩,rfl,rfl,rfl,⟨box _ _,rfl,Object.own_put _ _ _⟩,rfl⟩
end Example

end JsProof.Test262.DateRealm
