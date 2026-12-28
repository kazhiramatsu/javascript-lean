import Test262DateRealm
import ObjectDateRead

/-!
Date construction produces a fresh object with the chosen internal value.
The method lookup is inherited. Get retains the instance as receiver.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateRealm
open Objects Objects.Dates
open GeneratorMeta (V key num str ascii flag)

open IntrinsicOwn (HasSlot Reads)
variable {S : Type} {r : Realm} {m : Method} {i : ObjectId} {w t : World S} {e : Epoch}

def plain (r : Realm) : Object := {prototype := some r.proto}

structure Holds (r : Realm) (w : World S) (i : ObjectId) (e : Epoch) : Prop where
  node : w.heap.node i = some (plain r)
  slot : w.internal i = some e
  valid : e.Valid

structure Created (r : Realm) (w : World S) (e : Epoch) (i : ObjectId) (t : World S) : Prop where
  ctor : r.calls r.ctor = true
  prototype : Reads w.heap r.ctor (key "prototype") (.object r.proto)
  fresh : w.heap.node i = none
  alloc : t = w.push (plain r) (some e)
  holds : Holds r t i e
  extendsOld : w.extendsHeap t

theorem create (pre : Live r m w) (valid : e.Valid) :
    ∃ i t, Created r w e i t := by
  obtain ⟨fresh,node,slot,pres⟩ := World.pushed w (plain r) (some e)
  exact ⟨_,_,pre.instantiable,HasSlot.read pre.ctor,fresh,rfl,⟨node,slot,valid⟩,pres⟩

def Resolved (r : Realm) (m : Method) (w : World S) (i : ObjectId) : Prop :=
  r.calls r.fn = true ∧ ∀ call, Get call w.heap i (key m.name) (.object i) 2
    (.normal (.object r.fn),w.heap)

theorem resolved (pre : Live r m w) (obj : Holds r w i e) : Resolved r m w i := by
  obtain ⟨_,base,slot⟩ := pre.method
  exact ⟨pre.callable,fun _ => ⟨_,Search.parent obj.node rfl rfl (.own base slot),.data⟩⟩

end JsProof.Test262.DateRealm
