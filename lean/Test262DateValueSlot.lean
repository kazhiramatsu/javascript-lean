import Test262DateInstance
import ObjectDateNumber

/-!
An ordinary Date instance inherits two separate methods. The valueOf
read is independent of the local offset, even for an invalid Date.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateValueSlot
open Objects Objects.Dates
open GeneratorMeta (key)
open DateRealm (Realm Live Holds Resolved)

structure Ready (r : Realm) (f : ObjectId) (w : World S) : Prop where
  active : Live r .offset w
  method : TemporalBuiltin.ValueSlot w.heap r.proto "valueOf" f
  callable : r.calls f = true
  distinct : f ≠ r.fn

variable {r : Realm} {i f : ObjectId} {w t : World S} {e : Epoch}

theorem Ready.keep (pre : Ready r f w) (ext : w.extendsHeap t) : Ready r f t :=
  ⟨pre.active.preserved ext,DateRealm.keeps ext pre.method,pre.callable,pre.distinct⟩

def invoke (w : World S) (i : ObjectId) : Option (Objects.Value × World S) :=
  (w.internal i).map fun e => (e.value,w)

structure ValueRead (r : Realm) (f : ObjectId) (w : World S) (i : ObjectId) (e : Epoch) : Prop where
  slot : Holds r w i e
  callable : r.calls f = true
  lookup : ∀ ops, Get ops w.heap i (key "valueOf") (.object i) 2 (.normal (.object f),w.heap)
  result : invoke w i = some (e.value,w)

theorem read (pre : Ready r f w) (obj : Holds r w i e) : ValueRead r f w i e := by
  obtain ⟨_,base,slot⟩ := pre.method
  refine ⟨obj,pre.callable,fun _ => ⟨_,Search.parent obj.node rfl rfl (.own base slot),.data⟩,?_⟩
  rw [invoke,obj.slot]
  rfl

def realm : Realm := { DateRealm.Example.realm with
  calls := fun i => DateRealm.Example.realm.calls i || i == 9 }

def proto : Object := {properties := [
  (key "valueOf",.data (.object 9) true false true),
  (key "getTimezoneOffset",.data (.object 2) true false true)]}

def initial (s : S) : World S :=
  ⟨⟨[TemporalBuiltin.Example.owner 1,proto,{prototype := some 3},
    DateRealm.Example.box "call" 4,{},DateRealm.Example.box "constructor" 6,
    {},{},{},{prototype := some 3}],s⟩,fun _ => none⟩

theorem ready (s : S) : Ready realm 9 (initial s) :=
  ⟨⟨⟨TemporalBuiltin.Example.owner 1,rfl,Object.own_put _ _ _⟩,
    ⟨proto,rfl,rfl⟩,⟨{prototype := some 3},rfl,rfl,rfl⟩,
    ⟨DateRealm.Example.box _ _,rfl,Object.own_put _ _ _⟩,
    rfl,rfl,rfl,⟨DateRealm.Example.box _ _,rfl,Object.own_put _ _ _⟩,rfl⟩,
    ⟨proto,rfl,rfl⟩,rfl,by decide⟩

end JsProof.Test262.DateValueSlot
