import Test262DateValueSlot
import Test262DatePrecisionFields

/-!
getTime and valueOf perform distinct inherited property searches.
Both use the receiver's own [[DateValue]], including an invalid slot,
without mutating the heap. Neither access is a time zone conversion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DatePrecision
open Objects Objects.Dates
open GeneratorMeta (key)

def realm : DateRealm.Realm := {DateValueSlot.realm with
  calls := fun i => DateValueSlot.realm.calls i || i == 10}

def proto : Object := {properties := [
  (key "valueOf",.data (.object 9) true false true),
  (key "getTime",.data (.object 2) true false true),
  (key "toString",.data (.object 10) true false true)]}

def initial : World Unit :=
  ⟨⟨[TemporalBuiltin.Example.owner 1,proto,{prototype := some 3},
    DateRealm.Example.box "call" 4,{},DateRealm.Example.box "constructor" 6,
    {},{},{},{prototype := some 3},{prototype := some 3}],()⟩,fun _ => none⟩

structure Ready (w : World S) : Prop where
  active : DateRealm.Live realm .getTime w
  methods : w.heap.node realm.proto = some proto

theorem ready : Ready initial :=
  ⟨⟨⟨TemporalBuiltin.Example.owner 1,rfl,Object.own_put _ _ _⟩,
    ⟨proto,rfl,rfl⟩,⟨{prototype := some 3},rfl,rfl,rfl⟩,
    ⟨DateRealm.Example.box _ _,rfl,Object.own_put _ _ _⟩,
    rfl,rfl,rfl,⟨DateRealm.Example.box _ _,rfl,Object.own_put _ _ _⟩,rfl⟩,rfl⟩

variable {w t : World S} {i : ObjectId} {e : Epoch}

theorem Ready.keep (pre : Ready w) (ext : w.extendsHeap t) : Ready t :=
  ⟨pre.active.preserved ext,(ext.2 _ _ pre.methods).1⟩

structure Visible (w : World S) (i : ObjectId) (e : Epoch) : Prop where
  getTime : DateRealm.Resolved realm .getTime w i
  entered : enter w (.object i) [] (getter .getTime) = some (.normal e,w)
  valueOf : DateValueSlot.ValueRead realm 9 w i e

theorem visible (pre : Ready w) (obj : DateRealm.Holds realm w i e) :
    Visible w i e := by
  have get := same_heap (m := .getTime) (out := e) obj.slot rfl
  refine ⟨DateRealm.resolved pre.active obj,get.1,⟨obj,rfl,?_,?_⟩⟩
  · exact fun _ => ⟨_,Search.parent obj.node rfl rfl (.own pre.methods rfl),.data⟩
  · rw [DateValueSlot.invoke,obj.slot]; rfl

theorem allocated {args} (ok : DatePrecision.construct args = some e) :
    Constructed args e ∧ ∃ i t, DateRealm.Created realm initial e i t ∧ Visible t i e := by
  obtain ⟨made,valid⟩ := constructed ok
  obtain ⟨i,t,obj⟩ := DateRealm.create ready.active valid
  exact ⟨made,i,t,obj,visible (ready.keep obj.extendsOld) obj.holds⟩

end JsProof.Test262.DatePrecision
