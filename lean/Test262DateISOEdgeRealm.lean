import Test262DateNumeric
import ObjectDateISO

/-! One table for all setters, getTime and toISOString. The Date
and RangeError realms share all ordinary method identities. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2100000
namespace JsProof.Test262.DateISOEdge
open Objects Dates
open Values (Number)
open GeneratorMeta (key V)
open IntrinsicOwn (HasSlot)
set_option exponentiation.threshold 4096
open DateTable.Example (methods function)

def table : DateTable.Table :=
  let tab := DateTable.Example.table
  {tab with realm:={tab.realm with calls:=fun i => tab.realm.calls i || i == 43 || i == 44}}

def range := {table.realm with typeCtor:=44,typeProto:=45}
def isoKey := key "toISOString"
def proto := methods.put isoKey (.data (.object 43) true false true)
def fn : Object := {prototype:=some 3}
def initial : World Unit :=
  let w := DateTable.Example.world ()
  let t := {w with heap:=w.heap.setNode 1 proto}
  ((t.push fn none).push fn none).push (DateRealm.Example.box "constructor" 44) none

structure Ready (w : World Unit) : Prop where
  date : DateTable.Ready table w
  iso : HasSlot w.heap 1 isoKey (.data (.object 43) true false true)
  exception : DateRealm.Live range .getTime w

theorem distinct (m : Method) : key m.name ≠ isoKey := by
  cases m with
  | get u f | set u f => cases u <;> cases f <;> decide
  | _ => decide

theorem entry (m : Method) (ok : m.listed = true) :
    proto.own (key m.name) = some (.data (.object (function m)) true false true) := by
  rw [proto,Object.own_put_other _ (distinct m)]
  exact DateTable.Example.entry m ok

theorem ready : Ready initial := by
  have live : DateRealm.Live table.realm .getTime initial :=
    ⟨⟨TemporalBuiltin.Example.owner 1,rfl,Object.own_put _ _ _⟩,⟨proto,rfl,entry .getTime rfl⟩,
      ⟨fn,rfl,rfl,rfl⟩,⟨DateRealm.Example.box _ _,rfl,Object.own_put _ _ _⟩,rfl,rfl,rfl,
      ⟨DateRealm.Example.box _ _,rfl,Object.own_put _ _ _⟩,rfl⟩
  refine ⟨⟨live,rfl,fun m ok => ⟨proto,rfl,entry m ok⟩,?_⟩,⟨proto,rfl,Object.own_put _ _ _⟩,
    ⟨live.ctor,live.method,live.function,live.inherited,rfl,rfl,rfl,
      ⟨DateRealm.Example.box _ _,rfl,Object.own_put _ _ _⟩,rfl⟩⟩
  intro m ok
  change (DateTable.Example.table.realm.calls (function m) || _ || _) = true
  rw [DateTable.Example.call m ok]
  rfl

variable {w t : World Unit} {i : ObjectId} {e : Epoch}

theorem Ready.keep (h : Ready w) (ext : w.extendsHeap t) : Ready t :=
  ⟨h.date.preserved ext,DateRealm.keeps ext h.iso,h.exception.preserved ext⟩

theorem Ready.set (h : Ready w) (same : t.heap = w.heap) (date : DateTable.Ready table t) :
    Ready t := by
  refine ⟨date,by rw [same];exact h.iso,
    ⟨date.base.ctor,date.base.method,date.base.function,date.base.inherited,rfl,rfl,rfl,?_,
      date.base.bare⟩⟩
  rw [same]
  exact h.exception.base

def Resolved (w : World Unit) (i : ObjectId) : Prop :=
  table.realm.calls 43 = true ∧ ∀ call,
    Get call w.heap i isoKey (.object i) 2 (.normal (.object 43),w.heap)

theorem resolved (h : Ready w) (date : DateRealm.Holds table.realm w i e) :
    Resolved w i := by
  obtain ⟨_,node,own⟩ := h.iso
  exact ⟨rfl,fun _ => ⟨_,Search.parent date.node rfl rfl (.own node own),.data⟩⟩

end JsProof.Test262.DateISOEdge
