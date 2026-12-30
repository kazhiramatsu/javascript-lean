import ObjectDateClipWrite
import ObjectDateCallNow
import Test262DateISORealm
import Test262DateValueSlot
import Test262Decimal

/-! One Date realm with a Number constructor, setTime, the two numeric
accessors and toISOString. Lookup and RangeError use ordinary objects. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2100000
namespace JsProof.Test262.DateInvalidISO
open Objects Dates
open Values (Number)
open GeneratorMeta (key V)
open Dates.CallNow (Reading)
open IntrinsicOwn (HasSlot)
open DateHintRealm (fn)

def realm := {DateISORealm.realm with
  calls := fun i => DateISORealm.realm.calls i || i == 23 || i == 24}
def range := {realm with typeProto := 21, typeCtor := 20}
def proto := DateJSONRealm.put DateJSONRealm.proto "setTime" 24
def largest := ClipWrite.arg Decimal.maxValue
def numeric := fn.put (key "MAX_VALUE") (.data largest false false false)
def initial : World Unit :=
  let w := DateISORealm.world () [numeric,fn]
  {w with heap := w.heap.setNode 1 proto}

structure Active (w : World Unit) : Prop where
  live : DateRealm.Live realm .getTime w
  exception : DateRealm.Live range .getTime w
  setter : HasSlot w.heap 1 (key "setTime") (.data (.object 24) true false true)
  value : HasSlot w.heap 1 (key "valueOf") (.data (.object 18) true false true)
  iso : HasSlot w.heap 1 ToJSON.isoKey (.data (.object 17) true false true)
  maximum : HasSlot w.heap 23 (key "MAX_VALUE") (.data largest false false false)
  setterFn : w.heap.node 24 = some fn

theorem ready : Active initial := by
  have ordinary : DateRealm.Live realm .getTime initial :=
    ⟨⟨DateISORealm.owner,rfl,rfl⟩,⟨proto,rfl,rfl⟩,⟨fn,rfl,rfl,rfl⟩,
      ⟨DateRealm.Example.box _ _,rfl,Object.own_put _ _ _⟩,rfl,rfl,rfl,
      ⟨DateRealm.Example.box _ _,rfl,Object.own_put _ _ _⟩,rfl⟩
  exact ⟨ordinary,⟨ordinary.ctor,ordinary.method,ordinary.function,ordinary.inherited,
    rfl,rfl,rfl,⟨DateRealm.Example.box _ _,rfl,Object.own_put _ _ _⟩,rfl⟩,
    ⟨proto,rfl,Object.own_put _ _ _⟩,⟨proto,rfl,rfl⟩,⟨proto,rfl,rfl⟩,
    ⟨numeric,rfl,Object.own_put _ _ _⟩,rfl⟩

variable {w t : World Unit} {i id : ObjectId} {e : Epoch} {k : Key}

theorem Active.keep (h : Active w) (ext : w.extendsHeap t) : Active t :=
  ⟨h.live.preserved ext,h.exception.preserved ext,DateRealm.keeps ext h.setter,
    DateRealm.keeps ext h.value,DateRealm.keeps ext h.iso,
    DateRealm.keeps ext h.maximum,(ext.2 _ _ h.setterFn).1⟩

def Bound (w : World Unit) (i : ObjectId) (k : Key) (id : ObjectId) :=
  realm.calls id = true ∧ ∀ call, Get call w.heap i k (.object i) 2
    (.normal (.object id),w.heap)

theorem bound (obj : DateRealm.Holds realm w i e) (callable : realm.calls id = true)
    (property : HasSlot w.heap 1 k (.data (.object id) true false true)) :
    Bound w i k id := by
  obtain ⟨_,node,data⟩ := property
  have absent : (DateRealm.plain realm).own k = none := rfl
  exact ⟨callable,fun _ => ⟨_,Search.parent obj.node absent rfl (.own node data),.data⟩⟩

def millis (x : Reading) := Epoch.finite x.milliseconds
def fresh (w : World Unit) (x : Reading) :=
  w.push (DateRealm.plain realm) (some (millis x))

theorem allocated (h : Active w) (x : Reading) :
    DateRealm.Created realm w (millis x) w.heap.nodes.length (fresh w x) := by
  obtain ⟨free,node,slot,kept⟩ := w.pushed (DateRealm.plain realm) (some (millis x))
  exact ⟨h.live.instantiable,HasSlot.read h.live.ctor,free,rfl,⟨node,slot,x.valid⟩,kept⟩

end JsProof.Test262.DateInvalidISO
