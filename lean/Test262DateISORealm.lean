import ObjectDateISO
import Test262DateJSONRealm

/-!
Date.UTC, toISOString and RangeError have distinct identities. The
instance method is inherited. It retains the original Date as receiver.
TypeError and RangeError share the fresh exception protocol while their
prototypes and the constructor identities tested by assert.throws differ.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateISORealm
open Objects Objects.Dates
open GeneratorMeta (key)
open DateHintRealm (fn)
open IntrinsicOwn (HasSlot Reads)

def realm := {DateJSONRealm.realm with
  calls := fun i => DateJSONRealm.realm.calls i || i == 20 || i == 22}
def range := {realm with typeProto := 21, typeCtor := 20}
def owner := DateJSONRealm.put DateHintRealm.owner "UTC" 22

def world (extra : S) (tail : List Object) : World S :=
  let w := DateJSONRealm.world extra (fn::DateRealm.Example.box "constructor" 20::fn::tail)
  {w with heap := w.heap.setNode 0 owner}

structure Ready (w : World S) : Prop where
  base : DateRealm.Live realm .getTime w
  exception : DateRealm.Live range .getTime w
  utc : HasSlot w.heap 0 (key "UTC") (.data (.object 22) true false true)
  iso : HasSlot w.heap 1 ToJSON.isoKey (.data (.object 17) true false true)
  function : w.heap.node 17 = some fn

theorem ready (extra : S) (tail : List Object) : Ready (world extra tail) := by
  have ordinary : DateRealm.Live realm .getTime (world extra tail) :=
    ⟨⟨owner,rfl,rfl⟩,⟨DateJSONRealm.proto,rfl,rfl⟩,⟨fn,rfl,rfl,rfl⟩,
      ⟨DateRealm.Example.box _ _,rfl,Object.own_put _ _ _⟩,rfl,rfl,rfl,
      ⟨DateRealm.Example.box _ _,rfl,Object.own_put _ _ _⟩,rfl⟩
  exact ⟨ordinary,⟨ordinary.ctor,ordinary.method,ordinary.function,ordinary.inherited,
    rfl,rfl,rfl,⟨DateRealm.Example.box _ _,rfl,Object.own_put _ _ _⟩,rfl⟩,
    ⟨owner,rfl,Object.own_put _ _ _⟩,⟨DateJSONRealm.proto,rfl,rfl⟩,rfl⟩

variable {S : Type} {w t : World S} {e : Epoch} {i : ObjectId}

theorem Ready.keep (pre : Ready w) (ext : w.extendsHeap t) : Ready t :=
  ⟨pre.base.preserved ext,pre.exception.preserved ext,DateRealm.keeps ext pre.utc,
    DateRealm.keeps ext pre.iso,(ext.2 _ _ pre.function).1⟩

def Resolves (w : World S) (i : ObjectId) : Prop :=
  realm.calls 17 = true ∧ ∀ call, Get call w.heap i ToJSON.isoKey (.object i) 2
    (.normal (.object 17),w.heap)

theorem Ready.bound (pre : Ready w) (obj : DateRealm.Holds realm w i e) : Resolves w i := by
  obtain ⟨_,node,data⟩ := pre.iso
  exact ⟨rfl,fun _ => ⟨_,Search.parent obj.node rfl rfl (.own node data),.data⟩⟩

def Borrowed (w : World S) : Prop :=
  Reads w.heap 0 (key "prototype") (.object 1) ∧ Reads w.heap 1 ToJSON.isoKey (.object 17) ∧
  realm.calls 17 = true ∧ realm.calls 4 = true ∧
  ∀ call, Get call w.heap 17 (key "call") (.object 17) 2 (.normal (.object 4),w.heap)

theorem Ready.borrowed (pre : Ready w) : Borrowed w := by
  obtain ⟨_,node,data⟩ := pre.base.inherited
  exact ⟨HasSlot.read pre.base.ctor,HasSlot.read pre.iso,rfl,rfl,
    fun _ => ⟨_,Search.parent pre.function rfl rfl (.own node data),.data⟩⟩

theorem errors_distinct : realm.typeCtor ≠ range.typeCtor ∧ realm.typeProto ≠ range.typeProto :=
  ⟨by decide,by decide⟩

end JsProof.Test262.DateISORealm
