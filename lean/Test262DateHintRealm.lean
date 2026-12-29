import Test262DateInstance

/-!
Well-known Symbol.toPrimitive, Date.prototype and the generic built-in
are distinct ordinary descriptors. In particular the method on Date's
prototype is nonwritable. The function inherits Function.prototype.call.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateHintRealm
open Objects Objects.Dates
open GeneratorMeta (key str)
open IntrinsicOwn (Reads HasSlot)

def symbol : SymbolId := 0
def method : ObjectId := 9
def root : ObjectId := 10
def fn : Object := {prototype := some 3}
def realm := {DateRealm.Example.realm with
  calls := fun i => DateRealm.Example.realm.calls i || i == method || i == root}
def owner := ({prototype := some 3} : Object).put (key "prototype")
  (.data (.object 1) false false false)
def proto := (DateRealm.Example.box "getTime" 2).put (.symbol symbol)
  (.data (.object method) false false true)
def symbols := fn.put (key "toPrimitive") (.data (.symbol symbol) false false false)

def world (extra : S) (tail : List Object) : World S :=
  ⟨⟨[owner,proto,fn,DateRealm.Example.box "call" 4,fn,
    DateRealm.Example.box "constructor" 6,fn,{}, {prototype := some 7},fn,symbols] ++ tail,
    extra⟩,fun _ => none⟩

structure Ready (w : World S) : Prop where
  base : DateRealm.Live realm .getTime w
  named : HasSlot w.heap root (key "toPrimitive") (.data (.symbol symbol) false false false)
  member : HasSlot w.heap realm.proto (.symbol symbol) (.data (.object method) false false true)
  function : w.heap.node method = some fn

theorem ready (extra : S) (tail : List Object) : Ready (world extra tail) := by
  refine ⟨⟨⟨owner,rfl,Object.own_put _ _ _⟩,⟨proto,rfl,?_⟩,
    ⟨fn,rfl,rfl,rfl⟩,⟨DateRealm.Example.box _ _,rfl,Object.own_put _ _ _⟩,rfl,rfl,rfl,
    ⟨DateRealm.Example.box _ _,rfl,Object.own_put _ _ _⟩,rfl⟩,
    ⟨symbols,rfl,Object.own_put _ _ _⟩,⟨proto,rfl,Object.own_put _ _ _⟩,rfl⟩
  rw [proto,Object.own_put_other _ (by decide : key Method.getTime.name ≠ Key.symbol symbol)]
  exact Object.own_put _ _ _

variable {S : Type} {w t : World S} {i : ObjectId} {e : Epoch}

theorem Ready.keep (h : Ready w) (ext : w.extendsHeap t) : Ready t :=
  ⟨h.base.preserved ext,DateRealm.keeps ext h.named,DateRealm.keeps ext h.member,
    (ext.2 _ _ h.function).1⟩

def Captured (h : Heap S) : Prop :=
  Reads h realm.ctor (key "prototype") (.object realm.proto) ∧
  Reads h root (key "toPrimitive") (.symbol symbol) ∧
  Reads h realm.proto (.symbol symbol) (.object method) ∧
  IntrinsicType.typeOf realm.calls (.object method) = str "function"

theorem Ready.captured (a : Ready w) : Captured w.heap :=
  ⟨HasSlot.read a.base.ctor,HasSlot.read a.named,HasSlot.read a.member,rfl⟩

def Bound (w : World S) (i : ObjectId) : Prop :=
  Reads w.heap root (key "toPrimitive") (.symbol symbol) ∧
  IntrinsicType.typeOf realm.calls (.object method) = str "function" ∧
  ∀ call, Get call w.heap i (.symbol symbol) (.object i) 2
    (.normal (.object method),w.heap)

theorem Ready.bound (a : Ready w) (obj : DateRealm.Holds realm w i e) : Bound w i := by
  obtain ⟨_,node,own⟩ := a.member
  exact ⟨HasSlot.read a.named,rfl,fun _ =>
    ⟨_,Search.parent obj.node rfl rfl (.own node own),.data⟩⟩

def Loaded (h : Heap S) :=
  realm.calls realm.call = true ∧ ∀ call, Get call h method (key "call") (.object method) 2
    (.normal (.object realm.call),h)

theorem Ready.loaded (a : Ready w) : Loaded w.heap := by
  obtain ⟨_,node,own⟩ := a.base.inherited
  exact ⟨rfl,fun _ => ⟨_,Search.parent a.function rfl rfl (.own node own),.data⟩⟩

def constructorPresent (h : Heap S) :=
  decide (h.node realm.typeProto = some (DateRealm.Example.box "constructor" realm.typeCtor))

theorem thrown {h : Heap S} (ok : constructorPresent h = true) :
    ∃ t, DateRealm.Caught realm ⟨h,fun _ => none⟩ t := by
  have owner := of_decide_eq_true ok
  let u : World S := ⟨h,fun _ => none⟩
  obtain ⟨unused,node,slot,pres⟩ := u.pushed (DateRealm.errorObject realm) none
  have hit := (pres.2 _ _ owner).1
  exact ⟨_,_,rfl,unused,node,slot,fun _ =>
    ⟨_,Search.parent node rfl rfl (.own hit (Object.own_put _ _ _)),.data⟩⟩

end JsProof.Test262.DateHintRealm
