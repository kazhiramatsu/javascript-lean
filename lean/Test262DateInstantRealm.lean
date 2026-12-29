import Test262DateInstantProperty
import Test262ConstructorCalls
import Test262DateInstance

/-!
Date.prototype.toTemporalInstant has a distinct function identity. The
Date prototype itself has no [[DateValue]]. Additional intrinsic objects
can follow the fixed roots without changing the lookup proofs.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.DateInstantRealm
open Objects Objects.Dates
open GeneratorMeta (key str)
open IntrinsicOwn (HasSlot Reads)
open DateInstantProperty (method methods)
open TemporalBuiltin (ValueSlot)

abbrev W := World Nat
def fn : ObjectId := 9

def realm :=
  let r := DateRealm.Example.realm
  {r with calls := fun i => r.calls i || i == fn || i == 11}

def proto := (DateRealm.Example.box "getTime" 2).put (key method.key)
  (.data (.object fn) true false true)

def world (tail : List Object) : W :=
  ⟨⟨[TemporalBuiltin.Example.owner 1,proto,{prototype := some 3},
    DateRealm.Example.box "call" 4,{},DateRealm.Example.box "constructor" 6,
    {},{},{},{prototype := some 3},DateRealm.Example.box "constructor" 11,{}] ++ tail,0⟩,
    fun _ => none⟩

def path : Constructors.Path := ⟨"Date",["prototype",method.key]⟩

structure Ready (w : W) : Prop where
  base : DateRealm.Live realm .getTime w
  slot : ValueSlot w.heap realm.proto method.key fn
  function : w.heap.node fn = some {prototype := some realm.functionProto}
  range : ValueSlot w.heap 10 "constructor" 11

variable {w t : W} {i : ObjectId} {e : Epoch}

theorem ready (tail : List Object) : Ready (world tail) := by
  refine ⟨⟨⟨TemporalBuiltin.Example.owner 1,rfl,Object.own_put _ _ _⟩,
    ⟨proto,rfl,?_⟩,⟨{prototype := some 3},rfl,rfl,rfl⟩,
    ⟨DateRealm.Example.box _ _,rfl,Object.own_put _ _ _⟩,rfl,rfl,rfl,
    ⟨DateRealm.Example.box _ _,rfl,Object.own_put _ _ _⟩,rfl⟩,
    ⟨proto,rfl,Object.own_put _ _ _⟩,rfl,⟨DateRealm.Example.box _ _,rfl,Object.own_put _ _ _⟩⟩
  unfold proto
  rw [Object.own_put_other _ (by decide : key Method.getTime.name ≠ key method.key)]
  exact Object.own_put _ _ _

theorem Ready.keep (a : Ready w) (pres : w.extendsHeap t) : Ready t :=
  ⟨a.base.preserved pres,DateRealm.keeps pres a.slot,(pres.2 _ _ a.function).1,
    DateRealm.keeps pres a.range⟩

def Captured (w : W) : Prop :=
  Reads w.heap realm.ctor (key "prototype") (.object realm.proto) ∧
  Reads w.heap realm.proto (key method.key) (.object fn) ∧
  IntrinsicType.typeOf realm.calls (.object fn) = str "function" ∧
  Constructors.Binds methods path.names method

theorem Ready.capture (a : Ready w) : Captured w :=
  ⟨HasSlot.read a.base.ctor,HasSlot.read a.slot,rfl,rfl⟩

def Bound (w : W) (i : ObjectId) : Prop :=
  realm.calls fn = true ∧ ∀ call, Get call w.heap i (key method.key) (.object i) 2
    (.normal (.object fn),w.heap)

theorem Ready.bound (a : Ready w) (live : DateRealm.Holds realm w i e) : Bound w i := by
  obtain ⟨_,node,own⟩ := a.slot
  exact ⟨rfl,fun _ => ⟨_,Search.parent live.node rfl rfl (.own node own),.data⟩⟩

def Loaded (w : W) :=
  realm.calls realm.call = true ∧ ∀ call, Get call w.heap fn (key "call") (.object fn) 2
    (.normal (.object realm.call),w.heap)

theorem Ready.loaded (a : Ready w) : Loaded w := by
  obtain ⟨_,node,own⟩ := a.base.inherited
  exact ⟨rfl,fun _ => ⟨_,Search.parent a.function rfl rfl (.own node own),.data⟩⟩

end JsProof.Test262.DateInstantRealm
