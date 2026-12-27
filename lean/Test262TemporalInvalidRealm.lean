import Test262TemporalInvalidProgram
import Test262TemporalBrandArgument

/-!
The intrinsic method and the constructor are resolved in the same
realm as the exception. Test262's assert.throws checks the constructor
property of the thrown value. A fresh ordinary exception has no such own
property, so this is an inherited Get, with the exception as receiver.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalInvalid
open Objects Objects.Temporal
open GeneratorMeta (V key)
open IntrinsicOwn (HasSlot Reads)

structure Realm extends TemporalBrand.Realm where
  rangeProto : ObjectId
  rangeCtor : ObjectId

variable {S : Type} {w t : World S} {r : Realm} {s : Site}

def holder (r : Realm) (s : Site) : ObjectId :=
  if s.op.proto then r.prototype s.family else r.ctor

structure Live (r : Realm) (s : Site) (w : World S) : Prop where
  first : TemporalBuiltin.ValueSlot w.heap r.root s.family.name r.ctor
  second : TemporalBuiltin.PrototypeSlot w.heap r.ctor (r.prototype s.family)
  method : TemporalBuiltin.ValueSlot w.heap (holder r s) s.op.name r.fn
  callable : r.calls r.fn = true
  error : TemporalBuiltin.ValueSlot w.heap r.rangeProto "constructor" r.rangeCtor

theorem Live.preserved (pre : Live r s w) (pres : w.extendsHeap t) : Live r s t :=
  ⟨TemporalBrand.keeps pres pre.first,TemporalBrand.keeps pres pre.second,
   TemporalBrand.keeps pres pre.method,pre.callable,TemporalBrand.keeps pres pre.error⟩

theorem Live.resolved (strict : Bool) (pre : Live r s w) :
    TemporalBuiltin.Resolved strict w.heap r.root r.fn s.target := by
  apply TemporalBuiltin.resolved
  have found := pre.method
  unfold Site.target
  unfold holder at found
  cases b : s.op.proto with
  | true => rw [b] at found; exact .member pre.first pre.second found
  | false => rw [b] at found; exact .method pre.first found

def rangeObject (r : Realm) : Object := {prototype := some r.rangeProto}

def raiseRange (r : Realm) (w : World S) : Objects.Completion V × World S :=
  (.throwValue (.object w.heap.nodes.length),w.push (rangeObject r) none)

def Caught (r : Realm) (w t : World S) : Prop :=
  ∃ i, raiseRange r w = (.throwValue (.object i),t) ∧
    w.heap.node i = none ∧ t.heap.node i = some (rangeObject r) ∧
    t.internal i = none ∧
    ∀ call, Get call t.heap i (key "constructor") (.object i) 2
      (.normal (.object r.rangeCtor),t.heap)

theorem caught (pre : Live r s w) : ∃ t, Caught r w t ∧ w.extendsHeap t := by
  obtain ⟨fresh,node,slot,pres⟩ := World.push_state w (rangeObject r) none
  obtain ⟨o,base,own⟩ := (pre.preserved pres).error
  refine ⟨_,⟨_,rfl,fresh,node,slot,?_⟩,pres⟩
  intro call
  exact ⟨_,Search.parent node rfl rfl (.own base own),Objects.Read.data⟩

namespace Example

def realm : Realm :=
  ⟨⟨0,1,2,3,fun _ => 4,5,fun i => i == 3 || i == 5 || i == 7⟩,6,7⟩

def box (k : String) (i : ObjectId) : Object :=
  TemporalBuiltin.Example.box k i

def ctor (s : Site) : Object :=
  let c := TemporalBuiltin.Example.owner 4
  if s.op.proto then c else c.put (key s.op.name) (.data (.object 5) true false true)

def world (s : Site) : World Unit :=
  ⟨⟨[box s.family.name 3,{}, {},ctor s,box s.op.name 5,{},box "constructor" 7,{}],()⟩,
    fun _ => none,0⟩

theorem distinct (op : Op) : key "prototype" ≠ key op.name := by
  cases op <;> decide

theorem live (s : Site) : Live realm s (world s) := by
  refine ⟨⟨box _ _,rfl,Object.own_put _ _ _⟩,⟨ctor s,rfl,?_⟩,?_,rfl,
    ⟨box _ _,rfl,Object.own_put _ _ _⟩⟩
  · unfold ctor
    cases h : s.op.proto with
    | true => rfl
    | false =>
      change (Object.put _ _ _).own (key "prototype") = _
      rw [Object.own_put_other _ (distinct s.op)]
      rfl
  · unfold holder
    cases h : s.op.proto with
    | true => exact ⟨box _ _,rfl,Object.own_put _ _ _⟩
    | false =>
      refine ⟨ctor s,rfl,?_⟩
      rw [ctor,h]
      exact Object.own_put _ _ _

end Example
end JsProof.Test262.TemporalInvalid
