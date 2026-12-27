import Test262TemporalBrandRead

/-!
The intrinsic lookup starts in the Temporal namespace. A getter capture
creates a descriptor object and reads its "get" field. It never executes
the getter. A method capture performs the normal own property read.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalBrand
open Objects Objects.Temporal
open GeneratorMeta (V key str num flag ascii)
open IntrinsicOwn (Reads HasSlot)

structure Realm where
  root : ObjectId
  objectProto : ObjectId
  arrayProto : ObjectId
  ctor : ObjectId
  prototype : Family → ObjectId
  fn : ObjectId
  calls : IntrinsicType.Callability

variable {S : Type} {r : Realm} {s : Site} {w t u : World S}

structure Bare (r : Realm) (s : Site) (w : World S) : Prop where
  first : TemporalBuiltin.ValueSlot w.heap r.root s.owner.name r.ctor
  second : TemporalBuiltin.PrototypeSlot w.heap r.ctor (r.prototype s.owner)
  prototype : ∃ o, w.heap.node (r.prototype s.owner) = some o
  ctorSlot : w.internal r.ctor = none
  prototypeSlot : w.internal (r.prototype s.owner) = none

theorem keeps {i k d} (pres : w.extendsHeap t) (own : HasSlot w.heap i k d) :
    HasSlot t.heap i k d := by
  obtain ⟨o,node,slot⟩ := own
  exact ⟨o,(pres.2 i o node).1,slot⟩

theorem Bare.preserved (pre : Bare r s w) (pres : w.extendsHeap t) : Bare r s t := by
  obtain ⟨o,node⟩ := pre.prototype
  obtain ⟨fn,found,_⟩ := pre.second
  obtain ⟨new,eq⟩ := pres.2 _ _ node
  exact ⟨keeps pres pre.first,keeps pres pre.second,⟨o,new⟩,
    (pres.2 _ _ found).2.trans pre.ctorSlot,eq.trans pre.prototypeSlot⟩

structure Live (r : Realm) (s : Site) (w : World S) : Prop where
  bare : Bare r s w
  slot : HasSlot w.heap (r.prototype s.owner) (key s.property) (s.field r.fn)
  callable : r.calls r.fn = true

def Captured (r : Realm) (s : Site) (w t : World S) : Prop :=
  let i := r.prototype s.owner
  let k := key s.property
  if s.getter then
    ∃ j, IntrinsicOwn.getOwnDescriptor w.heap i r.objectProto k =
      some (.normal (.object j),t.heap) ∧
      IntrinsicOwn.Fresh w.heap t.heap r.objectProto j (TemporalGetter.field r.fn) ∧
      t.internal j = none ∧ Reads t.heap j (key "get") (.object r.fn)
  else
    Reads w.heap i k (.object r.fn) ∧ t = w

def Resolved (strict : Bool) (r : Realm) (s : Site) (w t : World S) : Prop :=
  Reads w.heap r.root (key s.owner.name) (.object r.ctor) ∧
  Reads w.heap r.ctor (key "prototype") (.object (r.prototype s.owner)) ∧
  Captured r s w t ∧ TemporalBuiltin.Bound strict s.binding r.fn ∧
  IntrinsicType.typeOf r.calls (.object r.fn) = str "function" ∧ w.extendsHeap t

theorem captured (ok : Live r s w) : ∃ t, Captured r s w t ∧ w.extendsHeap t := by
  obtain ⟨o,node,own⟩ := ok.slot
  unfold Site.field at own
  cases getter : s.getter with
  | false =>
    rw [getter] at own
    refine ⟨w,?_,World.unchanged _⟩
    unfold Captured
    rw [getter]
    exact ⟨IntrinsicOwn.reads node own,rfl⟩
  | true =>
    rw [getter] at own
    let data := TemporalGetter.field r.fn
    let desc := IntrinsicOwn.materialize r.objectProto data
    let t := w.push desc none
    refine ⟨t,?_,World.push_preserves _ _ _⟩
    unfold Captured
    rw [getter]
    have fresh : IntrinsicOwn.Fresh w.heap t.heap r.objectProto w.heap.nodes.length data :=
      IntrinsicOwn.created _ _ _
    refine ⟨w.heap.nodes.length,?_,fresh,(World.push_state w desc none).2.2.1,
      fresh.read (f := .getter) rfl⟩
    rw [IntrinsicOwn.getOwnDescriptor,node]
    change some (IntrinsicOwn.fromDescriptor w.heap r.objectProto (o.own (key s.property))) = _
    rw [own]
    rfl

theorem resolved (strict : Bool) (ok : Live r s w) : ∃ t, Resolved strict r s w t := by
  obtain ⟨t,cap,pres⟩ := captured ok
  refine ⟨t,HasSlot.read ok.bare.first,HasSlot.read ok.bare.second,cap,
    TemporalBuiltin.bound _ _ _,?_,pres⟩
  rw [IntrinsicType.typeOf,ok.callable]
  rfl

end JsProof.Test262.TemporalBrand
