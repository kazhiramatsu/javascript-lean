import FlowTemporalBind
import Test262TemporalBrand

/-!
Capture the intrinsic exactly once. A getter is obtained by allocating
the descriptor and reading its "get" property, without invoking it.
Inactive internal-slot entries are cleared on descriptor allocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBrandComposition
open Objects Objects.Temporal TemporalBrand
open GeneratorMeta (V key num str)
open IntrinsicOwn (Reads HasSlot)
open TemporalWorld
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u : World S}
  {r : TemporalBrand.Realm} {s : Site} {strict : Bool} {global : Object}
  {p : TemporalBrand.Program} {v : V} {i : ObjectId}

def descriptor (r : TemporalBrand.Realm) (s : Site) : Code S ObjectId :=
  .action (fun w => do
    let (.normal (.object i),h) ← IntrinsicOwn.getOwnDescriptor w.heap
      (r.prototype s.owner) r.objectProto (key s.property) | none
    return (i,{w with heap := h, internal := fun j => if j = i then none else w.internal j}))
    "missing Temporal getter descriptor"

def capture (r : TemporalBrand.Realm) (s : Site) : Code S Unit :=
  if s.getter then (descriptor r s).bind fun id => slot id (key "get") (.object r.fn)
  else slot (r.prototype s.owner) (key s.property) (.object r.fn)

theorem capture_ok (live : Live r s w) :
    ∃ t, Runs sys (capture r s) w () t ∧ Captured r s w t ∧ w.extendsHeap t := by
  obtain ⟨o,node,own⟩ := live.slot
  unfold Site.field at own
  unfold capture Captured
  cases getter : s.getter with
  | false =>
    rw [getter] at own
    have got := IntrinsicOwn.reads node own
    exact ⟨w,slot_ok got,⟨got,rfl⟩,World.unchanged _⟩
  | true =>
    rw [getter] at own
    let data := TemporalGetter.field r.fn
    let desc := IntrinsicOwn.materialize r.objectProto data
    let u := w.push desc none
    have fresh : IntrinsicOwn.Fresh w.heap u.heap r.objectProto w.heap.nodes.length data :=
      IntrinsicOwn.created _ _ _
    have selected : IntrinsicOwn.getOwnDescriptor w.heap (r.prototype s.owner)
        r.objectProto (key s.property) = some (.normal (.object w.heap.nodes.length),u.heap) := by
      rw [IntrinsicOwn.getOwnDescriptor,node]
      change some (IntrinsicOwn.fromDescriptor w.heap r.objectProto (o.own (key s.property))) = _
      rw [own]
      rfl
    have made : Runs sys (descriptor r s) w w.heap.nodes.length u := by
      apply Runs.action_iff.mpr
      rw [selected]
      rfl
    have got := fresh.read (f := .getter) rfl
    exact ⟨u,Runs.bind made (slot_ok got),
      ⟨_,selected,fresh,(World.push_state w desc none).2.2.1,got⟩,World.push_preserves _ _ _⟩

def resolve (strict : Bool) (global : Object) (r : TemporalBrand.Realm) (s : Site) :
    Code S Unit :=
  seq (slot r.root (key s.owner.name) (.object r.ctor)) <|
  seq (slot r.ctor (key "prototype") (.object (r.prototype s.owner))) <|
  seq (capture r s) <|
  seq (binding strict global s.binding r.fn) <|
    ensure (decide (IntrinsicType.typeOf r.calls (.object r.fn) = str "function"))

theorem resolve_ok (live : Live r s w) :
    ∃ t, Runs sys (resolve strict global r s) w () t ∧ Resolved strict r s w t := by
  have ctor := HasSlot.read live.bare.first
  have proto := HasSlot.read live.bare.second
  obtain ⟨t,captured,proof,pres⟩ := capture_ok (sys := sys) live
  have fn : IntrinsicType.typeOf r.calls (.object r.fn) = str "function" := by
    rw [IntrinsicType.typeOf,live.callable]; rfl
  refine ⟨t,?_,ctor,proto,proof,TemporalBuiltin.bound _ _ _,fn,pres⟩
  exact Runs.bind (slot_ok ctor) (Runs.bind (slot_ok proto)
    (Runs.bind captured (Runs.bind (binding_ok _ _ _ _) (ensure_iff.mpr ⟨decide_eq_true fn,rfl⟩))))

theorem resolve_sound (live : Live r s w) (ran : Runs sys (resolve strict global r s) w () t) :
    Resolved strict r s w t := by
  obtain ⟨_,other,proof⟩ := resolve_ok (sys := sys) (global := global) (strict := strict) live
  cases (deterministic other ran).2
  exact proof

end JsProof.Test262.TemporalBrandComposition
