import Test262ErrorFamilyAllocation
import ObjectHasInstanceWalk
import Test262UriCodec

/-!
The new URIError has the original realm's prototype. OrdinaryHasInstance reads that prototype and walks the actual allocated object. No message equality is assumed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriReject
open JsProof.Values
open UriCodec (Mode escape Malformed)

open JsProof.Objects
open ErrorFamily (World Family Message errorObject)
open GeneratorMeta (key)
abbrev native := Family.uri

structure Ready (h : World) : Prop where
  ctor : h.heap.node native.ctor = some native.constructorObject
  proto : h.heap.node native.proto = some native.prototypeObject
  call : h.role native.ctor = .base native

theorem ready (helpers : GeneratorMeta.Helpers) : Ready {helpers := helpers} :=
  ⟨rfl,rfl,rfl⟩

def readParent : HasInstance.Read Unit := fun h i => do
  let obj ← h.node i
  return (.normal obj.prototype,h)

def ops (h : World) : HasInstance.Ops Unit where
  callable := fun _ i => (h.role i).callable
  target := fun _ _ => none
  delegate := fun _ _ _ => none
  prototype := fun t i => do
    let v ← ({ h with heap := t } : World).data i (key "prototype")
    return (.normal v,t)
  walk := fun t v p => HasInstance.follow readParent p 1 t v

def instanceOf (h : World) (v : Objects.Value) :=
  HasInstance.ResultOf (ops h) h.heap (.object native.ctor) v (.normal true,h.heap)

theorem prototype (ok : Ready h) :
    h.data native.ctor (key "prototype") = some (.object native.proto) := by
  change (do
    let some ⟨_,.data v _ _ _⟩ ← search h.heap native.ctor (key "prototype") 12 | none
    return v) = _
  rw [search,ok.ctor]
  rfl

theorem read (ok : Ready h) (call : Calls Unit) :
    Get call h.heap native.ctor (key "prototype") (.object native.ctor) 12
      (.normal (.object native.proto),h.heap) :=
  ErrorFamily.data_get (prototype ok) call

theorem caught (ok : Ready h) (node : h.heap.node i = some (errorObject native.proto msg)) :
    instanceOf h (.object i) := by
  apply HasInstance.run_iff.mp
  have parent : (ops h).prototype h.heap native.ctor = some (.normal (.object native.proto),h.heap) := by
    change (do
      let v ← h.data native.ctor (key "prototype")
      return (Completion.normal v,h.heap)) = _
    rw [prototype ok]
    rfl
  have route :
      HasInstance.route (ops h) h.heap (.object native.ctor) (.object i) = .inspect native.ctor i := by
    change (if (h.role native.ctor).callable then HasInstance.Route.inspect native.ctor i else .stop) = _
    rw [ok.call]
    rfl
  rw [HasInstance.run,route]
  change ((ops h).prototype h.heap native.ctor).bind _ = _
  rw [parent]
  have atNode : readParent h.heap i = some (.normal (some native.proto),h.heap) := by
    rw [readParent,node]
    rfl
  change HasInstance.follow readParent native.proto 1 h.heap i = _
  rw [HasInstance.follow,atNode]
  rfl

theorem Ready.build (ok : Ready h) (msg : Message) :
    Ready (h.build native.proto msg).2 := by
  let o := errorObject native.proto msg
  have fresh : native.ctor ≠ (h.fresh .instanceData o).1 :=
    GeneratorMeta.different_nodes ok.ctor (h.heap.allocate_fresh o)
  exact ⟨Heap.allocate_preserves ok.ctor o,Heap.allocate_preserves ok.proto o,
    (ErrorFamily.fresh_other h _ _ fresh).trans ok.call⟩

theorem trap (ok : Ready h) (msg : Message) :
    let (value,t) := h.build native.proto msg
    Ready t ∧ instanceOf t value ∧
      ∃ id, value = .object id ∧ h.heap.node id = none ∧ t.heap.node id = some (errorObject native.proto msg) := by
  obtain ⟨i,eq,fresh,node,_⟩ := ErrorFamily.built h native.proto msg
  have st := ok.build msg
  refine ⟨st,?_,i,eq,fresh,node⟩
  rw [eq]
  exact caught st node

end JsProof.Test262.UriReject
