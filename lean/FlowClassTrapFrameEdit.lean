import FlowClassTrapFrameSlot
import FlowClassPrototypeWalk
import FlowClassLinearFallback

/-! Write either a local or an outer cell. A trap changing the target's
    prototype runs the ordinary cycle check before publishing its heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.ProxyCall.TrapFlow
open Objects
open GeneratorMeta (V Store key flag num)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)

open Flow.Linear.Gate (allow found after)

def storeSlot : Flow.Linear.Cell Frame StoreState where
  get := Frame.store
  put f s := {f with store := s}
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

def outer (x : String) (a : Term) : Body Unit :=
  .read fun f => insist (lookup f.locals x).isNone <|
  (term f a).bind fun v => storeSlot.embed (assign x v)

theorem outer_effect (x a f) : effect (outer x a) f = (assignOuter f x a).map receipt := by
  rw [outer,effect,assignOuter]
  apply allow
  intro _
  apply after (term_read f f a)
  intro v
  rw [Flow.Linear.Cell.embedded,assign_effect]
  change ((f.store.assign x v).map receipt).map _ = _
  cases f.store.assign x v <;> rfl

def localWrite (x : String) (a : Term) : Body Unit :=
  .read fun f => (term f a).bind fun v =>
  fetch (change f.locals x v) fun env => .write {f with locals := env} (.done ())

theorem local_effect (x a f) : effect (localWrite x a) f = (writeHere f x a).map receipt := by
  rw [localWrite,effect,writeHere]
  apply after (term_read f f a)
  intro v
  apply found
  intro env
  rfl

def parent (x y : String) : Body Unit :=
  .read fun f => fetch (f.target x) fun _ =>
  fetch (f.owner y) fun id =>
  fetch (f.store.ordinary id) fun base =>
  insist (base.prototype.isNone || base.prototype == some 0) <|
  (isolate f.store.heap (Flow.PrototypeGraph.set f.store.target (some id))).bind fun
  | (.normal true,h) => .write {f with store := {f.store with heap := h}} (.done ())
  | _ => .blocked "target reparenting failed"

theorem parent_effect (x y f) : effect (parent x y) f = (changeParent f x y).map receipt := by
  rw [parent,effect,changeParent]
  apply found
  intro _
  apply found
  intro id
  apply found
  intro base
  apply allow
  intro _
  apply after (show Reads f _ _ from
    (Flow.Linear.isolate_eq ..).trans
      (congrArg (Option.map fun r => (r,f))
        (Flow.Linear.effect_of_implements (Flow.PrototypeGraph.set_iff ..) _)))
  rintro ⟨out,t⟩
  cases out with
  | normal b => cases b <;> rfl
  | _ => rfl

end JsProof.Test262.ProxyCall.TrapFlow
