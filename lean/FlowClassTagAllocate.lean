import FlowClassTagStorage

/-! Preserve identity when installing internal slots, callbacks
    and proxy links. A revocable proxy allocates a separate handle. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectTag.TagFlow
open Values (Text)
open Objects
open GeneratorMeta (V key str flag num)
open ObjectBox (Brand)
open ObjectLineage (globalId objectParent functionParent)
open Tagging (Slots tagKey)
open Flow.Linear (effect machine sequence fetch insist emit effect_of_implements)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate

def note (event : Event) : Code Unit := .read fun h => .write (record h event) (.done ())

def create (o : Object) (kind := Shape.plain) : Code V :=
  (emit fun h => h.allocate o).bind fun id =>
  .read fun t =>
  .write {t with extra := {t.extra with shapes := (id,kind)::t.extra.shapes}} (.done (.object id))

theorem create_effect (o kind h) : effect (create o kind) h = some (allocate h o kind) := rfl

def register (action : Callback) : Code ObjectId :=
  .read fun h =>
  (create (ObjectBox.functionObject 0) .action).bind fun _ =>
  .read fun t =>
  let id := h.nodes.length
  .write {t with extra := {t.extra with callbacks := (id,action)::t.extra.callbacks}} (.done id)

theorem register_effect (action h) : effect (register action) h = some (closure h action) := rfl

def handler : Option String → Code Object
  | none => .done ordinary
  | some x =>
    (register (.selfRevoke x)).bind fun fn =>
    .done (ordinary.put (key "get") (.fresh (.object fn)))

def handle (proxy : ObjectId) : Code V :=
  (register (.revoke proxy)).bind fun fn =>
  let obj := (ordinary.put (key "proxy") (.fresh (.object proxy))).put
    (key "revoke") (.fresh (.object fn))
  .read fun v =>
  (create obj).bind fun result => .read fun s =>
  .write {s with extra := {s.extra with handles := v.nodes.length::s.extra.handles}} (.done result)

def proxy (target : ObjectId) (revocable : Bool) (during : Option String) : Code V :=
  (handler during).bind fun obj =>
  .read fun t =>
  (create obj).bind fun _ =>
  .read fun r =>
  (create {} (.proxy (callable r target))).bind fun result =>
  .read fun u =>
  let entry := (r.nodes.length,target,t.nodes.length)
  .write {u with extra := {u.extra with links := entry::u.extra.links}}
    (if !revocable then .done result else handle r.nodes.length)

theorem proxy_effect (target revocable during h) :
    effect (proxy target revocable during) h = some (newProxy h target revocable during) := by
  cases during <;> cases revocable <;> rfl

def object (mode : Boxing.Mode) (v : V) : Code V :=
  (Flow.ObjectWrapper.compile realm mode v).bind fun r =>
    match r.1 with
    | .normal i => .done (.object i)
    | _ => .blocked "Object conversion failed"

theorem object_effect (mode v h) : effect (object mode v) h = objectCall h mode v := by
  rw [object,sequence,Flow.ObjectWrapper.compiled,objectCall]
  cases Boxing.run realm h mode v with
  | none => rfl
  | some pair =>
    dsimp only [Flow.PropertyTransfer.pack,Option.map_some,Option.bind_eq_bind,Option.bind_some]
    cases pair.result <;> rfl

end JsProof.Test262.ObjectTag.TagFlow
