import FlowClassSearchEffectsRealm
import Test262SearchEffectsHeap

/-! Check inherited data and accessors before a write. A deletion
    removes only an own property and retains the prototype link. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SearchEffects.HookFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed)
open Flow.Linear.Commands (receipt)
open Objects.ArraySearch (Request Offset)
open Flow.Linear.Gate (allow found)

def update (i : ObjectId) (k : Key) (v : V) : Code Unit :=
  .read fun h =>
  (Flow.OrdinaryAccess.lookup i k h.nodes.length).bind fun hit =>
  insist (assignable hit) (base.embed (SearchScripts.SearchFlow.update i k v))

theorem update_effect (i k v h) :
    effect (update i k v) h = (write h i k v).map receipt := by
  rw [update,effect,write]
  have read : Reads h (Flow.OrdinaryAccess.lookup i k h.nodes.length)
      (search h i k h.nodes.length) :=
    Flow.Linear.effect_of_implements (Flow.OrdinaryAccess.lookup_iff ..) h
  apply Flow.Linear.Gate.after read
  intro hit
  apply allow
  intro _
  rw [Flow.Linear.Cell.embedded]
  change (effect _ (project h)).map _ = _
  rw [SearchScripts.SearchFlow.update_effect]
  cases SearchScripts.write (project h) i k v <;> rfl

def erase (i : ObjectId) (k : Key) : Code Unit :=
  .read fun h => fetch (h.node i) fun o =>
    insist (!(o.own k).any fun d => !d.configurable) <|
    .write (h.setNode i (o.erase k)) (.done ())

theorem erase_effect (i k h) : effect (erase i k) h = (remove h i k).map receipt := by
  rw [erase,effect,remove]
  apply found
  intro _
  apply allow
  intro _
  rfl

def prototype (name : String) : Code Unit :=
  .read fun h => fetch (SearchEffects.lookup h name) fun
  | .object i => insist (ordinary h i) <|
      .write {h with extra := {h.extra with constructorProto := some i}} (.done ())
  | _ => .blocked "non-object prototype"

theorem prototype_effect (name h) :
    effect (prototype name) h = (setPrototype h name).map receipt := by
  rw [prototype,effect,setPrototype]
  apply found
  intro v
  cases v with
  | object i =>
    apply allow
    intro _
    rfl
  | _ => rfl

def method (a : Term) (kind : HookName) (p : Program) : Code Unit :=
  (term a).bind fun
  | .object i => .read fun t => insist (ordinary t i) <|
      (close (.simple p)).bind fun id => update i kind.key (.object id)
  | _ => .blocked "invalid method base"

theorem method_effect (a kind p h) :
    effect (method a kind p) h = (setMethod h a kind p).map receipt := by
  rw [method,setMethod]
  apply Flow.Linear.Gate.value (term_effect a h)
  intro v t
  cases v with
  | object i =>
    rw [effect]
    apply allow
    intro _
    rw [sequence,close,Flow.Linear.emit_effect]
    exact update_effect ..
  | _ => rfl

end JsProof.Test262.SearchEffects.HookFlow
