import FlowClassInheritedStart

/-! Replace the constructor prototype by an Array, read it back, then
    allocate an ordinary receiver whose internal prototype is that Array. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.InheritedScripts.InheritFlow
open Objects CallbackScripts
open Flow (Runs)
open Flow.Linear (effect sequence emit insist fetch)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (allow found given receiving changed)
open Flow.Linear.Commands (receipt)

def fire : Flow.OrdinaryAccess.Dispatcher CallbackScripts.State Empty Empty :=
  fun _ _ _ => .done .typeError

theorem dispatches : Flow.OrdinaryAccess.Dispatches Flow.Linear.machine fire noCalls :=
  fun _ _ _ => Flow.Effect.Implements.done (Objects.Completion.typeError (A := V))

def replaceProto (p : ObjectId) : Code (Objects.Completion Bool) :=
  .read fun h => Flow.OrdinaryAccess.set fire ctor protoKey (.object p) (.object ctor) h.nodes.length

theorem replaced (p h) : effect (replaceProto p) h = replace h p := by
  rw [replaceProto,effect]
  exact Flow.Linear.effect_of_implements
    (Flow.OrdinaryAccess.set_iff dispatches ctor protoKey (.object p) (.object ctor) h.nodes.length) h

def readProto : Code (Objects.Completion V) :=
  .read fun h => Flow.OrdinaryAccess.get fire ctor protoKey (.object ctor) h.nodes.length

theorem readProto_effect (h) : effect readProto h = lookupProto h := by
  rw [readProto,effect]
  exact Flow.Linear.effect_of_implements
    (Flow.OrdinaryAccess.get_iff dispatches ctor protoKey (.object ctor) h.nodes.length) h

def create (p : ObjectId) : Code Unit :=
  (replaceProto p).bind fun
  | .normal true => readProto.bind fun
    | .normal (.object actual) => .read fun ready =>
      insist (decide (p = actual)) <|
      insist (decide (brand ready (.object actual) = some (.normal true))) <|
      (allocate {prototype := some actual}).bind fun i => .read fun fresh =>
        insist (decide (brand fresh (.object i) = some (.normal false))) <|
        save "f" (.object i)
    | _ => .blocked "prototype was not an object"
  | _ => .blocked "prototype replacement failed"

theorem create_effect (p h) : effect (create p) h = (construct h p).map receipt := by
  rw [create,construct]
  apply Flow.Linear.Gate.value (replaced p h)
  intro status t
  match status with
  | .normal true =>
    apply Flow.Linear.Gate.value (readProto_effect t)
    intro result ready
    match result with
    | .normal (.object actual) =>
      rw [effect]
      apply given
      intro _
      apply given
      intro _
      rw [sequence]
      dsimp only [allocate,emit,Flow.Linear.effect,Option.bind_eq_bind,Option.bind_some]
      apply given
      intros
      rfl
    | .normal (.primitive _) | .normal (.symbol _) | .typeError | .throwValue _ => rfl
  | .normal false | .typeError | .throwValue _ => rfl

theorem created {p h t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (create p) h)
      (Flow.VM.start (.done ()) t) ↔ Created h p t :=
  Flow.VM.execution_iff.trans ((Flow.Linear.Commands.exact_run (create_effect p h)).trans
    construct_iff)

def setup (p : Program) : Code Table :=
  declare.bind fun _ => (declarations [] (p.items.filterMap plain)).bind fun fs =>
  (SearchEffects.HookFlow.input p.prototype).bind fun
  | .object i => (create i).bind fun _ => .done fs
  | _ => .blocked "prototype expression returned a primitive"

theorem setup_effect (p) : effect (setup p) initial = bootstrap p := by
  rw [setup,sequence,declared_effect,bootstrap]
  apply receiving (declarations_effect [] declared (p.items.filterMap plain))
  intro fs h
  apply receiving (SearchEffects.HookFlow.input_effect p.prototype h)
  intro v t
  cases v with
  | object i =>
    apply changed (create_effect i t)
    intro _
    rfl
  | _ => rfl

def Started (p : Program) (functions : Table) (h : Realm) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (setup p) initial)
    (Flow.VM.start (.done functions) h)

theorem started_iff {p functions h} : Started p functions h ↔ Prepared p functions h := by
  rw [Started,Flow.Linear.trace_iff,setup_effect,bootstrap_iff]

end JsProof.Test262.InheritedScripts.InheritFlow
