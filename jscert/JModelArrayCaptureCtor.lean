import JModelArrayCaptureEntry

/-! Ordinary construction returns the receiver unless the body selects
the outer array. The latter selection takes place after publishing
arguments and receiver, using the updated lexical bindings. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.SpeciesCaptureVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence require require_iff)
open Test262.SpeciesCaptures (Realm V Entry slots Operation)
open Test262.SpeciesScripts.SpeciesFlow (Code ResultCode)
open Test262.SpeciesScripts (initial)
variable {p : SpeciesCaptures.Program} {plan : SpeciesCaptures.Plan}
  {h t u : Realm} {n fn self : Nat}

open Test262.SpeciesCaptures (enter record target Constructs)
open SpeciesPropertyVM (prototype prototype_read)
variable {body : SpeciesCaptures.Code} {out : Objects.Completion ObjectId}

def finish (body : SpeciesCaptures.Code) (i : Nat) : ResultCode ObjectId :=
  match body.globals with
  | none => .done (.normal i)
  | some names => .read fun t =>
    fetch (SpeciesScripts.objectNamed t names.existing) fun id => .done (.normal id)

theorem finish_effect (body e t) :
    effect (finish body e.receiver) t =
      (do let id ← target body e t; return (.normal id,t)) := by
  rw [finish,target]
  cases body.globals with
  | none => rfl
  | some names => exact Flow.Linear.Query.Reads.visit fun _ => rfl

def construct (body : SpeciesCaptures.Code) (fn n : Nat) : ResultCode ObjectId :=
  (prototype fn).bind fun proto =>
    (enterCall fn proto n).bind fun pair =>
      (publish body pair.1 pair.2).bind fun _ => finish body pair.1

theorem construct_effect (body fn n h) :
    effect (construct body fn n) h = SpeciesCaptures.construct body h fn n := by
  rw [construct,SpeciesCaptures.construct]
  apply (prototype_read h fn).then_do
  intro proto
  rw [sequence,entry_effect]
  cases enter h fn proto n with
  | mk i args k =>
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,publish_effect]
    cases record body ⟨i,args,k⟩ with
    | none => rfl
    | some t => exact finish_effect body ⟨i,args,k⟩ t

theorem construct_iff :
    Runs machine (construct body fn n) h out t ↔ Constructs body h fn n (out,t) := by
  rw [Flow.Linear.runs_iff,construct_effect,SpeciesCaptures.construct_iff]

theorem captured {id : ObjectId} (ok : Runs machine (construct body fn n) h (.normal id) t) :
    ∃ proto e, SpeciesProperties.objectPrototype h fn = some proto ∧ e = enter h fn proto n ∧
      e.receiver ≠ e.args ∧ t.node e.receiver = some {prototype := some proto} ∧
      SpeciesScripts.lookup t body.args = some (.object e.args) ∧ t.node e.args = some (slots n) ∧
      t.extra.calls = (fn,.object e.receiver,[SpeciesScripts.index n]) :: h.extra.calls ∧
      target body e t = some id :=
  SpeciesCaptures.captured (construct_iff.mp ok)

def methods (plan : SpeciesCaptures.Plan) :
    Flow.SpeciesChoice.Methods SpeciesScripts.State Empty Empty :=
  { SpeciesScripts.SpeciesFlow.methods with
    construct := fun i n =>
      if i = plan.actor then SpeciesCaptureVM.construct plan.code i n
      else .blocked "unexpected species constructor" }

theorem models (plan : SpeciesCaptures.Plan) :
    Flow.SpeciesChoice.Models machine (methods plan) (SpeciesCaptures.species plan.code plan.actor) := by
  refine ⟨SpeciesScripts.SpeciesFlow.models.isArray,SpeciesScripts.SpeciesFlow.models.get,
    SpeciesScripts.SpeciesFlow.models.fresh,?_⟩
  intro i n h out t
  rw [Flow.Linear.runs_iff]
  dsimp only [methods,SpeciesCaptures.species]
  by_cases yes : i = plan.actor
  · rw [ite_eq_left yes,ite_eq_left yes,construct_effect]
  · rw [ite_eq_right yes,ite_eq_right yes]
    rfl

def allocate (plan : SpeciesCaptures.Plan) (source n : Nat) : ResultCode ObjectId :=
  Flow.SpeciesChoice.create (methods plan) (SpeciesCaptures.species plan.code plan.actor) source n

end JsProof.JSCert.Registered.SpeciesCaptureVM
