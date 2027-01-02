import JModelArraySpeciesMethods
import FlowClassSpeciesFlatten

/-! Map invokes the callback closure, retaining its log. Filter and
flatMap use the shared callback code. Flattening checks the mapper
after the length read and before allocating any destination. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.SpeciesPropertyVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence)
open Test262.SpeciesProperties (Constructor Property Store Realm State V Installed)
open Test262.SpeciesScripts.SpeciesFlow (Code ResultCode)

open Test262.SpeciesProperties (Plan)
open Test262.SpeciesScripts.SpeciesFlow (measure measured mapper mapped bounded bounded_iff
  hooks hooks_ok callback callback_effect)
open Flow.ObjectEffect (next chain)

def dispatch (p : Plan) (call : ArrayCallback.Invocation) : ResultCode V :=
  match p.operation with
  | .map n =>
    Flow.Linear.insist (decide (p.callback = some call.callback)) <|
      match call.callback with
      | .object i => .read fun h =>
        .write (SpeciesScripts.note h i call.thisArg call.args) (.done (.normal (SpeciesScripts.index n)))
      | _ => .blocked "invalid callback"
  | _ => callback call

theorem dispatch_effect (p call h) : effect (dispatch p call) h = p.invoke h call := by
  rw [dispatch,SpeciesProperties.Plan.invoke]
  cases p.operation with
  | map n =>
    apply Flow.Linear.Gate.allowed
    intro _
    cases call.callback <;> rfl
  | _ => exact callback_effect _ _

def callbacks (p : Plan) : Flow.Callback.Replacement.Methods SpeciesScripts.State :=
  { hooks with invoke := dispatch p, allocate := allocate p.ctor p.actor }

theorem callback_models (p : Plan) : Flow.Callback.Replacement.Models (callbacks p) p.ops := by
  refine ⟨hooks_ok.base,?_,fun i n => Flow.SpeciesChoice.create_iff (models p.ctor p.actor) i n,
    hooks_ok.create⟩
  intro call h out t
  rw [Flow.Linear.runs_iff,callbacks,dispatch_effect]
  rfl

def flat (p : Plan) : ResultCode V :=
  next (measure p.source) fun len => .read fun h =>
    if p.callback.any (fun fn => !SpeciesScripts.callable h fn) then .done .typeError else
    next (allocate p.ctor p.actor p.source 0) fun dest =>
      Flow.Coercion.transform (bounded (mapper p.source dest p.callback) p.source 0 len)
        (Outcome.map fun _ => Objects.Value.object dest)

theorem flat_ok (p : Plan) :
    Flow.Effect.Implements machine (flat p)
      (fun h => SpeciesProperties.flattenWith p.ops h p.source p.callback) := by
  rw [flat]
  refine chain
    (g := fun len u =>
      if p.callback.any (fun f => !SpeciesScripts.callable u f) then some (.typeError,u)
      else (p.ops.allocate u p.source 0).bind fun created =>
        Outcome.bind created fun dest w =>
          (SpeciesScripts.bounded (SpeciesScripts.mapper p.source dest p.callback) p.source w 0 len).map
            (Outcome.map fun _ => Objects.Value.object dest))
    (measured p.source) ?_
  intro len u a w
  dsimp only
  rw [Runs.read_iff]
  cases p.callback.any (fun f => !SpeciesScripts.callable u f) with
  | true => exact Flow.Effect.Implements.done _
  | false =>
    exact chain ((callback_models p).allocate p.source 0) fun dest =>
      Flow.ObjectEffect.map (bounded_iff (mapped p.source dest p.callback) p.source 0 len)
        (Outcome.map fun _ => Objects.Value.object dest)

def iteration (p : Plan) : ResultCode V :=
  match p.operation with
  | .map _ => Flow.Callback.Replacement.invoke (callbacks p) p.ops (p.request .map) SpeciesScripts.budget
  | .filter => Flow.Callback.Replacement.invoke (callbacks p) p.ops (p.request .filter) SpeciesScripts.budget
  | .flat | .flatMap => flat p

theorem iteration_ok (p : Plan) :
    Flow.Effect.Implements machine (iteration p) p.run := by
  rw [iteration]
  intro h out t
  rw [SpeciesProperties.Plan.run]
  cases p.operation with
  | map _ => exact Flow.Callback.Replacement.invoke_iff (callback_models p) _ _
  | filter => exact Flow.Callback.Replacement.invoke_iff (callback_models p) _ _
  | flat | flatMap => exact flat_ok p

theorem iteration_iff {p : Plan} {h t : Realm} {out : Objects.Completion V} :
    Runs machine (iteration p) h out t ↔ SpeciesProperties.Applied p h (out,t) :=
  (@iteration_ok p h out t).trans SpeciesProperties.run_iff

end JsProof.JSCert.Registered.SpeciesPropertyVM
