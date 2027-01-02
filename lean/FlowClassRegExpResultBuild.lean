import FlowClassRegExpSubstitutionFile
import Test262RegExpResult

/-! A captured exec result can contain conversion objects or poison accessors. Keep their registries distinct while sharing all object allocations. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpResult.ResultFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State getter proto)
open StringScripts.StringFlow (Code V OutcomeCode fire fires allocate raise)
open StringCast.CastFlow (loadPlan loadPlan_iff)
open RegExpMatch.AccessFlow (path_effect resolves assign assign_effect assigned)
open RegExpProtocol.ProtocolFlow (matcher matcher_models observe observe_iff)
open RegExpArray.ArrayFlow (create create_effect)
open RegExpIterator (functionPrototype)

abbrev Build := Flow.Linear.Code Frame

def env : Flow.Linear.Cell Frame StringCast.Frame where
  get := Frame.env
  put x t := {x with env := t}
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

def heap : Flow.Linear.Cell Frame World where
  get := Frame.heap
  put := Frame.withHeap
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

theorem load_effect (init x) : effect (loadPlan init) x = StringCast.load x init := by
  refine Flow.Linear.effect_of_implements (show Flow.Effect.Implements machine (loadPlan init)
    (fun s => StringCast.load s init) from ?_) x
  intro s v t
  rw [loadPlan_iff]
  refine ⟨?_,StringCast.initialized⟩
  intro ok
  cases ok with
  | datum => rfl
  | object allocated _ _ filled =>
    have got := StringCast.CastFlow.filled_iff.mpr filled
    rw [Flow.Linear.runs_iff,StringCast.CastFlow.fill_effect] at got
    obtain ⟨_,done,eq⟩ := Assign.map_some got
    cases eq
    dsimp only
    rw [StringCast.load,allocated]
    dsimp only
    rw [done]
    rfl

def property : Cell → Build Descriptor
  | .data v => (env.embed (loadPlan v)).bind fun a => .done (.fresh a)
  | .poison => (heap.embed (allocate (proto functionPrototype))).bind fun fn => .read fun x =>
    .write {x with poisons := fn :: x.poisons} (.done (.accessor (some fn) none true true))

theorem property_effect (item x) : effect (property item) x = cell x item := by
  cases item with
  | data v =>
    rw [property,sequence,env.embedded,load_effect,cell]
    change Option.bind ((StringCast.load x.env v).map _) _ = _
    cases StringCast.load x.env v <;> rfl
  | poison => rfl

theorem produced_field {item x d t} (ok : Runs machine (property item) x d t) :
    Produced x item d t := by
  rw [Flow.Linear.runs_iff,property_effect] at ok
  exact produced ok

end JsProof.Test262.RegExpResult.ResultFlow
