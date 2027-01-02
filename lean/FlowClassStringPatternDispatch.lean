import FlowClassNormalResult
import FlowClassRegExpSharedEngine
import FlowClassRegExpMatchInvoke
import FlowClassRegExpQuery
import Test262StringPatternFrame

/-! Dispatch a symbol search or match through the intrinsic slot of an
    actual pattern instance. Only the flag reader differs. Both paths
    use standard receiver conversion and the builtin exec schedule. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPattern.PatternFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine fetch effect sequence insist expectTrue Confirms)
open Flow.NormalResult (require require_iff)
open Values (Text Datum)
open StringScripts (State World operations)
open StringScripts.StringFlow (V Code OutcomeCode get fire fires basic basic_effect)
open RegExpMatch.AccessFlow (path path_effect resolves check_effect checked)
open RegExpProtocol (Instance)

abbrev base : Flow.PatternActions.Methods State Empty Empty :=
  ⟨StringScripts.StringFlow.methods,fire,fire⟩

abbrev ops := {RegExpThrow.ops [] with strings := operations}

theorem base_models : Flow.PatternActions.Models machine base ops :=
  ⟨StringScripts.StringFlow.models,fires,fires⟩

def engine (r : Instance) :=
  Flow.PatternProtocol.install base ops r.context.slots StringMatchIterator.builtinExec

theorem engine_models (r) :
    Flow.PatternProtocol.Models machine (engine r) (library r) :=
  Flow.PatternProtocol.installed base_models r.context.slots StringMatchIterator.builtinExec

def matcher (r : Instance) :=
  { engine r with getter := StringFlags.FlagFlow.handler (RegExpMatches.scope (some r)) }

theorem matcher_models (r) :
    Flow.PatternProtocol.Models machine (matcher r) (matchesOps r).exec :=
  ⟨(engine_models r).conversion,StringFlags.FlagFlow.handles _,
    (engine_models r).builtin⟩

def invokePlan (m : Method) (r : Instance) (arg : V) : OutcomeCode V :=
  (RegExpMatch.AccessFlow.check (symbol m r)).bind fun _ =>
    let recv := Objects.Value.object r.context.id
    match m with
    | .search => Flow.QuerySchedule.invoke (engine r) fire (library r) recv arg
    | .matching => Flow.MatchSchedule.invoke (matcher r) fire (matchesOps r) recv arg

theorem invoked_iff {m r arg h out t} :
    Runs machine (invokePlan m r arg) h out t ↔ Invoked m r h arg (out,t) := by
  rw [invokePlan.eq_def,Runs.bind_iff,Invoked.eq_def]
  constructor
  · rintro ⟨_,u,found,ran⟩
    obtain ⟨selected,rfl⟩ := (check_effect ..).run.mp found
    refine ⟨checked.mp selected,?_⟩
    cases m with
    | search => exact (Flow.QuerySchedule.invoked (engine_models r) fires).mp ran
    | matching => exact (Flow.MatchSchedule.invoked (lib := matchesOps r)
        (matcher_models r) fires).mp ran
  rintro ⟨read,exec⟩
  refine ⟨(),h,(check_effect ..).run.mpr ⟨checked.mpr read,rfl⟩,?_⟩
  cases m with
  | search => exact (Flow.QuerySchedule.invoked (engine_models r) fires).mpr exec
  | matching => exact (Flow.MatchSchedule.invoked (lib := matchesOps r)
      (matcher_models r) fires).mpr exec

end JsProof.Test262.StringPattern.PatternFlow
