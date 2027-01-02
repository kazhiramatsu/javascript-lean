import FlowLinearIsolate
import FlowClassRegExpSiteWorld
import FlowClassRegExpSiteFlagValue
import Test262RegExpMatchSnapshot

/-! Materialize the valueOf object and place it in the original lastIndex slot. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpMatchSnapshot.SnapshotFlow
open Objects
open Values (Text Datum)
open Flow (Runs)
open Flow.Linear (machine effect sequence isolate expectTrue Confirms)
open RegExpContext.ContextFlow (Plan heapCell allocate_effect)
open RegExpMatch (Site Literal regular literalId)
open RegExpMatch.SpeciesFlow (Handler Handles startWith start_with register register_effect
  record record_result set_effect snapshot SetsUp Returned returned_iff)
open RegExpMatchAll (Matcher)
open StringScripts (World)
open StringScripts.StringFlow (Code V allocate tick tick_effect)
open RegExpExec (lastKey)
open RegExpMatchReject (put)
variable {p : Program} {x : Literal} {b : Body} {h t : World} {d : Datum}
  {a : Action} {q : RegExpMatchAll.Result}

def install (x : Literal) (d : Datum) : Plan (Site Body) :=
  (record [(Conversion.valueOfKey,.method ⟨none,.give (.atom (.datum d))⟩)]).bind fun i =>
  (RegExpMatch.SpeciesFlow.set literalId lastKey (.object i)).bind fun _ =>
    .read fun r => .done (regular x.pattern r)

theorem installed (x d) :
    effect (install x d) x.realm = (indexed x d).map snapshot := by
  rw [install,sequence,record_result,indexed]
  generalize RegExpMatch.fields _ _ = result
  rcases result with _ | ⟨i,h⟩
  · rfl
  dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
  rw [sequence,set_effect]
  dsimp only
  generalize put _ _ _ _ = stored
  cases stored <;> rfl

end JsProof.Test262.RegExpMatchSnapshot.SnapshotFlow
