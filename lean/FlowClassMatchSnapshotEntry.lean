import FlowClassMatchSnapshotIndex

/-! The alternate setup clears the log and initializes locals before the constructor is installed. -/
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

def setup (x : Literal) : Action → Plan (Site Body)
  | .cached first _ => install x first
  | .capture b _ =>
    if b.returned.valid then
      .read fun r =>
        .write {r with heap := RegExpExecArguments.reset r.heap b.slots} (register x.pattern b)
    else .blocked "invalid constructor literal"

theorem setup_effect (x a) :
    effect (setup x a) x.realm = (prepare x a).map snapshot := by
  cases a with
  | cached d _ => exact installed x d
  | capture b _ =>
    rw [setup,prepare]
    cases valid : b.returned.valid with
    | false => rfl
    | true =>
      rw [ite_eq_left rfl,ite_eq_left rfl,effect,effect,register_effect]
      rfl

def init (x : Literal) (a : Action) := startWith x (setup x a)

theorem prepared (x a) : SetsUp (init x a) (prepare x a) := start_with (setup_effect x a)

end JsProof.Test262.RegExpMatchSnapshot.SnapshotFlow
