import FlowClassStringPoisonInvoke

/-! All commands operate on the same captured environment. Resetting
    ordinary callback counts does not erase evidence of a poisoned conversion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPoison.PoisonFlow
open Objects
open Values (Text)
open Flow.Linear (effect sequence machine fetch expectTrue Confirms)
open StringScripts (State World Expected proto)
open StringScripts.StringFlow (Code OutcomeCode V allocate)
open StringFlags.FlagFlow (definePlan define_plan_iff allocation expect expect_iff)
open RegExpClosures.ClosureFlow (fetch_iff)

def row : Statement → ProgramCode Unit
  | .protect text => (loadPlan (poison text)).bind fun p => .read fun t =>
    .write {t with poison := some p} (.done ())
  | .bind name literal => (loadPlan literal).bind fun i => .read fun t =>
    .write {t with names := (name,i) :: t.names} (.done ())
  | .define name k a => .read fun s => fetch (s.ref name) fun i => realm.embed (definePlan i k a)
  | .overwrite name entries => .read fun s => fetch (s.ref name) fun i => change i entries
  | .assertThrows name e => invokePlan name e
  | .reset => .read fun s => .write (s.put (reset s.heap)) (.done ())
  | .capture d => .read fun s => .write {s with realm.scope.captured := d} (.done ())
  | .count n => .read fun s => expectTrue (decide (s.heap.extra.count "called" = n))

theorem row_iff {s x t} : Flow.Runs machine (row x) s () t ↔ Step s x t := by
  constructor
  · intro ran
    cases x with
    | protect =>
      obtain ⟨_,_,loaded,done⟩ := Flow.Runs.bind_iff.mp ran
      cases Flow.Runs.write_iff.mp (Flow.Runs.read_iff.mp done)
      exact .protect (load_iff.mp loaded)
    | bind =>
      obtain ⟨_,_,loaded,done⟩ := Flow.Runs.bind_iff.mp ran
      cases Flow.Runs.write_iff.mp (Flow.Runs.read_iff.mp done)
      exact .bind (load_iff.mp loaded)
    | define =>
      obtain ⟨_,id,put⟩ := fetch_iff.mp (Flow.Runs.read_iff.mp ran)
      obtain ⟨_,set,rfl⟩ := realm.frame.mp put
      exact .define id (define_plan_iff.mp set)
    | overwrite =>
      obtain ⟨_,id,put⟩ := fetch_iff.mp (Flow.Runs.read_iff.mp ran)
      exact .overwrite id (overwrite_iff.mp put)
    | assertThrows => exact .check (invoked_iff.mp ran)
    | reset => cases Flow.Runs.write_iff.mp (Flow.Runs.read_iff.mp ran); exact .reset
    | capture => cases Flow.Runs.write_iff.mp (Flow.Runs.read_iff.mp ran); exact .capture
    | count =>
      rw [row,Flow.Runs.read_iff] at ran
      obtain ⟨eq,rfl⟩ := (Confirms.test ..).run.mp ran
      exact .count (of_decide_eq_true eq)
  intro ok
  cases ok with
  | protect made | bind made =>
    exact .bind (load_iff.mpr made) (Flow.Runs.read_iff.mpr (Flow.Runs.write_iff.mpr .done))
  | define id set =>
    exact Flow.Runs.read_iff.mpr (fetch_iff.mpr ⟨_,id,
      realm.frame.mpr ⟨_,define_plan_iff.mpr set,rfl⟩⟩)
  | overwrite id set => exact Flow.Runs.read_iff.mpr (fetch_iff.mpr ⟨_,id,overwrite_iff.mpr set⟩)
  | check seen => exact invoked_iff.mpr seen
  | reset | capture => exact Flow.Runs.read_iff.mpr (Flow.Runs.write_iff.mpr .done)
  | count eq => exact Flow.Runs.read_iff.mpr ((Confirms.test ..).run.mpr ⟨decide_eq_true eq,rfl⟩)

theorem reset_keeps {s t} (step : Flow.Runs machine (row .reset) s () t) :
    t.heap.extra.count "poisoned" = s.heap.extra.count "poisoned" := by
  cases row_iff.mp step
  exact survives _

end JsProof.Test262.StringPoison.PoisonFlow
