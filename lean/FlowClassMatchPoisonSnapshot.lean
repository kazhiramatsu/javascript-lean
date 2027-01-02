import FlowClassMatchPoisonRead

/-! The getter probe can allocate or throw without contaminating the actual iterator heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpMatchPoison.PoisonFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence isolate expectTrue Confirms)
open RegExpContext.ContextFlow (Plan heapCell allocate_effect)
open RegExpMatch (Site Literal)
open RegExpMatch.SpeciesFlow (Handler Handles startWith register direct Returned returned_iff)
open RegExpMatchAll (Matcher)
open StringScripts (World)
open StringScripts.StringFlow (Code V)
open StringFlags.FlagFlow (definePlan define_effect)
open RegExpFlags (Flag)
open RegExpCoercion.CoerceFlow (native native_iff)
open RegExpMatchError.ErrorFlow (expect expect_iff)
variable {p : Program} {site : Site Return} {h t : World} {i : ObjectId}
  {f : Flag} {q : RegExpMatchAll.Result}

def counterfactual (site : Site Return) (i : ObjectId) (f : Flag) : Code Unit :=
  .read fun h => (isolate h (probe site i f)).bind fun _ => .done ()

theorem counterfactual_iff :
    Runs machine (counterfactual site i f) h () t ↔ Dormant site h i f ∧ t = h := by
  constructor
  · intro run
    cases run with
    | read next =>
      obtain ⟨⟨_,w⟩,_,seen,last⟩ := Runs.bind_iff.mp next
      obtain ⟨tested,rfl⟩ := Flow.Linear.isolate_iff.mp seen
      cases last
      exact ⟨probe_iff.mp ⟨w,tested⟩,rfl⟩
  rintro ⟨seen,rfl⟩
  obtain ⟨_,tested⟩ := probe_iff.mpr seen
  exact .read (.bind (Flow.Linear.isolate_iff.mpr ⟨tested,rfl⟩) .done)

def captured (p : Program) (q : RegExpMatchAll.Result) : Code Unit :=
  (expectTrue (decide (q.observed = p.source.flags))).bind fun _ =>
  (expectTrue (decide (q.matcher.pattern = some p.produce.literal.pattern.source))).bind fun _ =>
    expectTrue (decide (q.matcher.flags = some p.produce.literal.flags))

theorem captured_iff :
    Runs machine (captured p q) h () t ↔ q.observed = p.source.flags ∧
      q.matcher.pattern = some p.produce.literal.pattern.source ∧
      q.matcher.flags = some p.produce.literal.flags ∧ t = h := by
  constructor
  · intro run
    obtain ⟨_,_,a,tail⟩ := Runs.bind_iff.mp run
    obtain ⟨one,rfl⟩ := (Confirms.test ..).run.mp a
    obtain ⟨_,_,b,c⟩ := Runs.bind_iff.mp tail
    obtain ⟨two,rfl⟩ := (Confirms.test ..).run.mp b
    obtain ⟨three,rfl⟩ := (Confirms.test ..).run.mp c
    exact ⟨of_decide_eq_true one,of_decide_eq_true two,of_decide_eq_true three,rfl⟩
  rintro ⟨one,two,three,rfl⟩
  exact .bind ((Confirms.test ..).run.mpr ⟨decide_eq_true one,rfl⟩)
    (.bind ((Confirms.test ..).run.mpr ⟨decide_eq_true two,rfl⟩)
      ((Confirms.test ..).run.mpr ⟨decide_eq_true three,rfl⟩))

end JsProof.Test262.RegExpMatchPoison.PoisonFlow
