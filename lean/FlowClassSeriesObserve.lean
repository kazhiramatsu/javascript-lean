import FlowClassSeriesRequest

/-! A successful count or cursor assertion leaves the replacement post-state unchanged. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpSeries.SeriesFlow
open Objects
open RegExpProtocol.ProtocolFlow (matcher matcher_models observe_iff)
open Values (Text Datum)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World State proto)
open StringScripts.StringFlow (Code V OutcomeCode fire fires allocate)
open RegExpClosures (localVar write read_back)
open RegExpResult (Frame start closure)
open RegExpResult.ResultFlow (Build boot heap env field field_effect object object_effect object_iff
  create_iff assign_iff load_effect)
open RegExpArray.ArrayFlow (create create_effect)
open RegExpIterator (functionPrototype)
open StringCast.CastFlow (loadPlan loadPlan_iff)
open RegExpMatch.AccessFlow (path_effect resolves assign assign_effect assigned)
open StringMatchIterator (builtinExec)
open RegExpExec (lastKey execKey)
variable {h t : World} {c : Context} {p : Program} {plan : Plan}
  {name : String} {pat : RegExpSyntax.Literal} {rule : Rule} {r : Frame}

open RegExpArray.ArrayFlow (sample sample_effect saw_iff)

def post (c : Context) : Post → Code Unit
  | .complete => .done ()
  | .count want => .read fun h =>
    match localVar h c.name with
    | some (.primitive d) => expectTrue (Harness.same d want)
    | _ => .blocked "missing counter"
  | .offset want => sample c.rx lastKey want

theorem post_effect (c q h) : Confirms h (post c q) (observe c h q) := by
  cases q with
  | complete => rfl
  | offset want => exact sample_effect c.rx lastKey want h
  | count want =>
    rw [Confirms,post,effect,observe]
    rcases localVar h c.name with _|(_|_|_) <;> try rfl
    exact Confirms.test _ _

theorem seen_iff {q} : observe c h q = true ↔ Seen c h q := by
  refine ⟨seen,?_⟩
  intro ok
  cases ok with
  | complete => rfl
  | count eq hit => rw [observe,eq]; exact hit
  | offset done => exact saw_iff.mpr done

theorem post_iff {q} : Runs machine (post c q) h () t ↔ Seen c h q ∧ t = h := by
  rw [(post_effect ..).run,seen_iff]

end JsProof.Test262.RegExpSeries.SeriesFlow
