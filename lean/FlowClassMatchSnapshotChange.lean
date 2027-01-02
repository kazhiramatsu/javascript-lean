import FlowClassMatchSnapshotObserve

/-! Update the original. The proof form asks for unchanged clone and generator nodes. The executable check also requires separate identities. -/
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
open RegExpArray.ArrayFlow (sample sample_effect saw_iff)
open RegExpExecArguments (Saw counted)
open RegExpExecArguments.CallFlow (counted_iff)
open RegExpMatch.AccessFlow (check_effect checked assign assign_effect assigned)
variable {i : ObjectId} {x : Checks}

def Apart (q : RegExpMatchAll.Result) : Prop :=
  q.matcher.id ≠ literalId ∧ q.id ≠ literalId

def reset (q : RegExpMatchAll.Result) (d : Datum) : Code Unit :=
  .read fun h =>
    (assign literalId lastKey (.primitive d)).bind fun _ => .read fun t =>
      (expectTrue (decide (t.node q.matcher.id = h.node q.matcher.id))).bind fun _ =>
        expectTrue (decide (t.node q.id = h.node q.id))

theorem reset_iff : Runs machine (reset q d) h () t ↔ Changed q h d t := by
  rw [reset,Runs.read_iff,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,write,rest⟩
    have hit := (Flow.Linear.Commands.exact_run (assign_effect ..)).mp write
    have c := committed hit
    rw [Runs.read_iff,Runs.bind_iff] at rest
    obtain ⟨_,_,first,last⟩ := rest
    obtain ⟨same,rfl⟩ := (Confirms.test ..).run.mp first
    obtain ⟨gen,rfl⟩ := (Confirms.test ..).run.mp last
    exact ⟨assigned.mp hit,Objects.get_iff.mpr (c.read_back StringScripts.getter _ 2),
      of_decide_eq_true same,of_decide_eq_true gen,fun _ ne => other c ne⟩
  intro ok
  exact ⟨_,_,(Flow.Linear.Commands.exact_run (assign_effect ..)).mpr (assigned.mpr ok.wrote),
    .read (.bind ((Confirms.test ..).run.mpr ⟨decide_eq_true ok.matcher,rfl⟩)
      ((Confirms.test ..).run.mpr ⟨decide_eq_true ok.generator,rfl⟩))⟩

theorem exact_change : change q h d = some t ↔ Changed q h d t ∧ Apart q := by
  constructor
  · intro ok
    refine ⟨changed ok,?_⟩
    by_cases sep : q.matcher.id ≠ literalId ∧ q.id ≠ literalId
    · exact sep
    rw [change,ite_eq_right sep] at ok
    cases ok
  rintro ⟨made,sep⟩
  unfold Apart at sep
  rw [change,ite_eq_left sep,assigned.mpr made.wrote]

end JsProof.Test262.RegExpMatchSnapshot.SnapshotFlow
