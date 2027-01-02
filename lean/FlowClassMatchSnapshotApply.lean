import FlowClassMatchSnapshotChange

/-! Both action variants preserve the original scripted distinction between checking arguments and reassigning lastIndex. -/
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

def review (separate : Bool) (q : RegExpMatchAll.Result) : Action → Code Unit
  | .capture b x => examine b x
  | .cached _ d =>
    if separate then
      (expectTrue (decide (q.matcher.id ≠ literalId ∧ q.id ≠ literalId))).bind fun _ => reset q d
    else reset q d

theorem reviewed : Runs machine (review false q a) h () t ↔ Applied q h a t := by
  constructor
  · intro ok
    cases a with
    | capture b x =>
      obtain ⟨seen,rfl⟩ := examine_iff.mp ok
      exact .capture seen
    | cached => exact .reset (reset_iff.mp ok)
  intro ok
  cases ok with
  | capture seen => exact examine_iff.mpr ⟨seen,rfl⟩
  | reset write => exact reset_iff.mpr write

theorem reviewed_exact : Runs machine (review true q a) h () t ↔ inspect q h a = some t := by
  cases a with
  | capture b x =>
    rw [review,examine_iff,inspect,← observation]
    cases observe h b x with
    | false =>
      constructor <;> intro bad
      · cases bad.1
      · cases bad
    | true =>
      constructor
      · rintro ⟨_,rfl⟩;rfl
      intro eq;cases eq; exact ⟨rfl,rfl⟩
  | cached =>
    rw [review,ite_eq_left rfl,Runs.bind_iff,inspect,exact_change]
    constructor
    · rintro ⟨_,_,check,write⟩
      obtain ⟨sep,rfl⟩ := (Confirms.test ..).run.mp check
      unfold Apart
      exact ⟨reset_iff.mp write,of_decide_eq_true sep⟩
    rintro ⟨write,sep⟩
    unfold Apart at sep
    exact ⟨_,_,(Confirms.test ..).run.mpr ⟨decide_eq_true sep,rfl⟩,reset_iff.mpr write⟩

end JsProof.Test262.RegExpMatchSnapshot.SnapshotFlow
