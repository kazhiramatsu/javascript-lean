import FlowClassMatchSnapshotBody

/-! Observe length and both actuals. The first is checked by identity, not by rendering it. -/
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

def actuals (i : ObjectId) (x : Checks) : Code Unit :=
  (sample i Assign.lengthKey x.length).bind fun _ =>
  (RegExpMatch.AccessFlow.check ⟨i,Assign.indexKey 0,.object literalId⟩).bind fun _ =>
    sample i (Assign.indexKey 1) (.text x.flags)

theorem fields :
    Runs machine (actuals i x) h () t ↔ Saw h i Assign.lengthKey x.length ∧
    Get StringScripts.getter h i (Assign.indexKey 0) (.object i) 3 (.normal (.object literalId),h) ∧
    Saw h i (Assign.indexKey 1) (.text x.flags) ∧ t = h := by
  constructor
  · intro ran
    obtain ⟨_,_,len,rest⟩ := Runs.bind_iff.mp ran
    obtain ⟨size,rfl⟩ := (sample_effect ..).run.mp len
    obtain ⟨_,_,first,second⟩ := Runs.bind_iff.mp rest
    obtain ⟨source,rfl⟩ := (check_effect ..).run.mp first
    obtain ⟨flags,rfl⟩ := (sample_effect ..).run.mp second
    exact ⟨saw_iff.mp size,checked.mp source,saw_iff.mp flags,rfl⟩
  rintro ⟨size,source,flags,rfl⟩
  exact .bind ((sample_effect ..).run.mpr ⟨saw_iff.mpr size,rfl⟩)
    (.bind ((check_effect ..).run.mpr ⟨checked.mpr source,rfl⟩)
      ((sample_effect ..).run.mpr ⟨saw_iff.mpr flags,rfl⟩))

end JsProof.Test262.RegExpMatchSnapshot.SnapshotFlow
