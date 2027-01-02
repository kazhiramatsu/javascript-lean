import FlowClassMatchSnapshotFields

/-! Read back the saved count and arguments after the call and before the first advance. -/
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

def examine (b : Body) (x : Checks) : Code Unit :=
  .read fun h =>
    match h.extra.read b.slots.args with
    | some (.object i) =>
      (expectTrue (counted h b.slots.count x.count)).bind fun _ => actuals i x
    | _ => .blocked "missing captured arguments"

theorem examine_iff : Runs machine (examine b x) h () t ↔ Observed h b x ∧ t = h := by
  rw [examine,Runs.read_iff]
  constructor
  · intro run
    rcases hit : h.extra.read b.slots.args with _ | (_|i|_) <;>
      rw [hit] at run <;> try solve | cases run
    obtain ⟨_,_,first,last⟩ := Runs.bind_iff.mp run
    obtain ⟨total,rfl⟩ := (Confirms.test ..).run.mp first
    obtain ⟨d,found,same⟩ := counted_iff.mp total
    obtain ⟨len,original,flags,rfl⟩ := fields.mp last
    exact ⟨⟨d,i,found,same,hit,len,original,flags⟩,rfl⟩
  rintro ⟨⟨d,i,found,same,hit,len,original,flags⟩,rfl⟩
  rw [hit]
  exact .bind ((Confirms.test ..).run.mpr ⟨counted_iff.mpr ⟨d,found,same⟩,rfl⟩)
    (fields.mpr ⟨len,original,flags,rfl⟩)

theorem observation : observe h b x = true ↔ Observed h b x := by
  refine ⟨observed,?_⟩
  rintro ⟨d,i,found,same,hit,len,orig,flags⟩
  have initial : originalArgument h i = true := by
    rw [originalArgument,StringMutation.read_iff.mpr orig]
    exact decide_eq_true rfl
  rw [observe,hit]
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨counted_iff.mpr ⟨d,found,same⟩,saw_iff.mpr len⟩,initial⟩,
    saw_iff.mpr flags⟩

end JsProof.Test262.RegExpMatchSnapshot.SnapshotFlow
