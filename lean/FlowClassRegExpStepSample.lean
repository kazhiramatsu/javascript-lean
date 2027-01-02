import FlowClassRegExpStepNext

/-! Length, entry zero, index and input are read from the actual
    match array. The validator cannot supply a fabricated result. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpSteps.StepFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence Confirms expectTrue)
open Flow.ResultAllocation (Padding)
open RegExpExec (Phase)
open StringScripts (State World getter)
open StringScripts.StringFlow (Code V fire fires)
open RegExpActions (Reply)
open RegExpActions.AdvanceFlow (observe observe_iff)
open Strings.RegExpIteration (Match)
variable {q : RegExpMatchAll.Result} {phase : Phase} {h t : World}
  {i : ObjectId} {r : Reply} {pad : Padding} {x : Match}

open RegExpArray.ArrayFlow (sample sample_effect saw_iff)

def validate (i : ObjectId) (x : Match) : Code Unit :=
  match x.entries with
  | [entry] =>
    ((((expectTrue (decide (x.index ≤ ArraySearch.limit))).bind fun _ =>
      sample i Assign.lengthKey (.number (.ofNat 1))).bind fun _ =>
      sample i RegExpExec.zeroKey (.text entry)).bind fun _ =>
      sample i RegExpUnit.indexKey (.number (.ofNat x.index))).bind fun _ =>
      sample i RegExpUnit.inputKey (.text x.subject)
  | _ => .blocked "one match entry expected"

theorem validate_effect (i x h) : Confirms h (validate i x) (checkMatch h i x) := by
  rw [validate,checkMatch]
  cases x.entries with
  | nil => rfl
  | cons a tail =>
    cases tail with
    | nil =>
      exact ((((Confirms.test ..).conj (sample_effect ..)).conj (sample_effect ..)).conj
        (sample_effect ..)).conj (sample_effect ..)
    | cons => rfl

theorem check_iff : checkMatch h i x = true ↔ Validated h i x := by
  refine ⟨validated,?_⟩
  intro valid
  obtain ⟨text,entries,read⟩ := valid.entry
  rw [checkMatch,entries]
  dsimp only
  rw [decide_eq_true valid.bound,saw_iff.mpr valid.length,
    saw_iff.mpr read,saw_iff.mpr valid.index,saw_iff.mpr valid.input]
  rfl

theorem validate_iff :
    Runs machine (validate i x) h () t ↔ Validated h i x ∧ t = h :=
  (validate_effect ..).run.trans (and_congr check_iff Iff.rfl)

end JsProof.Test262.RegExpSteps.StepFlow
