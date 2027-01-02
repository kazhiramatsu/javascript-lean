import FlowClassExecMonitor

/-! Retain result identity, both visible argument fields and the
    counter, each on the same heap returned by next. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpExecArguments.CallFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence expectTrue Confirms)
open Flow.ResultAllocation (Padding)
open RegExpExec (Phase)
open RegExpActions (Reply Handler Installed Returned Created Input)
open RegExpActions.ActionFlow (update update_iff table models installed_iff)
open RegExpActions.TurnFlow (Checks command command_iff)
open RegExpActions.AdvanceFlow (observe observe_iff)
open RegExpSteps.StepFlow (Schedule)
open RegExpArray.ArrayFlow (sample sample_effect saw_iff)
open StringScripts (World State)
open StringScripts.StringFlow (V Code allocate tick tick_effect basic basic_effect fires)
variable {h t : World} {x : Row} {s : Text} {r : Reply} {v : V} {b : Slots}
  {p : Program} {phase : Phase} {pad : Padding}

def verify (s : Text) (b : Slots) (x : Row) (v : V) (r : Reply) : Code Unit :=
  (observe r (x.value v) x.done).bind fun _ =>
  (fields s b x).bind fun _ =>
    .read fun h => expectTrue (counted h b.count x.count)

theorem verifies (s b x v) : Checks (verify s b x v) (Inspected s b x v) := by
  intro r t
  rw [verify,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,res,rest⟩
    obtain ⟨seen,rfl⟩ := observe_iff.mp res
    obtain ⟨_,_,loaded,afterFields⟩ := Runs.bind_iff.mp rest
    obtain ⟨actuals,rfl⟩ := fields_iff.mp loaded
    rw [Runs.read_iff] at afterFields
    obtain ⟨calls,rfl⟩ := (Confirms.test ..).run.mp afterFields
    exact ⟨⟨seen,actuals,counted_iff.mp calls⟩,rfl⟩
  rintro ⟨ok,rfl⟩
  exact ⟨(),_,observe_iff.mpr ⟨ok.result,rfl⟩,.bind (fields_iff.mpr ⟨ok.actuals,rfl⟩)
    (.read ((Confirms.test ..).run.mpr ⟨counted_iff.mpr ok.calls,rfl⟩))⟩

theorem inspection {input op} (ran : Returned op input phase h r) :
    inspect s b x v r = true ↔ Inspected s b x v r := by
  refine ⟨inspected ran,?_⟩
  intro ok
  obtain ⟨i,read,len,zero⟩ := ok.actuals
  have identity : r.check (x.value v) x.done = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true ok.result.result,decide_eq_true ok.result.exhausted⟩
  rw [inspect,read]
  dsimp only
  rw [identity,saw_iff.mpr len,saw_iff.mpr zero,counted_iff.mpr ok.calls]
  rfl

end JsProof.Test262.RegExpExecArguments.CallFlow
