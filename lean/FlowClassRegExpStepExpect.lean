import FlowClassRegExpStepSample

/-! Each validator consumes a match, never a done result. The
    final request after all validators must observe value undefined,
    done true and a completed phase. -/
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

def stop (r : Reply) : Code Unit :=
  (observe r none true).bind fun _ => expectTrue (decide (r.phase = .completed))

theorem stop_iff : Runs machine (stop r) r.heap () t ↔
    RegExpActions.Observed r none true ∧ r.phase = .completed ∧ t = r.heap := by
  rw [stop,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,seen,last⟩
    obtain ⟨valid,rfl⟩ := observe_iff.mp seen
    obtain ⟨done,rfl⟩ := (Confirms.test ..).run.mp last
    exact ⟨valid,of_decide_eq_true done,rfl⟩
  rintro ⟨valid,done,rfl⟩
  exact ⟨(),_,observe_iff.mpr ⟨valid,rfl⟩,(Confirms.test ..).run.mpr
    ⟨decide_eq_true done,rfl⟩⟩

def expect (r : Reply) (x : Match) : Code Unit :=
  match r.result with
  | none => .blocked "iterator completed too soon"
  | some i => (observe r (some i) false).bind fun _ => validate i x

theorem expect_iff : Runs machine (expect r x) r.heap () t ↔
    ∃ i, RegExpActions.Observed r (some i) false ∧ Validated r.heap i x ∧ t = r.heap := by
  constructor
  · intro ok
    rw [expect] at ok
    cases hit : r.result with
    | none => rw [hit] at ok;cases ok
    | some i =>
      rw [hit] at ok
      obtain ⟨_,_,seen,read⟩ := Runs.bind_iff.mp ok
      obtain ⟨valid,rfl⟩ := observe_iff.mp seen
      exact ⟨i,valid,validate_iff.mp read⟩
  rintro ⟨i,valid,read,rfl⟩
  rw [expect,valid.result]
  exact .bind (observe_iff.mpr ⟨valid,rfl⟩) (validate_iff.mpr ⟨read,rfl⟩)

end JsProof.Test262.RegExpSteps.StepFlow
