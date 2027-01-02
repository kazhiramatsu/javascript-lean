import FlowClassRegExpStepExpect

/-! A list of choices for fresh-cell placement, one per next request.
    Missing entries use the canonical allocator. -/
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

abbrev Schedule := List Padding

def front (p : Schedule) : Padding := p.headD {}

def comparePlan (q : RegExpMatchAll.Result) (phase : Phase) (p : Schedule) : List Match → Code Unit
  | [] => (advance q phase (front p)).bind stop
  | x::xs => (advance q phase (front p)).bind fun r =>
    (expect r x).bind fun _ => comparePlan q r.phase p.tail xs

def Sequence (q : RegExpMatchAll.Result) (phase : Phase) (p : Schedule) (h : World)
    (xs : List Match) (t : World) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (comparePlan q phase p xs) h)
    (Flow.VM.start (.done ()) t)

variable {p : Schedule} {xs : List Match}

theorem nil_iff : Sequence q phase p h [] t ↔
    ∃ r, Runs machine (advance q phase (front p)) h r t ∧ r.result = none := by
  rw [Sequence,Flow.VM.execution_iff,comparePlan,Runs.bind_iff]
  constructor
  · rintro ⟨r,_,step,done⟩
    obtain ⟨_,rfl⟩ := result step
    obtain ⟨seen,_,rfl⟩ := stop_iff.mp done
    exact ⟨r,step,seen.result⟩
  rintro ⟨r,step,miss⟩
  obtain ⟨ran,rfl⟩ := result step
  have seen := ran.observed
  rw [miss] at seen
  exact ⟨r,r.heap,step,stop_iff.mpr ⟨seen,by rw [ran.captured,miss];rfl,rfl⟩⟩

theorem cons_iff : Sequence q phase p h (x :: xs) t ↔
    ∃ r i, Runs machine (advance q phase (front p)) h r r.heap ∧ r.result = some i ∧
    Validated r.heap i x ∧ Sequence q r.phase p.tail r.heap xs t := by
  rw [Sequence,Flow.VM.execution_iff,comparePlan,Runs.bind_iff]
  constructor
  · rintro ⟨r,_,step,rest⟩
    obtain ⟨_,rfl⟩ := result step
    obtain ⟨_,_,look,tail⟩ := Runs.bind_iff.mp rest
    obtain ⟨i,seen,valid,rfl⟩ := expect_iff.mp look
    exact ⟨r,i,step,seen.result,valid,Flow.VM.execution_iff.mpr tail⟩
  rintro ⟨r,i,step,hit,valid,tail⟩
  have seen := (result step).1.observed
  rw [hit] at seen
  exact ⟨r,r.heap,step,.bind (expect_iff.mpr ⟨i,seen,valid,rfl⟩)
    (Flow.VM.execution_iff.mp tail)⟩

end JsProof.Test262.RegExpSteps.StepFlow
