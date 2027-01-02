import FlowTypedTransferDrive
import FlowTypedSequenceBatch

/-! A transfer may terminate with an abrupt JS completion. Keep its
phase, completion and heap together when resuming an observer. Bounded
failure to make progress cannot satisfy this observation. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedTransferPlans
open Flow.Linear (Code expansion machine effect isolate)
open Flow.TypedTransfer (Port Models drive bounded_iff)
open Objects (Heap)
open Objects.TypedArrays
open Objects.TypedArrays.Transfer (End Context Frame Ops)
open TypedSequencePlans (Eventually together eventual_iff)
open DataViewFlow (Trace)
variable {S A B : Type} {port : Port S} {ops : Ops S} {ctx : Context}
  {h : Heap S} {z : End S} {frame : Frame} {n : Nat} {result : A}

def run (port : Port S) (ctx : Context) (ops : Ops S)
    (h : Heap S) (frame : Frame) (n : Nat) : Code Unit (End S) :=
  (isolate h (drive port ctx ops n frame)).bind fun r => .done ⟨r.1.1,r.1.2,r.2⟩

theorem run_iff (m : Models port ops) :
    Trace (run port ctx ops h frame n) () z () ↔
      Transfer.run ctx ops n h frame = some z := by
  rw [run,Trace,Flow.VM.execution_iff,Flow.Runs.bind_iff,← bounded_iff m]
  constructor
  · rintro ⟨⟨⟨phase,status⟩,t⟩,⟨⟩,left,right⟩
    cases right
    exact Flow.VM.execution_iff.mpr (Flow.Linear.isolate_iff.mp left).1
  · intro bounded
    exact ⟨((z.phase,z.status),z.heap),(),Flow.Linear.isolate_iff.mpr
      ⟨Flow.VM.execution_iff.mp bounded,rfl⟩,Flow.Runs.done⟩

theorem runs_iff (m : Models port ops) :
    Eventually (fun n => Trace (run port ctx ops h frame n) () z ()) ↔
      Transfer.Runs ctx ops h frame z := by
  rw [eventual_iff (fun _ => run_iff m)]
  exact ⟨fun ⟨n,ok⟩ => Transfer.sound (ok n (Nat.le_refl _)),fun r => r.complete⟩

variable {post : End S → Code Unit A}

theorem then_iff (m : Models port ops) :
    Trace ((run port ctx ops h frame n).bind post) () result () ↔
      ∃ out, Transfer.run ctx ops n h frame = some out ∧ Trace (post out) () result () := by
  rw [Trace,Flow.VM.execution_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨out,⟨⟩,a,b⟩
    exact ⟨out,(run_iff m).mp (Flow.VM.execution_iff.mpr a),Flow.VM.execution_iff.mpr b⟩
  · rintro ⟨out,a,b⟩
    exact ⟨out,(),Flow.VM.execution_iff.mp ((run_iff m).mpr a),Flow.VM.execution_iff.mp b⟩

theorem observe_iff (m : Models port ops) :
    Eventually (fun n => Trace ((run port ctx ops h frame n).bind post) () result ()) ↔
      ∃ out, Transfer.Runs ctx ops h frame out ∧ Trace (post out) () result () := by
  constructor
  · rintro ⟨n,all⟩
    obtain ⟨out,ran,read⟩ := (then_iff m).mp (all n (Nat.le_refl n))
    exact ⟨out,Transfer.sound ran,read⟩
  · rintro ⟨out,ran,read⟩
    obtain ⟨n,all⟩ := ran.complete
    exact ⟨n,fun k enough => (then_iff m).mpr ⟨out,all k enough,read⟩⟩

end JsProof.Test262.TypedTransferPlans
