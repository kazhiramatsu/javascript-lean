import FlowTypedTransferObserve

/-! A continuation may itself run a bounded transfer. The unique
first result lets us choose one common bound for both invocations.
In particular the second call uses the first call's actual final heap. -/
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

theorem resume_iff {next : Nat → End S → Code Unit A} (m : Models port ops) :
    Eventually (fun n => Trace ((run port ctx ops h frame n).bind (next n)) () result ()) ↔
      ∃ out, Transfer.Runs ctx ops h frame out ∧
        Eventually (fun n => Trace (next n out) () result ()) := by
  constructor
  · rintro ⟨n,all⟩
    obtain ⟨out,first,_⟩ := (then_iff m).mp (all n (Nat.le_refl _))
    have firstRun := Transfer.sound first
    refine ⟨out,firstRun,n,?_⟩
    intro k enough
    obtain ⟨actual,ran,rest⟩ := (then_iff m).mp (all k enough)
    cases firstRun.unique (Transfer.sound ran)
    exact rest
  · rintro ⟨out,ran,k,rest⟩
    obtain ⟨n,first⟩ := ran.complete
    exact ⟨max n k,fun j enough => (then_iff m).mpr
      ⟨out,first _ (Nat.le_trans (Nat.le_max_left _ _) enough),
        rest _ (Nat.le_trans (Nat.le_max_right _ _) enough)⟩⟩

theorem before_iff {first : Code Unit Unit} {next : Nat → Code Unit A} :
    Eventually (fun n => Trace (first.bind fun _ => next n) () result ()) ↔
      Trace first () () () ∧ Eventually (fun n => Trace (next n) () result ()) := by
  have pieces (n : Nat) : Trace (first.bind fun _ => next n) () result () ↔
      Trace first () () () ∧ Trace (next n) () result () := by
    rw [Trace,Trace,Trace,Flow.VM.execution_iff,Flow.Runs.bind_iff,
      Flow.VM.execution_iff,Flow.VM.execution_iff]
    constructor
    · rintro ⟨⟨⟩,⟨⟩,x,y⟩; exact ⟨x,y⟩
    · exact fun h => ⟨(),(),h.1,h.2⟩
  rw [eventual_iff pieces]
  exact ⟨fun ⟨n,all⟩ => ⟨(all n (Nat.le_refl _)).1,n,fun k hit => (all k hit).2⟩,
    fun ⟨head,n,tail⟩ => ⟨n,fun k hit => ⟨head,tail k hit⟩⟩⟩

end JsProof.Test262.TypedTransferPlans
