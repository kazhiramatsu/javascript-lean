import JModelAssignWrite
import FlowClassSeries
import FlowClassSearchBind

/-! Script adapters share a single call boundary. The usage handler
starts on the completed assignment heap, including any effects made by
a throwing setter. A blocked request cannot be handled as a throw. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.TransferVM
open Objects (Heap ObjectId Key Descriptor)
open Objects.Assign (Ops Request Event Trace Plan Executes)
open Flow (Runs)
open Flow.Linear (Code machine effect runs_iff sequence fetch insist)
open Flow.PropertyTransfer (Handler Handles Execution execution_iff)
variable {S A B : Type} {ops : Ops S} {port : Handler S} {h u t : Heap S}
  {p q : Plan A} {xs ys : List Event} {e : Event} {out : Objects.Completion A}

open Flow.Linear.Commands (receipt exact_run)
open Flow.PropertyTransfer (compile compiled assign_iff assignment_log)
open Objects.Assign (program)

abbrev Report (S : Type) := Trace S Objects.Value
abbrev Completion := Objects.Completion Objects.Value
abbrev Continuation (S : Type) := Completion → Code (Heap S) Unit

def deliver (port : Handler S) (target : Objects.Value) (sources : List Objects.Value)
    (handle : Continuation S) : Code (Heap S) Unit :=
  (compile port (program target sources)).bind fun result => handle result.1

variable {target : Objects.Value} {sources : List Objects.Value}
  {handle : Continuation S} {consume : Report S → Option (Heap S)}

def Following (handle : Continuation S) (consume : Report S → Option (Heap S)) :=
  ∀ tr, effect (handle tr.result) tr.heap = (consume tr).map receipt

theorem deliver_effect (ok : Handles ops port) (accept : Following handle consume) :
    effect (deliver port target sources handle) h =
      ((Objects.Assign.run ops h target sources).bind consume).map receipt := by
  rw [deliver,sequence,compiled ok,Objects.Assign.run]
  cases (program target sources).run ops h with
  | none => rfl
  | some tr => exact accept tr

theorem delivered : Runs machine (deliver port target sources handle) h () t ↔
    ∃ tr : Report S, Execution port h (program target sources) tr ∧
      Runs machine (handle tr.result) tr.heap () t := by
  rw [deliver,Runs.bind_iff]
  constructor
  · rintro ⟨⟨result,events⟩,after,ran,last⟩
    exact ⟨⟨result,after,events⟩,Flow.VM.execution_iff.mpr ran,last⟩
  · rintro ⟨tr,ran,last⟩
    exact ⟨_,_,Flow.VM.execution_iff.mp ran,last⟩

def History (port : Handler S) (ops : Ops S) (h : Heap S) (target : Objects.Value)
    (sources : List Objects.Value) (tr : Report S) :=
  Execution port h (program target sources) tr ∧
  Objects.Assign.Replay ops h tr.events tr.heap ∧
  ∀ prior event tail, tr.events = prior ++ event::tail →
    At port h (program target sources) prior event tail tr.result tr.heap

theorem history {tr} (ok : Handles ops port) :
    History port ops h target sources tr ↔ Objects.Assign.Assigns ops h target sources tr := by
  constructor
  · intro seen
    exact (assign_iff ok).mp seen.1
  · intro done
    have run := (assign_iff ok).mpr done
    refine ⟨run,assignment_log ok run,?_⟩
    intro prior event tail order
    apply (locate ok).mp
    rw [← order]
    exact run

theorem observed (ok : Handles ops port) (accept : Following handle consume) :
    Runs machine (deliver port target sources handle) h () t ↔
      ∃ tr, History port ops h target sources tr ∧ consume tr = some t := by
  rw [delivered]
  constructor
  · rintro ⟨tr,hit,used⟩
    exact ⟨_,(history ok).mpr ((assign_iff ok).mp hit),(exact_run (accept tr)).mp used⟩
  · rintro ⟨tr,seen,used⟩
    exact ⟨_,seen.1,(exact_run (accept tr)).mpr used⟩

end JsProof.JSCert.Registered.TransferVM
