import FlowBufferBuildCreate
import FlowBufferSlotsGroup
import FlowLinearObserve

/-!
Receipts contain the actual constructor outcome and heap. Byte tests
visit only the asserted offsets. Field tests use the same inherited
accessor as the independent slot probes. Constructor effects are not
recomputed by the observation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BufferBuildComposition
open Values Objects Objects.Buffers Objects.Buffers.Build Flow.Linear BufferBuild
open DataViewFlow (Trace)
variable {r : Request} {h t : State} {host : Host} {v : Objects.Value} {err : Build.Error}
  {fresh : Fresh} {c : Case} {p xs ys : BufferBuild.Program}
  {strict : Bool} {receipt : Step Fresh} {results : List (Step Fresh)}


def receiptOf (host : Host) (r : Request) : Code Unit (Step Fresh) :=
  isolate (setup r) (construct host r)

theorem receipt_iff : Trace (receiptOf host r) () receipt () ↔ Created host r receipt := by
  obtain ⟨out,done⟩ := receipt
  rw [Trace,receiptOf,isolate_trace,and_iff_left rfl]
  exact created

def validate (test : BufferBuild.Test) (result : Step Fresh) : Code Unit Unit :=
  match test,result with
  | .error e,(.error actual,_) => Flow.Linear.require (actual = e) (.done ())
  | .field k wanted,(.ok block,_) =>
    (isolate block.slots (BufferSlotsComposition.report k (some wanted))).bind fun _ => .done ()
  | .bytes reads,(.ok block,_) =>
    Flow.Linear.observe (reads.map (fun q _ => answer q block)) (.done ())
  | .log len first second,(.error .type,t) =>
    let xs := t.extra.flatMap pushed
    Flow.Linear.require (xs.length = len ∧ xs = [first,second]) (.done ())
  | _,_ => .blocked "wrong constructor completion"

theorem report {b : Fresh} {k : Accessor} {wanted : Datum} :
    Trace (validate (.field k wanted) (.ok b,t)) () () () ↔
    BufferSlots.query k b.slots (some wanted) = true := by
  rw [Trace,validate,Flow.VM.execution_iff,Flow.Runs.bind_iff,BufferSlots.query_iff]
  constructor
  · rintro ⟨⟨n,s⟩,⟨⟩,probe,_⟩
    exact (BufferSlotsComposition.report_iff.mp
      (Flow.VM.execution_iff.mpr (isolate_iff.mp probe).1)).1
  · intro observed
    have ran := BufferSlotsComposition.report_iff.mpr ⟨observed,rfl,rfl⟩
    exact ⟨(_,b.slots),(),isolate_iff.mpr ⟨Flow.VM.execution_iff.mp ran,rfl⟩,.done⟩

theorem bytes {b : Fresh} {reads : List (Nat × Nat)} :
    Trace (validate (.bytes reads) (.ok b,t)) () () () ↔
    reads.all (fun q => answer q b) = true := by
  rw [Trace,validate,Flow.VM.execution_iff,observe_iff,and_iff_left Flow.Runs.done]
  induction reads with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.all_cons,List.all_cons,Bool.and_eq_true,Bool.and_eq_true]
    exact and_congr Iff.rfl ih

private theorem mismatch :
    Trace (.blocked "wrong constructor completion") () () () ↔ false = true :=
  ⟨(fun bad => by cases Flow.VM.execution_iff.mp bad),fun bad => by cases bad⟩

theorem validates {test : BufferBuild.Test} :
    Trace (validate test receipt) () () () ↔ verifies test receipt = true := by
  obtain ⟨out,last⟩ := receipt
  cases test with
  | error e =>
    cases out with
    | error a =>
      rw [Trace,validate,Flow.VM.execution_iff,require_iff,and_iff_left Flow.Runs.done,
        verifies,decide_eq_true_eq]
    | ok => exact mismatch
  | field k want =>
    cases out with
    | ok => exact report
    | error => exact mismatch
  | bytes reads =>
    cases out with
    | ok => exact bytes
    | error => exact mismatch
  | log n a b =>
    cases out with
    | ok => exact mismatch
    | error e =>
      cases e with
      | type =>
        rw [Trace,validate,Flow.VM.execution_iff,require_iff,and_iff_left Flow.Runs.done,
          verifies,decide_eq_true_eq]
      | _ => exact mismatch

end JsProof.Test262.BufferBuildComposition
