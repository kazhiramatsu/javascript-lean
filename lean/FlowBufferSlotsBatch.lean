import FlowBufferSlotsBinding

/-!
Keep one receipt per group. The aggregate record adds the actual
assertion and detach counts and retains terminal slots in source order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BufferSlotsComposition
open Values Objects Objects.Buffers Flow.Linear BufferSlots
open DataViewFlow (Trace)
variable {g : Group} {gs rest : List Group} {k : Accessor} {s t : Slots}
  {q : Family} {ty strict withHelper : Bool} {p : BufferSlots.Program} {r : Record}


def gather : List Receipt → Record
  | [] => ⟨0,0,[]⟩
  | ((n,d),slots)::xs =>
    let r := gather xs
    ⟨n+r.tests,d+r.detachments,slots::r.buffers⟩

def groups := Flow.Events.compile binding

def exerciseAll (gs : List Group) : Code Unit Record :=
  (groups gs).bind fun receipts => .done (gather receipts)

variable {receipts : List Receipt}

theorem split :
    Trace (groups (gs ++ rest)) () receipts () ↔
    ∃ a b, Trace (groups gs) () a () ∧ Trace (groups rest) () b () ∧ receipts = a ++ b := by
  rw [Trace,groups,Flow.Events.trace_append]
  exact ⟨fun ⟨a,⟨⟩,b,x,y,last⟩ => ⟨a,b,x,y,last⟩,fun ⟨a,b,x,y,last⟩ => ⟨a,(),b,x,y,last⟩⟩

theorem collect (run : Trace (groups gs) () receipts ()) :
    ∃ slots, Checked gs slots ∧ gather receipts = ⟨total gs,detaches gs,slots⟩ := by
  rw [Trace,groups,Flow.VM.execution_iff] at run
  induction gs generalizing receipts with
  | nil => cases run;exact ⟨[],.nil,rfl⟩
  | cons g gs ih =>
    obtain ⟨⟨counts,t⟩,⟨⟩,tail,head,body,rfl⟩ := Flow.Events.cons.mp run
    obtain ⟨ok,rfl⟩ := binding_iff.mp (Flow.VM.execution_iff.mpr head)
    obtain ⟨slots,rest,eq⟩ := ih body
    exact ⟨t::slots,.cons ok rest,by rw [gather,eq];rfl⟩

theorem produce {slots : List Slots} (ok : Checked gs slots) :
    ∃ receipts, Trace (groups gs) () receipts () ∧
      gather receipts = ⟨total gs,detaches gs,slots⟩ := by
  induction ok with
  | nil => exact ⟨[],Flow.VM.execution_iff.mpr .done,rfl⟩
  | @cons g t gs ts one tail ih =>
    obtain ⟨rest,run,eq⟩ := ih
    have event := binding_iff.mpr ⟨one,rfl⟩
    refine ⟨_::rest,Flow.VM.execution_iff.mpr (Flow.Events.cons.mpr
      ⟨_,(),_,Flow.VM.execution_iff.mp event,Flow.VM.execution_iff.mp run,rfl⟩),?_⟩
    rw [gather,eq];rfl

theorem batch_iff :
    Trace (exerciseAll gs) () r () ↔ ∃ slots, Checked gs slots ∧ r = ⟨total gs,detaches gs,slots⟩ := by
  rw [Trace,Flow.VM.execution_iff,exerciseAll,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,⟨⟩,run,done⟩
    cases done
    exact collect (Flow.VM.execution_iff.mpr run)
  · rintro ⟨_,ok,rfl⟩
    obtain ⟨receipts,run,eq⟩ := produce ok
    rw [← eq]
    exact ⟨receipts,(),Flow.VM.execution_iff.mp run,.done⟩

end JsProof.Test262.BufferSlotsComposition
