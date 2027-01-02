import FlowDataViewOrder
import ObjectBufferFresh

/-! Allocate one result buffer inside a nonempty byte store, then
materialize edits in program order. Each edit consumes the preceding
store, including bytes from overlapping writes to the same buffer. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace JsProof.Test262.TypedStorage
open Objects.DataViews (Bytes Encoding)
open Objects.DataViews.Fresh (allocate commit Confined Layout layout)
open Flow.Linear (Code effect sequence)
open DataViewFlow (Trace)
variable {id : Nat} {pick : Encoding} {log : Objects.DataViews.History} {s t : Bytes}

def materialize (id : Nat) (pick : Encoding) : Objects.DataViews.History → Code Bytes Unit
  | [] => .read fun mem => .write (allocate mem id) (.done ())
  | edit::earlier =>
    (materialize id pick earlier).bind fun _ => .read fun mem =>
      .write (edit.span.write (pick edit) mem) (.done ())

theorem materialize_effect (id : Nat) (pick : Encoding) (log : Objects.DataViews.History)
    (s : Bytes) : effect (materialize id pick log) s = some ((),commit s id pick log) := by
  induction log with
  | nil => rfl
  | cons edit earlier ih =>
    rw [materialize,sequence,ih]
    rfl

theorem materialize_iff : Trace (materialize id pick log) s () t ↔ t = commit s id pick log := by
  rw [Trace,Flow.Linear.trace_iff,materialize_effect,Option.some.injEq,Prod.mk.injEq,and_iff_right rfl]
  exact eq_comm

theorem frame_iff (bound : Confined id log) :
    Trace (materialize id pick log) s () t ↔ Layout s t id pick log := by
  rw [materialize_iff]
  exact ⟨fun eq => eq.symm ▸ layout bound s pick,fun view => view.effects⟩

theorem untouched (bound : Confined id log) (ran : Trace (materialize id pick log) s () t) :
    ∀ other, other ≠ id → ∀ i, t other i = s other i :=
  ((frame_iff bound).mp ran).unchanged

end JsProof.Test262.TypedStorage
