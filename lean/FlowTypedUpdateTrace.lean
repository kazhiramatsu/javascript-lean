import FlowTypedUpdateStep
import FlowSeries
import Test262TypedArrayUpdateStable

/-! Execute the whole command stream while carrying the descriptor
binding through every boundary. Recover the external heap and buffer
frame property from the actual executions. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedArrayUpdateComposition
open TypedArrayUpdate
open Objects (Descriptor Key Object Heap)
open TypedArrayWrite (Layout fromView fromHeap)
open Flow.Linear (Code machine effect expansion fetch require)
open TypedArrayFamily (Factory Features visits_iff Visits)
open Objects.TypedArrays (Element)
variable {S : Type} {c : Layout} {s t : TypedArrayWrite.State S} {saved next : Option Descriptor}
variable {xs ys : List TypedArrayUpdate.Op}

def Trace (c : Layout) (s : TypedArrayWrite.State S) (saved : Option Descriptor)
    (xs : List TypedArrayUpdate.Op) (t : TypedArrayWrite.State S) (next : Option Descriptor) :=
  Flow.VM.Trace expansion (Flow.VM.start (Flow.Series.compile (command c) xs) (s,saved))
    (Flow.VM.start (.done ()) (t,next))

theorem trace_iff :
    Trace c s saved xs t next ↔ TypedArrayUpdate.Trace c s saved xs t next := by
  rw [Trace,Flow.VM.execution_iff]
  induction xs generalizing s saved with
  | nil =>
    rw [Flow.Series.empty]
    constructor
    · intro eq; cases eq; exact .nil
    · intro ran; cases ran; rfl
  | cons op xs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨⟨mid,d⟩,ran,more⟩
      exact .next (command_iff.mp ran) (ih.mp more)
    · intro ran
      cases ran with
      | next one more => exact ⟨(_, _),command_iff.mpr one,ih.mpr more⟩

theorem append_iff :
    Trace c s saved (xs ++ ys) t next ↔
    ∃ mid d, Trace c s saved xs mid d ∧ Trace c mid d ys t next := by
  rw [Trace,Flow.Series.trace_append]
  exact ⟨fun ⟨⟨u,d⟩,before,after⟩ => ⟨u,d,before,after⟩,
    fun ⟨u,d,before,after⟩ => ⟨(u,d),before,after⟩⟩

theorem Trace.preserves (run : Trace c s saved xs t next) : Preserves c s t :=
  (trace_iff.mp run).preserves

theorem Trace.unique {u : TypedArrayWrite.State S} {last : Option Descriptor}
    (run : Trace c s saved xs t next) (other : Trace c s saved xs u last) :
    t = u ∧ next = last :=
  Prod.mk.inj (Option.some.inj ((Flow.Linear.store_trace.mp run).symm.trans
    (Flow.Linear.store_trace.mp other)))

end JsProof.Test262.TypedArrayUpdateComposition
