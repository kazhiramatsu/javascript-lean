import FlowResizeBorrowedSliceBudget
import FlowResizeBorrowedSliceRead

/-! Whole slice call and readback. A missing source lane leaves a
hole in the destination. A live lane executes CreateDataProperty at
the actual destination index with the currently visible value. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.BorrowedSlice
open Flow.Linear (Code machine)
open Flow (Runs)
open DataViewFlow (Trace)
open IteratorResizeCallback (Memory)
open IteratorResize (Buffer Region Image owner extent span)
open GeneratorMeta (V num)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Objects.Assign (lengthKey indexKey)
open TypedArrayResize (format)
open Flow.Linear (effect fetch require isolate)
open Values (Datum)
variable {a : Slice} {big le : Bool} {e : Element} {s : Buffer} {h t : Memory}
  {b after : Block} {i j k n : Nat} {args : List V}
open Flow.EditSchedule (action action_iff)
open Flow.Linear (effect_of_implements)
open IteratorResizeSlice (Equal)
open Objects.Iteration
variable {xs : List Datum}

def invoke (a : Slice) (big : Bool) (args : List V) (want : List Datum) : Code Memory Nat :=
  (copy a big args 9).bind fun id => (compare id want).bind fun _ => .done id

theorem invoked_iff (image : Image e le a.source b) :
    Trace (invoke a (format e).big args xs) h i t ↔
    a.Copied (format e).big h args i t ∧ Equal t i xs := by
  rw [Trace,Flow.VM.execution_iff,invoke,Runs.bind_iff]
  constructor
  · rintro ⟨id,u,copied,tail⟩
    obtain ⟨⟨⟩,_,read,done⟩ := Runs.bind_iff.mp tail
    cases done
    obtain ⟨ok,rfl⟩ := compare_iff.mp read
    exact ⟨(bounded_iff image).mp (Flow.VM.execution_iff.mpr copied),ok⟩
  · rintro ⟨copied,ok⟩
    exact ⟨i,t,Flow.VM.execution_iff.mp ((bounded_iff image).mpr copied),
      Runs.bind_iff.mpr ⟨(),t,compare_iff.mpr ⟨ok,rfl⟩,.done⟩⟩

theorem hole (image : Image e le (a.plan.atState h.extra) b)
    (small : k < Objects.Arrays.maxLength) (gone : ¬ k < (a.view.record e b).length.getD 0)
    (id j : Nat) :
    Trace (action (methods a (format e).big) (.copy owner id k j)) h (.normal ()) h :=
  Flow.VM.execution_iff.mpr ((action_iff (models ..) _).mpr
    (IteratorResizeSlice.skipped image small gone id j))

theorem transferred (image : Image e le (a.plan.atState h.extra) b)
    (small : k < Objects.Arrays.maxLength) (live : k < (a.view.record e b).length.getD 0)
    (id j : Nat) :
    effect (action (methods a (format e).big) (.copy owner id k j)) h =
      effect (Flow.FromPlan.arrayDefine id j (ForOf.Resize.load e le (a.view.offset+k) b)) h := by
  rw [effect_of_implements (action_iff (models a (format e).big) _),Flow.FromPlan.array_define]
  exact IteratorResizeSlice.copied image small live id j

end JsProof.Test262.BorrowedSlice
