import FlowResizeCopyAction
import FlowLinearPaired

/-! The logical store and memory witness both cross action boundaries.
Intermediate images also constrain the first action after concatenation. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeCopy
open IteratorResize (Buffer Region span extent)
open Objects.TypedArrays (Witness Element)
open Objects.TypedArrays.Window (Span)
open Objects.DataViews (Bytes zeros)
open Objects.Resizable (Block)
open Flow.Linear (Code machine effect require require_iff isolate)
open Flow (Runs)
open DataViewFlow (Trace)
open TypedRABCopy (Scenario Action Call tracking updated written moved values layout result)
open IteratorSearch (start)
open IteratorStable (empty)
open TypedResizeComposition (snapshot snapshot_iff)
open Objects.ArrayRange (Copy)
open Values (Datum)
variable {e : Element} {le : Bool} {r : Scenario} {s u y : Buffer}
  {b t z : Block} {q : Call} {c : Copy} {p : Option Copy} {a : Action}
  {want : List Datum} {xs ys : List Action}
open Flow.Linear (Paired.Program)
open IteratorResize (Image)

def route (r : Scenario) (e : Element) (le : Bool) :
    Flow.Linear.Paired.Program Buffer Block Action where
  valid s b := Trace (snapshot e le s b) () () ()
  step := Step r e le
  code := act r
  projects := fun _ run => projects run

def Path (r : Scenario) (e : Element) (le : Bool) :=
  Flow.Linear.Paired.Path (route r e le)

theorem starts (run : Path r e le s b xs u t) : Image e le s b := by
  cases xs <;> exact snapshot_iff.mp run.1

theorem path_iff (entry : Image e le s b) :
    Path r e le s b xs u t ↔ TypedRABCopy.Trace r e le s b xs u t := by
  constructor
  · induction xs generalizing s b with
    | nil => rintro ⟨_,rfl,rfl⟩; exact .done
    | cons a xs ih =>
      rintro ⟨_,v,d,first,tail⟩
      have here := starts tail
      exact .next (step_iff.mp first) here (ih here tail)
  · intro h
    induction h with
    | done => exact ⟨snapshot_iff.mpr entry,rfl,rfl⟩
    | next step image _ ih =>
      exact ⟨snapshot_iff.mpr entry,_,_,step_iff.mpr step,ih image⟩

theorem trace (ok : Path r e le s b xs u t) :
    Trace (Flow.Series.compile (act r) xs) s () u :=
  Flow.Linear.Paired.trace ok

theorem append :
    Path r e le s b (xs ++ ys) u t ↔
    ∃ y z, Path r e le s b xs y z ∧ Path r e le y z ys u t :=
  Flow.Linear.Paired.append

def Run (r : Scenario) (le : Bool) (e : Element) :=
  ((r.view.view e).offset % e.bytes = 0 ∧ (r.view.view e).Fits (4*e.bytes)) ∧
    ∃ s b, Path r e le (empty 4) (TypedRABCopy.initial e) r.actions s b

theorem run_iff : Run r le e ↔ TypedRABCopy.Run r le e := by
  have initial := IteratorStable.empty_image e le (by decide : 4 ≤ 8)
  refine and_congr Iff.rfl (exists_congr fun _ => exists_congr fun _ => ?_)
  exact ⟨fun steps => ⟨(path_iff initial).mp steps,
    snapshot_iff.mp (Flow.Linear.Paired.finish steps)⟩,fun h => (path_iff initial).mpr h.1⟩

end JsProof.Test262.ResizeCopy
