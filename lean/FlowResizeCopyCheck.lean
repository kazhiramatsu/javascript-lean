import FlowResizeRangesCast
import FlowTypedResizeMemory
import Test262TypedRABCopy

/-! Capture the original length, convert in argument order, then
distinguish the TypeError and normal continuations on the new witness. -/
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
open IteratorResizeCallback (Memory)

def check (r : Scenario) (s : Buffer) (q : Call) : Code Memory (Option Copy) :=
  require (r.view.length s.size = some 4) <|
    (ResizeRanges.prepare (TypedRABCopy.check r s) r.edit false q.request).bind fun out =>
      .read fun h => require (h.extra.resized = true) <|
        match out with
        | .typeError => require (r.view.length r.resize = none) (.done none)
        | .normal (.copyWithin c n) => require (r.fixed = false ∧ n = (r.after s).size)
            (.done (some c))
        | _ => .blocked "unexpected copyWithin result"

def Checked (r : Scenario) (s : Buffer) (q : Call) (p : Option Copy) :=
  ∃ h, Trace (check r s q) start p h

theorem checked_iff : Checked r s q p ↔ TypedRABCopy.Classified r s q p := by
  constructor
  · rintro ⟨h,call⟩
    rw [check,Trace,Flow.VM.execution_iff,require_iff,Runs.bind_iff] at call
    obtain ⟨first,status,k,ran,done⟩ := call
    have step := ResizeRanges.prepare_iff.mp (Flow.VM.execution_iff.mpr ran)
    obtain ⟨resized,ends⟩ := require_iff.mp (Runs.read_iff.mp done)
    cases status with
    | throwValue => cases ends
    | typeError =>
      obtain ⟨late,next⟩ := require_iff.mp ends
      cases next
      exact ⟨first,⟨_,step,resized⟩,late⟩
    | normal cmd =>
      cases cmd with
      | fill => cases ends
      | copyWithin c n =>
        obtain ⟨⟨late,rfl⟩,next⟩ := require_iff.mp ends
        cases next
        exact ⟨first,⟨_,step,resized⟩,late⟩
  · rintro ⟨first,⟨h,step,resized⟩,late⟩
    refine ⟨h,Flow.VM.execution_iff.mpr (require_iff.mpr ⟨first,Runs.bind_iff.mpr
      ⟨result (r.after s) p,h,Flow.VM.execution_iff.mp (ResizeRanges.prepare_iff.mpr step),
        .read (require_iff.mpr ⟨resized,?_⟩)⟩⟩)⟩
    cases p with
    | none => exact require_iff.mpr ⟨late,.done⟩
    | some => exact require_iff.mpr ⟨⟨late,rfl⟩,.done⟩

end JsProof.Test262.ResizeCopy
