import FlowResizeSavedSlicePath

/-! Account for every saved, observed or current slice, plus the
physical image at the end of the script. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RetainedSlice
open Flow.Linear (Code machine)
open Flow (Runs)
open DataViewFlow (Trace)
open IteratorResizeCallback (Memory)
open IteratorResize (Buffer Region Image Name owner extent)
open IteratorRegrow (Views)
open IteratorSavedSlice (Query Saved install)
open IteratorStable (Action Mutation empty)
open TypedArrayResize (format)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Objects.DataViews (zeros)
open Flow.Linear (isolate isolate_iff)
open TypedResizeComposition (snapshot snapshot_iff)
open BorrowedSlice (Measured measured_iff Probe probe_iff invoke invoked_iff compare_iff)
variable {e : Element} {le : Bool} {table : Views} {env : Saved} {s : Buffer}
  {b t : Block} {q : Query} {i : Nat} {h : Memory} {edit : Mutation}
  {op : Action Query} {ops more : List (Action Query)}

theorem steps_iff : Finished table e le env s b ops ↔
    IteratorSavedSlice.Steps table e le env s b ops := by
  constructor
  · induction ops generalizing env s b with
    | nil =>
      rintro ⟨_,_,⟨_,rfl,rfl⟩,img⟩
      exact .done (snapshot_iff.mp img)
    | cons op ops ih =>
      rintro ⟨_,_,⟨_,p,t,first,tail⟩,img⟩
      change Edge table e le env s b op p t at first
      cases first with
      | change ok => exact .change (ResizeAccess.changed_iff.mp ok) (ih ⟨_,_,tail,img⟩)
      | save use free got => exact .save use free (taken_iff.mp got) (ih ⟨_,_,tail,img⟩)
      | lookup use stored read =>
        exact .lookup use stored (compare_iff.mp (Flow.VM.execution_iff.mp read)).1
          (ih ⟨_,_,tail,img⟩)
      | fresh use got => exact .fresh use (taken_iff.mp got) (ih ⟨_,_,tail,img⟩)
  · intro ok
    induction ok with
    | done img => exact ⟨_,_,⟨trivial,rfl,rfl⟩,snapshot_iff.mpr img⟩
    | change ok _ ih =>
      obtain ⟨u,t,tail,done⟩ := ih
      exact ⟨u,t,⟨trivial,_,_,Edge.change (ResizeAccess.changed_iff.mpr ok),tail⟩,done⟩
    | save use vacant got _ ih =>
      obtain ⟨u,t,tail,done⟩ := ih
      exact ⟨u,t,⟨trivial,_,_,Edge.save use vacant (taken_iff.mpr got),tail⟩,done⟩
    | lookup use stored read _ ih =>
      obtain ⟨u,t,tail,done⟩ := ih
      exact ⟨u,t,⟨trivial,_,_,Edge.lookup use stored
        (Flow.VM.execution_iff.mpr (compare_iff.mpr ⟨read,rfl⟩)),tail⟩,done⟩
    | fresh use got _ ih =>
      obtain ⟨u,t,tail,done⟩ := ih
      exact ⟨u,t,⟨trivial,_,_,Edge.fresh use (taken_iff.mpr got),tail⟩,done⟩

end JsProof.Test262.RetainedSlice
