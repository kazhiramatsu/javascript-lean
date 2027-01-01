import FlowFrameStatements

/-! Traces compose across statement boundaries with the exact log and
heap. Declaration instantiation is a preceding phase of the same VM. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.FrameComposition
open FrameScripts hiding Flow Runs
open Flow.Linear (Code effect sequence fetch insist require lookup_eq continue_eq)
open Objects.ArrayCallback (Invocation Event boolean truth)
open Flow.Linear (ask ask_eq)
open Flow.Callback.Entry (Account Change includeHeap)
open Flow.Linear (store store_read store_write store_require store_lookup)
open Objects (ObjectId Key)

def program (strict : Bool) (fs : Table) : List Statement → MachineCode Unit
  | [] => .done ()
  | s :: ss => (statement strict fs s).bind fun _ => program strict fs ss

abbrev World := Flow.Callback.Profile.State FrameScripts.State

def Trace (strict : Bool) (fs : Table) (ss : List Statement) (s t : World) :=
  Flow.VM.Trace (Flow.Callback.Entry.machine (run strict)).expand
    (Flow.VM.start (program strict fs ss) s) (Flow.VM.start (.done ()) t)

theorem program_exact (strict : Bool) (fs : Table) (ss : List Statement) (h : Realm) :
    Change (run strict) h (program strict fs ss) (execute strict fs h ss) := by
  induction ss generalizing h with
  | nil => exact Change.pure
  | cons s ss ih => exact (statement_exact strict fs h s).thenDo ih

variable {strict : Bool} {fs : Table} {ss : List Statement} {s u t : World}

theorem trace_iff {h t : Realm} (log : List Event) :
    (∃ seen, Trace strict fs ss ⟨h,log⟩ ⟨t,seen⟩) ↔ Sequence strict fs h ss t :=
  ((program_exact _ _ _ h).trace log t).trans (execute_iff ..)

theorem Trace.append {xs ys : List Statement} (first : Trace strict fs xs s u)
    (last : Trace strict fs ys u t) : Trace strict fs (xs ++ ys) s t := by
  unfold Trace at *
  rw [Flow.VM.execution_iff] at *
  induction xs generalizing s with
  | nil =>
    rw [program] at first
    cases first; exact last
  | cons x xs ih =>
    obtain ⟨_,v,head,tail⟩ := Flow.Runs.bind_iff.mp first
    exact head.bind (ih tail)

theorem Trace.split {xs ys : List Statement} (run : Trace strict fs (xs ++ ys) s t) :
    ∃ u, Trace strict fs xs s u ∧ Trace strict fs ys u t := by
  induction xs generalizing s with
  | nil => exact ⟨s,Flow.VM.execution_iff.mpr .done,run⟩
  | cons x xs ih =>
    obtain ⟨_,v,head,tail⟩ := Flow.Runs.bind_iff.mp (Flow.VM.execution_iff.mp run)
    obtain ⟨u,first,last⟩ := ih (Flow.VM.execution_iff.mpr tail)
    exact ⟨u,Flow.VM.execution_iff.mpr (head.bind (Flow.VM.execution_iff.mp first)),last⟩

theorem Trace.unique (first : Trace strict fs ss s t) (other : Trace strict fs ss s u) :
    t = u :=
  ((Flow.VM.execution_iff.mp first).deterministic (Flow.VM.execution_iff.mp other)).2

def launch (strict : Bool) (ss : List Statement) : MachineCode Unit :=
  (includeHeap (declare [] ss)).bind fun fs => program strict fs ss

def Script (strict : Bool) (ss : List Statement) (t : World) :=
  Flow.VM.Trace (Flow.Callback.Entry.machine (run strict)).expand
    (Flow.VM.start (launch strict ss) ⟨initial,[]⟩) (Flow.VM.start (.done ()) t)

theorem script_iff : Script strict ss t ↔
    ∃ fs h, hoist ss = some (fs,h) ∧ Trace strict fs ss ⟨h,[]⟩ t := by
  rw [Script,Flow.VM.execution_iff,launch,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨fs,v,left,right⟩
    obtain ⟨h,ready,rfl⟩ := Flow.Linear.Port.runs.mp left
    exact ⟨fs,h,(declare_eq [] initial ss).symm.trans ready,Flow.VM.execution_iff.mpr right⟩
  · rintro ⟨fs,h,ready,right⟩
    exact ⟨fs,⟨h,[]⟩,Flow.Linear.Port.runs.mpr ⟨h,(declare_eq [] initial ss).trans ready,rfl⟩,
      Flow.VM.execution_iff.mp right⟩

end JsProof.Test262.FrameComposition
