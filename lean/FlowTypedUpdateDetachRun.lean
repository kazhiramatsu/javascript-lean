import FlowTypedUpdateDetachTrigger
import FlowTypedUpdateTrace
import Test262TypedArrayUpdateDetachRun

/-! The descriptor returned by the trigger initializes the slot for the
remaining updates. Their entire execution is frozen on the detached
buffer, and only the conversion hook can change the marker. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedArrayUpdateDetachComposition
open TypedArrayUpdateDetach
open Objects (Descriptor Key Object Heap)
open TypedArrayWrite (Layout fromView fromHeap)
open Flow.Linear (Code machine effect expansion fetch require)
open TypedArrayFamily (Factory Features visits_iff Visits)
open Objects.TypedArrays (Element)
variable {c : Layout} {s t : TypedArrayWrite.State Bool} {saved next : Option Descriptor}
open TypedArrayUpdateComposition (Frame command view)
variable {p : TypedArrayUpdateDetach.Program}

def execute (p : TypedArrayUpdateDetach.Program) (c : Layout) : Code (Frame Bool) Unit :=
  (view.lift id (trigger c p.trigger)).bind fun slot => .read fun r =>
    .write (r.1,slot) <| (Flow.Series.compile (command c) p.ops).bind fun _ =>
      .read fun out => require (matchesMarker p.marker out.1.heap.extra = true) (.done ())

def Run (p : TypedArrayUpdateDetach.Program) (c : Layout) (s t : TypedArrayWrite.State Bool)
    (saved : Option Descriptor) :=
  Flow.VM.Trace expansion (Flow.VM.start (execute p c) (s,none)) (Flow.VM.start (.done ()) (t,saved))

theorem run_iff :
    Run p c s t saved ↔ ∃ slot, Caused c s p.trigger slot ∧
      TypedArrayUpdate.Trace c (off s p.trigger.writes) slot p.ops t saved ∧
      markerOK p.marker t.heap.extra := by
  rw [Run,Flow.VM.execution_iff,execute,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨slot,⟨u,d⟩,first,next⟩
    obtain ⟨run,_⟩ := (Flow.Linear.lift_iff view).mp first
    obtain ⟨start,same⟩ := trigger_iff.mp run
    change u = off s p.trigger.writes at same
    subst u
    obtain ⟨⟨⟩,⟨last,final⟩,steps,check⟩ := Flow.Runs.bind_iff.mp
      (Flow.Runs.write_iff.mp (Flow.Runs.read_iff.mp next))
    obtain ⟨marked,done⟩ := Flow.Linear.require_iff.mp (Flow.Runs.read_iff.mp check)
    cases done
    exact ⟨slot,start,TypedArrayUpdateComposition.trace_iff.mp
      (Flow.VM.execution_iff.mpr steps),marker_iff.mp marked⟩
  · rintro ⟨slot,start,steps,marked⟩
    exact ⟨slot,(off s p.trigger.writes,none),(Flow.Linear.lift_iff view).mpr
      ⟨trigger_iff.mpr ⟨start,rfl⟩,rfl⟩,.read (.write (Flow.Runs.bind_iff.mpr
        ⟨(),(t,saved),Flow.VM.execution_iff.mp (TypedArrayUpdateComposition.trace_iff.mpr steps),
          .read (Flow.Linear.require_iff.mpr ⟨marker_iff.mpr marked,.done⟩)⟩))⟩

theorem Run.frozen (run : Run p c s t saved) : t = off s p.trigger.writes := by
  obtain ⟨_,_,steps,_⟩ := run_iff.mp run
  exact unchanged rfl steps

theorem complete_iff :
    (∃ t saved, Run p c s t saved) ↔ Complete p c s := by
  constructor
  · rintro ⟨t,d,run⟩
    have eq := run.frozen
    subst t
    obtain ⟨slot,first,steps,marked⟩ := run_iff.mp run
    exact ⟨slot,d,first,steps,marked⟩
  · rintro ⟨slot,d,first,steps,marked⟩
    exact ⟨_,d,run_iff.mpr ⟨slot,first,steps,marked⟩⟩

end JsProof.Test262.TypedArrayUpdateDetachComposition
