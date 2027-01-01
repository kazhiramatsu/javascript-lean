import FlowTypedArrayResizeStart
import FlowTypedArrayVisits

/-!
Each trace yields its exact history and final bytes. The harness
observes completion and visits only. The stronger result remains
available to clients composing the callback with a continuation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedArrayResizeComposition
open Objects TypedArrays Flow.Linear TypedArrayFamily TypedArrayStates TypedArrayResize
open TypedArraySetup (Extent)
open DataViews (Bytes)
open DataViewFlow (Trace)
open TypedArrayFactoryComposition (followed required)
variable {s : Setup} {k : Element} {item : Step} {resources le : Bool}
  {p : TypedArrayResize.Program} {fb : Calls Unit} {r : Schedule} {ev : Event}
  {h : History} {strict : Bool}
variable {a t : State}


def trial (fb : Calls Unit) (p : TypedArrayResize.Program) (k : Element)
    (le : Bool) (r : Schedule) : Code Unit (History × State) :=
  (initView p.setup k).bind fun a => isolate a (phases fb p k le r)

theorem trial_iff (ok : p.valid = true) :
    Trace (trial fb p k le r) () (h,t) () ↔
      Executes p k r h ∧ t = finish p.setup k le h DataViews.zeros := by
  rw [Trace,Flow.VM.execution_iff,trial,joined,← phases_iff (fb:=fb) ok]
  constructor
  · rintro ⟨_,⟨⟩,start,tail⟩
    rw [initial_eq (valid_iff.mp ok).1] at start
    cases start
    exact Flow.VM.execution_iff.mpr (isolate_iff.mp tail).1
  · intro run
    exact ⟨_,(),initial_eq (valid_iff.mp ok).1 _,isolate_iff.mpr ⟨Flow.VM.execution_iff.mp run,rfl⟩⟩

theorem trial_keeps_zero (ok : p.valid = true)
    (run : Trace (trial fb p k le r) () (h,t) ()) : ZeroBlock t.bytes := by
  obtain ⟨_,rfl⟩ := (trial_iff ok).mp run
  exact h.zeroes _ _ _ (fun _ => rfl)

def callback (fb : Calls Unit) (p : TypedArrayResize.Program) (le : Bool)
    (r : Schedule) (k : Element) : Code Unit Unit :=
  (trial fb p k le r).bind fun _ => .done ()

theorem callback_iff (ok : p.valid = true) :
    Trace (callback fb p le r k) () () () ↔ ∃ h, Executes p k r h := by
  rw [Trace,Flow.VM.execution_iff,callback,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨h,_⟩,⟨⟩,run,_⟩
    exact ⟨h,((trial_iff ok).mp (Flow.VM.execution_iff.mpr run)).1⟩
  · rintro ⟨h,done⟩
    exact ⟨(h,_),(),Flow.VM.execution_iff.mp ((trial_iff ok).mpr ⟨done,rfl⟩),.done⟩

theorem checked_iff (ok : p.valid = true) :
    (∀ r, Trace (callback fb p le r k) () () ()) ↔ Checked p k := by
  constructor
  · intro runs
    obtain ⟨align,_,_,initial⟩ := valid_setup (valid_iff.mp ok).1 k
    exact ⟨(widths k).1,TypedArrayInstances.prototype_read _,align,initial,
      fun r => (callback_iff ok).mp (runs r)⟩
  · exact fun checked r => (callback_iff ok).mpr (checked.all r)

end JsProof.Test262.TypedArrayResizeComposition
