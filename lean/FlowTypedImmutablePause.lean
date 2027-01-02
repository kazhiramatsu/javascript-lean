import FlowTypedSequencePort
import ObjectTypedImmutableStatic

/-! The intercepted validation point contains both the selected
route and the post-constructor heap. All preceding frames use the
same static-method driver as mutable TypedArray.from and .of. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.TypedPause
open Objects (Heap)
open Objects.TypedArrays.Static (Ops Frame Context Route)
open Objects.TypedArrays.Immutable (Protection)
open Objects.TypedArrays.Immutable.Machine (Pending Reaches active Ends)
open TypedSequence (Port Models tick tick_iff)
open Linear (Code machine effect)
variable {S : Type} {ctx : Context} {h t : Heap S} {p q : Frame}
  {ops : Ops S} {port : Port S} {out : Pending S} {lock : Heap S → Protection}

def capture (p : Frame) : Code (Heap S) (Pending S) :=
  match p with
  | .validate route x => .read fun h => .done ⟨route,x,h⟩
  | _ => .blocked "validation required"

def pause (port : Port S) (ctx : Context) (ops : Ops S) : Nat → Frame → Code (Heap S) (Pending S)
  | 0,_ => .blocked "pause budget"
  | n+1,p =>
    if active p then (tick port ctx ops p).bind (pause port ctx ops n)
    else capture p

theorem pause_sound (ok : Models port ops) {n : Nat}
    (run : Runs machine (pause port ctx ops n p) h out t) :
    Reaches ctx ops h p out ∧ out.heap = t := by
  induction n generalizing h p with
  | zero => rw [pause] at run; cases run
  | succ n ih =>
    rw [pause] at run
    cases live : active p with
    | true =>
      rw [ite_eq_left live] at run
      obtain ⟨next,u,step,rest⟩ := Runs.bind_iff.mp run
      obtain ⟨path,last⟩ := ih rest
      exact ⟨.more live ((tick_iff ok).mp (VM.execution_iff.mpr step)) path,last⟩
    | false =>
      rw [ite_eq_right (by rw [live]; decide)] at run
      cases p <;> try cases live
      cases run with
      | read body => cases body; exact ⟨.inspect,rfl⟩

theorem pause_complete (ok : Models port ops) (path : Reaches ctx ops h p out) :
    ∃ n, Runs machine (pause port ctx ops n p) h out out.heap := by
  induction path with
  | inspect => exact ⟨1,.read .done⟩
  | more live step _ ih =>
    obtain ⟨n,rest⟩ := ih
    refine ⟨n+1,?_⟩
    rw [pause,ite_eq_left live]
    exact Runs.bind_iff.mpr ⟨_,_,VM.execution_iff.mp ((tick_iff ok).mpr step),rest⟩

theorem reaches_iff (ok : Models port ops) :
    (∃ n, VM.Trace Linear.expansion (VM.start (pause port ctx ops n p) h)
      (VM.start (.done out) out.heap)) ↔ Reaches ctx ops h p out := by
  constructor
  · exact fun ⟨_,trace⟩ => (pause_sound ok (VM.execution_iff.mp trace)).1
  · intro path
    obtain ⟨n,run⟩ := pause_complete ok path
    exact ⟨n,VM.execution_iff.mpr run⟩

end JsProof.Flow.TypedPause
