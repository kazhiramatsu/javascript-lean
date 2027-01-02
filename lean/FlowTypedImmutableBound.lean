import FlowTypedImmutableResume

/-! Preserve the exact pause budget where a concrete source has
already established the number of transitions. -/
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
open Objects.TypedArrays.Immutable.Machine (advance reached)
open Objects.Assign (bind_some_iff)

theorem bounded (ok : Models port ops) {n : Nat}
    (bound : Objects.TypedArrays.Immutable.Machine.pause ctx ops n h p = some out) :
    Runs machine (pause port ctx ops n p) h out out.heap := by
  induction n generalizing h p with
  | zero => cases bound
  | succ n ih =>
    rw [pause]
    cases live : active p with
    | true =>
      rw [ite_eq_left rfl]
      rw [advance live] at bound
      obtain ⟨⟨q,u⟩,first,rest⟩ := bind_some_iff.mp bound
      exact Runs.bind_iff.mpr ⟨q,u,VM.execution_iff.mp
        ((tick_iff ok).mpr (Objects.TypedArrays.Static.tick_iff.mp first)),ih rest⟩
    | false =>
      rw [ite_eq_right (by decide)]
      cases p <;> try cases live
      cases bound
      exact .read .done

theorem finish_at (ok : Models port ops) {n : Nat}
    (bound : Objects.TypedArrays.Immutable.Machine.pause ctx ops n h .start = some out)
    (final : Ends ctx ops lock h t q) :
    Runs machine (run port ctx ops lock n) h q t := by
  obtain ⟨u,reach,rfl,next⟩ := final
  cases reach.unique (reached bound)
  exact Runs.bind_iff.mpr ⟨_,_,bounded ok bound,resumed.mpr ⟨next,rfl⟩⟩

end JsProof.Flow.TypedPause
