import FlowTryFlowCall
import FlowSeries
import Test262TryFinallyCheck

/-!
Reset the counters per call, retain the prior log, then enter, handle
and finalize as specified by the current function. Only the return
boundary consumes the resulting completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryFinallyComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open TryFlowComposition (Block)
open TryFinally (Store Body Payload Row)
variable {s t : Store} {r : Row} {b : Body} {answer : Except Payload Payload}
  {xs ys : List TryFinally.Effect} {rs us : List Row}

def perform (change : Store → Store) (op : TryFinally.Step) : Block Store Payload :=
  .read fun s => .write (change s) (.done op.done)

def invoke (b : Body) : Code Store (Except Payload Payload) :=
  TryFlowComposition.call .undef (.text b.fallback)
    (perform TryFinally.enter b.attempt)
    (some fun x => perform (TryFinally.caught x) b.rescue)
    (some (perform TryFinally.clean b.always))

theorem invoke_eq (b s) : effect (invoke b) s = Body.invoke b s := by
  rw [invoke,Body.invoke]
  refine TryFlowComposition.call_eq ?_ ?_ ?_ _ _ _
  · intro _;rfl
  · intro _ _;rfl
  · intro _;rfl

theorem invoke_iff : Trace (invoke b) s answer t ↔ b.Called s answer t := by
  rw [Trace,trace_iff,invoke_eq,TryFinally.invoke_iff]

theorem canonical (b s) : Trace (invoke b) s b.out (b.after s) :=
  invoke_iff.mpr (b.progress s)

def validate (r : Row) : Code Store Unit :=
  (invoke r.body).bind fun v => .read fun t =>
    insist (r.claim.check v && decide (t.catches = r.catches) &&
      decide (t.finalizers = r.finalizers)) (.done ())

theorem validate_eq (r log) : store (validate r) (TryFinally.reset log) = Row.checked r log := by
  rw [validate,store,sequence,invoke_eq,Row.checked]
  cases r.body.invoke (TryFinally.reset log) with
  | none => rfl
  | some p =>
    obtain ⟨v,t⟩ := p
    dsimp only [Bind.bind,Option.bind]
    rw [effect,test]
    cases r.claim.check v && decide (t.catches = r.catches) && decide (t.finalizers = r.finalizers) <;> rfl

theorem validate_iff : Trace (validate r) (TryFinally.reset xs) () t ↔ r.Matches xs t := by
  rw [Trace,store_trace,validate_eq,TryFinally.row_iff]

theorem counted (run : Trace (validate r) (TryFinally.reset xs) () t) :
    r.catches = (if r.body.attempt.done.fault.isSome then 1 else 0) ∧
    r.finalizers = 1 ∧ t.log = (r.body.after (TryFinally.reset xs)).log :=
  TryFinally.Row.counts (validate_iff.mp run)

end JsProof.Test262.TryFinallyComposition
