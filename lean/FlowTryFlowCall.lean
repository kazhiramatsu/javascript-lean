import FlowTryFlowRun
import FlowReturnFlowCall

/-!
Discharge only after catch and finally. A normal result takes the
fallback, a return supplies its own value and a throw reaches the
caller. Break and continue cannot cross this function boundary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryFlowComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open TryFlow (Action Handler)
variable {S V : Type} {s t u : S} {v : V} {r q : TryFlow.Result V}
  {a b : Action S V} {x y : Code S (TryFlow.Result V)}
variable {k : Option (Catch S V)} {c : Option (Handler S V)}
  {f : Option (Block S V)} {d : Option (Action S V)}

def call (undef fallback : V) (body : Block S V) (rescue : Option (Catch S V))
    (finish : Option (Block S V)) : Code S (Except V V) :=
  ReturnFlowComposition.invoke fallback (protect undef body rescue finish)

theorem call_eq (body : Implements x a) (rescue : Handles k c) (finish : Cleans f d)
    (undef fallback : V) (s : S) :
    effect (call undef fallback x k f) s = TryFlow.call undef fallback a c d s := by
  rw [call,ReturnFlowComposition.invoke_eq (protect_eq body rescue finish undef),
    ReturnFlow.invoke,TryFlow.call]

theorem call_iff {fallback : V} {answer : Except V V}
    (body : Implements x a) (rescue : Handles k c) (finish : Cleans f d) :
    Trace (call v fallback x k f) s answer t ↔ TryFlow.Called v fallback a c d s answer t := by
  rw [Trace,trace_iff,call_eq body rescue finish,TryFlow.call_iff]

theorem after_cleanup {fallback : V} {answer : Except V V} :
    Trace (call v fallback x k f) s answer t ↔
      ∃ out, Trace (protect v x k f) s out t ∧ TryFlow.Discharged fallback out answer :=
  ReturnFlowComposition.called_iff

end JsProof.Test262.TryFlowComposition
