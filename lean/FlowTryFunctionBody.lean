import FlowTryFlowCall
import FlowTryLoopRun
import FlowSeries
import Test262TryFunctionCaller

/-!
An explicit return stops the instruction stream. The protected call
runs with an empty parameter environment and records entry once before
running the selected handler and optional finalizer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryFunctionComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open TryLoop (Store Scope)
open TryLoopComposition (Statement Atom Represents simple simple_eq follow follow_eq build builds
  handler handles finalizer cleans put)
open TryFunction (Instruction Body Caller Answer Row)
variable {s t : Store} {r : Row} {b : Body} {answer : Answer} {rs us : List Row}

def instruction : Instruction → Statement
  | .act a => fun scope => simple scope a
  | .give value => fun _ => .done (.returned value)

theorem instruction_eq (op : Instruction) : Represents (instruction op) op.run := by
  cases op with
  | act a => intro scope s; exact simple_eq scope a s
  | give => intro scope s; rfl

def block : List Instruction → Statement
  | [] => fun scope => simple scope .empty
  | a::tail => follow (instruction a) (block tail)

theorem block_eq (xs : List Instruction) : Represents (block xs) (TryFunction.block xs) := by
  induction xs with
  | nil => intro scope s; rfl
  | cons op tail ih => intro scope s;exact follow_eq (instruction_eq op) ih scope s

theorem returned (v : Atom) (xs : List Instruction) (scope s) :
    Trace (block (.give v::xs) scope) s (.returned v) s := by
  rw [Trace,trace_iff,block_eq _ scope s]
  exact TryFunction.no_fallthrough ..

def invoke (b : Body) : Code Store Answer :=
  .read fun s => .write (TryFunction.enter s)
    (TryFlowComposition.call .undef b.fallback (block b.attempt [])
      (handler b.clause (block b.rescue) [])
      (finalizer b.cleanup.isSome (block (b.cleanup.getD [])) []))

theorem invoke_eq (b s) : effect (invoke b) s = Body.invoke b s := by
  rw [invoke,effect,effect,TryFlowComposition.call_eq (block_eq _ [])
    (handles (block_eq _) _ []) (cleans (block_eq _) _ [])]
  rfl

theorem invoke_iff : Trace (invoke b) s answer t ↔ b.Called s answer t := by
  rw [Trace,trace_iff,invoke_eq,TryFunction.invoke_iff]

theorem preserves (run : Trace (invoke b) s answer t) : s.failed ≤ t.failed :=
  (invoke_iff.mp run).preserve

end JsProof.Test262.TryFunctionComposition
