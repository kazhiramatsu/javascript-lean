import FlowClassicForBudget
import FlowLexicalMemoryCell
import FlowLinearQuery
import FlowClassEvents
import Test262ClassicForContinueDeferred

/-!
Each map callback runs after loop exit with the same final memory. Its
lexical address belongs to the capture. Read either index or both, from
left to right, and reject a missing or non-numeric answer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForContinueComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ClassicForComposition (Actions Models Execution execution_iff finishAt finish_iff within within_iff)
open ForOf (Exit Fault Scalar)
open ForOf.Lexical (Closure num)
open ClassicForContinue (Index Callback digits)
open Values (Datum)
abbrev World := ClassicForContinue.State


def index (f : Closure) (x : Index) : Query.Op Nat :=
  (isolate x.cell.memory (LexicalMemory.invoke f)).bind fun
    | (.normal (.primitive (.number n)),_) => fetch (Objects.Arrays.asLength n) .done
    | _ => .blocked "expected an index"

theorem index_eq (f : Closure) (x : Index) :
    Query.eval (index f x) = ClassicForContinue.read f x := by
  rw [index,Query.bind,Query.run,LexicalMemory.invoke_eq,ClassicForContinue.read]
  cases f.invoke x.cell.memory with
  | none => rfl
  | some answer =>
    cases answer with
    | referenceError => rfl
    | normal atom =>
      cases atom with
      | primitive v =>
        cases v with
        | number n => exact Query.read _
        | _ => rfl
      | _ => rfl

def invoke (s : World) : Callback → Query.Op Datum
  | .number f => (index f s.i).bind fun i => .done (.number (.ofNat i))
  | .marked f => (index f s.i).bind fun i => .done (.text (102 :: digits i))
  | .pair f g => (index f s.i).bind fun i =>
    (index g s.j).bind fun j => .done (.text (digits i ++ 58 :: digits j))

theorem invoke_eq (s : World) (f : Callback) :
    Query.eval (invoke s f) = f.invoke s := by
  cases f with
  | number | marked => rw [invoke,Query.bind,index_eq];rfl
  | pair =>
    rw [invoke,Query.bind,index_eq,Callback.invoke]
    apply continue_eq
    intro i
    rw [Query.bind,index_eq]
    rfl

theorem sequence_eq (s : World) (fs : List Callback) :
    Query.eval (Flow.Events.compile (invoke s) fs) = ClassicForContinue.invokeAll s fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [Flow.Events.compile,Query.bind,invoke_eq,ClassicForContinue.invokeAll]
    apply continue_eq
    intro v
    rw [Query.bind,ih]
    rfl

theorem mapped_iff {s : World} {fs vs} :
    Trace (Flow.Events.compile (invoke s) fs) () vs () ↔ ClassicForContinue.Mapped s fs vs := by
  rw [Trace,Query.trace,sequence_eq,ClassicForContinue.invoked]

end JsProof.Test262.ClassicForContinueComposition
