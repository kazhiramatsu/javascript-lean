import FlowTryCatchVisibility
import Test262TryCatchOptional

/-!
A catch without a parameter still introduces a lexical block.
The block's own declarations disappear on return. A replacement
throw crosses the function boundary with its own identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryCatchComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open TryCatch (World V context scopes)
open TryFlowComposition (Implements)
variable {s t : World} {strict : Bool} {name : String} {v : V} {out : TryFlow.Result V}

open TryCatch (flag)

def begin (strict : Bool) (b : TryCatch.Block) : Statement :=
  (write strict "x" (.primitive b.changed)).bind fun _ => .done (.thrown (.object 3))

def optional (strict : Bool) (b : TryCatch.Block) : Handler := fun _ =>
  localBlock [("y",flag true),("x",.primitive b.mask)] (assign strict "ranCatch" (flag true))

theorem begin_eq (strict b s) :
    effect (begin strict b) s = TryCatch.Block.attempt b strict s := by
  rw [begin,resume,write_eq,TryCatch.Block.attempt];rfl

theorem optional_eq (strict b x) :
    Implements (optional strict b x) (TryCatch.Block.handler b strict x) :=
  local_eq (assign_eq _ _ _) _

def readMissing (strict : Bool) :=
  TryFlowComposition.call .undef .undef (read strict "y") none none

theorem missing_iff {answer} : Trace (readMissing strict) s answer t ↔
    TryFlow.Called .undef .undef (TryCatch.read strict "y") none none s answer t := by
  refine TryFlowComposition.call_iff (read_eq _ _) ?_ ?_ <;> exact trivial

def Optional (strict : Bool) (b : TryCatch.Block) : Prop :=
  Trace (accept (begin strict b) (optional strict b)) b.begin () b.finalState ∧
    Trace (value strict "ranCatch") b.finalState (flag true) b.finalState ∧
    Trace (value strict "x") b.finalState (.primitive b.expected) b.finalState ∧
    Trace (readMissing strict) b.finalState (.error (.object 5)) b.finalState

theorem optional_iff {b : TryCatch.Block} : Optional strict b ↔ b.Passed strict := by
  rw [Optional,TryCatch.Block.Passed,accept_iff (begin_eq _ _) (optional_eq _ _),value_iff,
    value_iff,missing_iff]

def replacement : Handler := fun _ => localBlock [] (.done (.thrown (.object 4)))

def tester : Code World (Except V V) :=
  TryFlowComposition.call .undef .undef (.done (.thrown (.object 3))) (some replacement) none

theorem replacement_iff {answer} : Trace tester s answer t ↔
    TryFlow.Called .undef .undef (TryFlow.raise (.object 3)) (some TryCatch.replacement)
      none s answer t := by
  refine TryFlowComposition.call_iff ?_ ?_ ?_
  · intro _;rfl
  · intro _ _
    exact local_eq (a := TryFlow.raise (.object 4)) (body := .done (.thrown (.object 4)))
      (fun _ => rfl) [] _
  · exact trivial

end JsProof.Test262.TryCatchComposition
