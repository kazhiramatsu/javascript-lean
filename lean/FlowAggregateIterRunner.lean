import FlowAggregateIterConsume
import FlowClassBoxing
import Test262AggregateIter

/-!
Connect constructor allocation and conversion to the heap-backed
iterator. A separate attempt with omitted input fails before the
iterator can be read, including when run after an earlier success.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AggregateIterComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Heap ObjectId Key)
open Values (Text)
open ErrorTextComposition (Operation)
open Objects.Assignment.Closing (Hooks)
open Objects.Keyed.Constructor (Reason)
open AggregateIter (V Receipt)
open AggregateIter (Mode Memory Scenario initial firstId arrayRoot ctor ops dispatch
  hooks root symbol Store Actions Check Failure Reading)
open GlobalVisibility (varKey)
open ErrorSequenceComposition (invoke invoke_eq)
variable {h t : Store} {i j n fuel : Nat} {v : V} {c : Objects.Completion V}
  {act : Actions} {sc : Scenario} {f : Failure} {e : Bool} {xs ys : List Check}

open ErrorCauseComposition (ordinary modeled)
open AggregateIter (started proto)

def run (sc : Scenario) (fuel : Nat) : Operation Memory V :=
  invoke (ops sc) (ordinary (dispatch sc)) (dispatch sc) ctor sc.message .undef
    (consume (hooks sc) root symbol arrayRoot fuel)

theorem run_eq (sc : Scenario) (fuel : Nat) :
    effect (run sc fuel) (initial sc) = AggregateIter.run sc fuel :=
  invoke_eq (modeled (dispatch sc)) (models (hooks sc) root symbol arrayRoot fuel) ..

theorem run_iff : Trace (run sc fuel) (initial sc) c t ↔
    AggregateIter.run sc fuel = some (c,t) := by
  rw [Trace,trace_iff,run_eq]

theorem phases_iff : Trace (run sc fuel) (initial sc) c t ↔
    ErrorSequence.Completed (ops sc) (ErrorCause.ordinary (dispatch sc)) firstId
      sc.message .undef (AggregateIter.post sc fuel) (started sc) (c,t) :=
  run_iff.trans AggregateIter.run_iff

def omitted (sc : Scenario) : Operation Memory V :=
  invoke (ops sc) (ordinary (dispatch sc)) (dispatch sc) ctor .undef .undef
    (fun _ => .done .typeError)

def Absent (sc : Scenario) (h : Store) :=
  (∀ r : Objects.Boxing.Realm Memory,
    Trace (Flow.ObjectWrapper.compile r .valueOf .undef) h (.typeError,[]) h) ∧
  Trace (omitted sc) h .typeError (h.allocate (ErrorRender.make proto none)).2

theorem absent_iff : Absent sc h ↔ AggregateIter.AbsentInput sc h := by
  refine and_congr ?_ ?_
  · have each (r : Objects.Boxing.Realm Memory) :
        Trace (Flow.ObjectWrapper.compile r .valueOf .undef) h (.typeError,[]) h ↔
        Objects.Boxing.run r h .valueOf .undef = some ⟨.typeError,h,[]⟩ :=
      (Flow.ObjectWrapper.execution_iff (out := ⟨.typeError,h,[]⟩)).trans
        Objects.Boxing.run_iff.symm
    exact ⟨fun seen r => (each r).mp (seen r),fun seen r => (each r).mpr (seen r)⟩
  · have missing : ErrorSequenceComposition.Implements (fun _ => .done .typeError)
        AggregateIter.missing := fun _ _ => rfl
    rw [Trace,trace_iff,omitted,invoke_eq (modeled (dispatch sc)) missing]

end JsProof.Test262.AggregateIterComposition
