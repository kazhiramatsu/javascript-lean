import JModelIteratorApplySelect

/-!
Recover both branches of the original resumption relation, including abrupt entry. The dispatch proof joins the same guard result and post-guard heap to the consumer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorApply
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data localValue)
open IteratorPlan (Method staticRead)
open GeneratorMeta (V key)
open Iteration.Guard (Context Limit)
open Iteration.Helper (Request)
open IteratorTrace (Response required expose)
variable {ops : Hooks Cell} {cx : Context Cell} {m : Method} {k : Option Limit}
  {r : Record} {self arg : V} {seed : Option V} {fuel : Nat} {h t : Memory}
  {result : Objects.Completion V} {i : ObjectId}

theorem replayed {ready : Iteration.Guard.Prepared Cell} {out : Response}
    (ran : IteratorInputs.Resumed ops m arg seed fuel ready out) :
    IteratorInputs.resume ops m arg seed fuel ready = some out := by
  cases ran with
  | deferred lazy made => rw [IteratorInputs.resume,ite_eq_left lazy]; exact made
  | consumed eager selected enough reached =>
    rw [IteratorInputs.resume,ite_eq_right (by simp only [eager,Bool.false_eq_true,not_false_eq_true]),
      selected]
    exact IteratorInputs.eager_iff.mpr ⟨_,_,enough,reached,rfl⟩
  | failed | thrown => rfl

theorem resume_iff {ready : IteratorGate.Checked} :
    Ends (resume ops m arg seed fuel ready) h result t ↔
      IteratorInputs.Resumed ops m arg seed fuel (ready,h) (result,t) := by
  rw [relation,Flow.Linear.runs_iff,resume_eq]
  exact ⟨IteratorInputs.resumed,replayed⟩

def dispatch (cx : Context Cell) (fuel : Nat) (m : Method) (self arg : V) (seed : Option V) :
    Code Memory (Objects.Completion V) :=
  (IteratorGate.enter cx .fixed (required m) arg self).bind (resume cx.hooks m arg seed fuel)

theorem dispatch_eq (cx : Context Cell) (fuel : Nat) (m : Method) (self arg : V)
    (seed : Option V) (h : Memory) :
    effect (dispatch cx fuel m self arg seed) h =
      IteratorInputs.dispatch cx fuel m h self arg seed := by
  rw [dispatch,sequence,IteratorGate.enter_eq,IteratorInputs.dispatch]
  apply continue_eq
  rintro ⟨ready,u⟩
  exact resume_eq _ _ _ _ _ _ _

theorem dispatch_iff :
    Ends (dispatch cx fuel m self arg seed) h result t ↔
      IteratorInputs.Dispatched cx fuel m h self arg seed (result,t) := by
  rw [dispatch,AsyncMachine.bind,IteratorInputs.Dispatched]
  constructor
  · rintro ⟨ready,u,entered,ran⟩
    exact ⟨(ready,u),IteratorGate.enter_iff.mp entered,resume_iff.mp ran⟩
  · rintro ⟨⟨ready,u⟩,entered,ran⟩
    exact ⟨_,_,IteratorGate.enter_iff.mpr entered,resume_iff.mpr ran⟩

end JsProof.JSCert.Registered.IteratorApply
