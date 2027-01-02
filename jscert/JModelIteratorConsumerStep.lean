import JModelIteratorConsumerAttempt
import FlowSeries

/-!
Only a normal input enters an attempt. The symbol supply and shared local value survive the nested heap operation, including the expected error.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorConsumerVM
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
open IteratorApply (Env)
open IteratorInputs (userNext)
open IteratorPlan (hidden iterProto)
open IteratorConsumer (Mode Receiver plain mapper)
open Keyed.Constructor (nextKey valueKey)
variable {fn : ObjectId} {cls : Option ObjectId} {v : V} {recv : Receiver}
variable {s u : IteratorApply.Env} {a : IteratorConsumer.Attempt}

def step (cls : Option ObjectId) (a : IteratorConsumer.Attempt) : Code IteratorApply.Env Unit :=
  (IteratorApply.demand a.input).bind fun
    | .normal v => (IteratorApply.heap.embed (attempt cls v)).bind fun _ =>
      insist a.typeError (.done ())
    | _ => .blocked "input evaluation failed before the consuming operation"

theorem step_iff :
    Ends (step cls a) s () u ↔
      ∃ v t, Ends (IteratorApply.demand a.input) s (.normal v) t ∧
        ∃ recv : Receiver, ∃ z, Ends (build v cls) t.heap (recv.id,recv.fn) recv.heap ∧
          Ends (consume (IteratorConsumer.context v recv cls) recv.id cls) recv.heap .typeError z ∧
          a.typeError = true ∧ {t with heap := z} = u := by
  rw [step,AsyncMachine.bind]
  constructor
  · rintro ⟨exit,t,first,last⟩
    cases exit with
    | normal v =>
      obtain ⟨_,_,applied,checked⟩ := AsyncMachine.bind.mp last
      obtain ⟨z,work,eq⟩ := IteratorApply.embedded.mp applied
      obtain ⟨ok,done⟩ := AsyncMachine.checked.mp checked
      obtain ⟨recv,made,used⟩ := attempt_iff.mp work
      exact ⟨v,t,first,recv,z,made,used,ok,eq.trans (Flow.Runs.done_iff.mp
        (relation.mp done)).2⟩
    | _ => cases relation.mp last
  · rintro ⟨v,t,input,recv,z,made,used,ok,rfl⟩
    refine ⟨.normal v,t,input,AsyncMachine.bind.mpr ⟨(),{t with heap := z},?_,?_⟩⟩
    · exact IteratorApply.embedded.mpr ⟨z,attempt_iff.mpr ⟨recv,made,used⟩,rfl⟩
    · exact AsyncMachine.checked.mpr ⟨ok,relation.mpr .done⟩

def schedule (cls : Option ObjectId) := Flow.Series.compile (step cls)

theorem append {xs ys : List IteratorConsumer.Attempt} :
    Ends (schedule cls (xs ++ ys)) s () u ↔
      ∃ t, Ends (schedule cls xs) s () t ∧ Ends (schedule cls ys) t () u :=
  Flow.Series.trace_append

end JsProof.JSCert.Registered.IteratorConsumerVM
