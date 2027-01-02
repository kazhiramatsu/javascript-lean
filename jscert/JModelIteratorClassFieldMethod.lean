import JModelIteratorClassFieldRead

/-!
When the getter condition holds, the actual method check admits exactly the transitions permitted by the source getter observation, for both creation and resumption.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorClassFields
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
open IteratorClosure (Field closedKey on inspect)
open IteratorConsumerVM (static_prototype)
open IteratorLimits (construct construct_eq)
variable {f : Option Field} {c j : ObjectId} {call : Calls Cell} {v : V} {b : Option Bool}
open IteratorApply (beginHelper ask)

theorem intrinsic (safe : Plain call) :
    IteratorInputs.intrinsicAt h i m = true ↔
      IteratorApply.Read call h i (key m.label) (.object m.id) := by
  rw [IteratorInputs.intrinsicAt,decide_eq_true_iff]
  exact static_iff (call:=call) safe (by intro eq; cases eq)

theorem begin_iff (safe : Plain cx.hooks.call) :
    Ends (beginHelper cx m i arg) h j t ↔ IteratorConsumer.Began cx m h i arg j t := by
  rw [← IteratorApply.begin_iff]
  refine ⟨IteratorApply.began,?_⟩
  rintro ⟨lazy,method,called,clean⟩
  rw [beginHelper,AsyncMachine.checked,relation,Flow.Runs.read_iff,← relation,
    AsyncMachine.checked]
  refine ⟨lazy,(intrinsic (call:=cx.hooks.call) safe).mpr method,
    AsyncMachine.bind.mpr ⟨_,_,called,?_⟩⟩
  dsimp only
  rw [relation,Flow.Runs.read_iff,← relation,AsyncMachine.checked,Bool.not_eq_true']
  exact ⟨clean,relation.mpr .done⟩

theorem ask_iff {q : Request} (safe : Plain ops.call) :
    Ends (ask ops i q) h result t ↔ IteratorConsumer.Resumed ops h i q (result,t) := by
  rw [← IteratorApply.asked_iff]
  refine ⟨IteratorApply.asked,?_⟩
  rintro ⟨method,called,clean⟩
  rw [ask,relation,Flow.Runs.read_iff,← relation,AsyncMachine.checked,decide_eq_true_iff]
  refine ⟨(static_iff (call:=ops.call) (v:=.object (IteratorConsumer.function q)) safe
    (by intro eq; cases eq)).mpr method,AsyncMachine.bind.mpr ⟨_,_,called,?_⟩⟩
  rw [relation,Flow.Runs.read_iff,← relation,AsyncMachine.checked,Bool.not_eq_true']
  exact ⟨clean,relation.mpr .done⟩

end JsProof.JSCert.Registered.IteratorClassFields
