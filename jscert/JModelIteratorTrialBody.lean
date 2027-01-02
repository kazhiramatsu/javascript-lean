import JModelIteratorTrialSetup

/-!
Execute the checks before and after the deferred failure. No next arguments reach the underlying iterator in this model. The same trace certifies every argument vector.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorTrial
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
open IteratorLazy (Source Trial Failure)
open IteratorClassFields (Plain static_iff field_iff)
open IteratorPlan (Apply)
open IteratorProxyValue (customId)
variable {field : Field} {code : Failure} {source : Source} {q : Trial} {a : Apply}
  {items : List Apply} {u z : Memory}
open IteratorClassFields (checkField)
open IteratorApply (beginHelper ask)
open IteratorLazy (argument context checkError)

def test (q : Trial) (a : Apply) (i : ObjectId) : Code Memory Unit :=
  let cx := context i q.body q.field
  (checkField i (some q.before)).bind fun _ =>
    fetch (argument a.arg) fun arg =>
      (beginHelper cx a.method i arg).bind fun j =>
        (ask cx.hooks j .next).bind fun tag =>
          .read fun t => insist (checkError q.custom (tag,t)) (checkField i (some q.after))

def Observations (q : Trial) (a : Apply) (i : ObjectId) (h : Memory)
    (args : List V) (t : Memory) :=
  let cx := context i q.body q.field
  IteratorClosure.Inspected cx.hooks.call h i (some q.before) ∧
  ∃ arg j u tag, argument a.arg = some arg ∧ IteratorConsumer.Began cx a.method h i arg j u ∧
    IteratorConsumer.resume cx.hooks u j .next args = some (tag,t) ∧
    IteratorConsumer.Resumed cx.hooks u j .next (tag,t) ∧
    IteratorLazy.ErrorIs cx.hooks.call q.custom (tag,t) ∧
    IteratorClosure.Inspected cx.hooks.call t i (some q.after)

theorem test_iff (args : List V) : Ends (test q a i) h () t ↔ Observations q a i h args t := by
  let cx := context i q.body q.field
  have ok : Plain cx.hooks.call := plain i q.body q.field
  rw [test,AsyncMachine.bind]
  constructor
  · rintro ⟨_,_,openTest,rest⟩
    obtain ⟨before,rfl⟩ := (field_iff (call:=cx.hooks.call) ok).mp openTest
    cases hit : argument a.arg with
    | none => rw [hit] at rest; cases relation.mp rest
    | some arg =>
      rw [hit] at rest
      obtain ⟨j,u,init,rest⟩ := AsyncMachine.bind.mp rest
      obtain ⟨tag,z,asked,close⟩ := AsyncMachine.bind.mp rest
      rw [relation,Flow.Runs.read_iff,← relation,AsyncMachine.checked] at close
      obtain ⟨after,rfl⟩ := (field_iff (call:=cx.hooks.call) ok).mp close.2
      exact ⟨before,arg,j,u,tag,hit,(IteratorClassFields.begin_iff (cx:=cx) ok).mp init,
        (IteratorApply.ask_eq cx.hooks j .next u args).symm.trans (Flow.Linear.trace_iff.mp asked),
        (IteratorClassFields.ask_iff (ops:=cx.hooks) ok).mp asked,
        (error (call:=cx.hooks.call) ok).mp close.1,after⟩
  · rintro ⟨before,arg,j,u,tag,hit,init,_,asked,caught,after⟩
    refine ⟨(),h,(field_iff (call:=cx.hooks.call) ok).mpr ⟨before,rfl⟩,?_⟩
    rw [hit]
    refine AsyncMachine.bind.mpr ⟨j,u,(IteratorClassFields.begin_iff (cx:=cx) ok).mpr init,
      AsyncMachine.bind.mpr ⟨tag,t,(IteratorClassFields.ask_iff (ops:=cx.hooks) ok).mpr asked,?_⟩⟩
    exact relation.mpr (Flow.Runs.read_iff.mpr (relation.mp (AsyncMachine.checked.mpr
      ⟨(error (call:=cx.hooks.call) ok).mpr caught,
        (field_iff (call:=cx.hooks.call) ok).mpr ⟨after,rfl⟩⟩)))

end JsProof.JSCert.Registered.IteratorTrial
