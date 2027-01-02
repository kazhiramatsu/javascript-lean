import JModelIteratorTrialBody

/-!
The whole trial adds precise optional receiver allocation to the shared body. The source projection keeps its original abstract receiver witness.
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
def run (source : Source) (q : Trial) (a : Apply) :=
  (receiver source (some q.field)).bind (test q a)

theorem run_eq (source : Source) (q : Trial) (a : Apply) (h : Memory) (args : List V) :
    store (run source q a) h = IteratorLazy.run source q h a args := by
  rw [run,store_bind,receiver_eq,IteratorLazy.run]
  apply continue_eq
  rintro ⟨id,t⟩
  dsimp only [test]
  rw [store_then,IteratorClassFields.checkField,store_read,store_test]
  cases IteratorClosure.inspect t id (some q.before) with
  | false => rfl
  | true =>
    rw [show (guard (true = true) : Option Unit) = some () from rfl]
    rw [show store (.done ()) t = some t from rfl]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [store_fetch]
    apply continue_eq
    intro arg
    rw [store_bind,IteratorApply.begin_eq]
    apply continue_eq
    rintro ⟨j,u⟩
    dsimp only
    rw [store_bind,IteratorApply.ask_eq _ _ _ _ args]
    apply continue_eq
    rintro ⟨tag,z⟩
    dsimp only
    rw [store_read,store_test,IteratorClassFields.checkField,store_read,store_test]
    rfl

def Projected (source : Source) (q : Trial) (h : Memory) (a : Apply) (z : Memory) :=
  ∃ i t, Received h (some q.field) source i t ∧ Ends (test q a i) t () z

theorem observed_iff (args : List V) :
    Projected source q h a z ↔ IteratorLazy.Observed source q h a args z := by
  constructor
  · rintro ⟨id,t,recv,ran⟩
    obtain ⟨before,arg,j,u,tag,rest⟩ := (test_iff args).mp ran
    exact ⟨id,t,arg,j,u,tag,received_iff.mp recv,before,rest⟩
  · rintro ⟨id,t,arg,j,u,tag,recv,before,rest⟩
    exact ⟨id,t,received_iff.mpr recv,(test_iff args).mpr ⟨before,arg,j,u,tag,rest⟩⟩

theorem all_iff : Projected source q h a z ↔ ∀ args, IteratorLazy.Observed source q h a args z :=
  ⟨fun ran args => (observed_iff args).mp ran,fun all => (observed_iff []).mpr (all [])⟩

theorem project (ran : Ends (run source q a) h () t) : Projected source q h a t := by
  obtain ⟨id,t,made,body⟩ := AsyncMachine.bind.mp ran
  exact ⟨id,t,provision made,body⟩

end JsProof.JSCert.Registered.IteratorTrial
