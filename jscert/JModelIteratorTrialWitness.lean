import JModelIteratorTrialSetup
import JModelIteratorConsumerWitness

/-!
The loose Created relation permits changing the constructor while initializing a public field. Both candidate states have the same closed flag and receiver. Only one is the result of the precise plan.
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
namespace Example
open IteratorConsumerVM.Example (initial fresh)
open IteratorClassFields (create)

def chosen : Field := ⟨false,true⟩

def ready (h : Memory) :=
  h.setNode 2 {prototype := some 1,properties := [(closedKey,.fresh (on false))]}

def changed : Memory := ready (fresh.setNode 0 {})

theorem loose : IteratorLazy.Created initial 0 (some chosen) 2 changed := by
  apply IteratorClassFields.boundary_iff.mp
  exact ⟨fresh.setNode 0 {},1,rfl,rfl,rfl,IteratorClassFields.initialized.mpr rfl⟩

theorem exact_state : Ends (create 0 (some chosen)) initial 2 (ready fresh) := by
  rw [relation,Flow.Linear.runs_iff,IteratorClassFields.create_eq]
  rfl

theorem conflict :
    changed.node 2 = (ready fresh).node 2 ∧
    changed.node 0 ≠ (ready fresh).node 0 ∧
    ¬ Ends (create 0 (some chosen)) initial 2 changed := by
  have ne : changed.node 0 ≠ (ready fresh).node 0 := IteratorConsumerVM.Example.conflict.2.2.2.1
  exact ⟨rfl,ne,fun ran => ne (congrArg (fun h : Memory => h.node 0)
    (AsyncMachine.unique ran exact_state).2)⟩

end Example

end JsProof.JSCert.Registered.IteratorTrial
