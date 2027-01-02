import JModelIteratorConsumerTry

/-!
Receiver construction and use share a memory. The new receiver points to the exact heap produced by construction.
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
def expects (p : Code Memory (Objects.Completion V)) : Code Memory Unit :=
  p.bind fun
    | .typeError => .done ()
    | _ => .blocked "the consumer did not throw TypeError"

theorem expects_iff {p : Code Memory (Objects.Completion V)} :
    Ends (expects p) h () t ↔ Ends p h .typeError t := by
  rw [expects,AsyncMachine.bind]
  constructor
  · rintro ⟨exit,u,ran,last⟩
    cases exit with
    | typeError =>
      have eq := (Flow.Runs.done_iff.mp (relation.mp last)).2
      cases eq
      exact ran
    | _ => cases relation.mp last
  · exact fun ran => ⟨.typeError,_,ran,relation.mpr .done⟩

def attempt (cls : Option ObjectId) (v : V) : Code Memory Unit :=
  (build v cls).bind fun (id,fn) =>
    .read fun t => expects (consume (IteratorConsumer.context v ⟨id,fn,t⟩ cls) id cls)

theorem attempt_iff :
    Ends (attempt cls v) h () t ↔
      ∃ recv : Receiver, Ends (build v cls) h (recv.id,recv.fn) recv.heap ∧
        Ends (consume (IteratorConsumer.context v recv cls) recv.id cls) recv.heap .typeError t := by
  rw [attempt,AsyncMachine.bind]
  constructor
  · rintro ⟨⟨id,fn⟩,mem,made,ran⟩
    refine ⟨⟨id,fn,mem⟩,made,expects_iff.mp ?_⟩
    exact relation.mpr (Flow.Runs.read_iff.mp (relation.mp ran))
  · rintro ⟨⟨id,fn,mem⟩,made,ran⟩
    exact ⟨(id,fn),mem,made,relation.mpr (Flow.Runs.read_iff.mpr (relation.mp
      (expects_iff.mpr ran)))⟩

end JsProof.JSCert.Registered.IteratorConsumerVM
