import JModelIteratorConsumerStart
import FlowClassPrototypeWalk

/-!
Executable construction uses the fresh index of the incoming heap. The class receiver stores the next result through Set. The factory allocates a new function and receiver, then checks setPrototypeOf for success.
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

open IteratorLimits (construct construct_eq)
open IteratorProperty (assign assign_eq)
open FromClient (allocate)

abbrev Pair := ObjectId × ObjectId

def property (i : ObjectId) (v : V) : Code Memory Unit :=
  (assign IteratorTrace.call i valueKey v).bind fun
    | .normal true => .done ()
    | _ => .blocked "receiver value assignment failed"

theorem property_eq (i : ObjectId) (v : V) (h : Memory) :
    store (property i v) h = IteratorLive.write h i valueKey v := by
  rw [property,store_bind,assign_eq,IteratorLive.write]
  apply continue_eq
  rintro ⟨exit,t⟩
  cases exit with
  | normal b => cases b <;> rfl
  | _ => rfl

theorem property_iff :
    Ends (property i v) h () t ↔
      Objects.Set IteratorTrace.call h i valueKey v (.object i) h.nodes.length (.normal true,t) := by
  rw [relation,store_iff,property_eq]
  refine ⟨IteratorLive.written,?_⟩
  intro set
  rw [IteratorLive.write,Objects.set_iff.mp set]
  rfl

def build (v : V) : Option ObjectId → Code Memory Pair
  | some cls =>
    (construct cls).bind fun
      | .normal (.object id) => (property id v).bind fun _ => .done (id,userNext)
      | _ => .blocked "expected a constructed class instance"
  | none =>
    (allocate IteratorShape.ordinaryFunction).bind fun fn =>
      (allocate (plain fn)).bind fun id =>
        (Flow.PrototypeGraph.set id (some iterProto)).bind fun
          | .normal true => .done (id,fn)
          | _ => .blocked "could not attach Iterator.prototype"

def unpack (recv : Receiver) : Pair × Memory := ((recv.id,recv.fn),recv.heap)

theorem build_eq (v : V) (cls : Option ObjectId) (h : Memory) :
    effect (build v cls) h = (IteratorConsumer.build h v cls).map unpack := by
  cases cls with
  | some c =>
    rw [build,sequence,construct_eq,IteratorConsumer.build,IteratorAdapt.instantiate]
    dsimp only [Bool.true_eq,ite_true]
    cases IteratorShape.construct h (some c) with
    | none => rfl
    | some z =>
      obtain ⟨exit,t⟩ := z
      cases exit with
      | normal x =>
        cases x with
        | object id =>
          dsimp only [Option.bind_eq_bind,Option.bind_some]
          rw [Flow.Linear.resume,property_eq]
          change _ = ((IteratorLive.write t id valueKey v).bind fun u =>
            some (IteratorConsumer.Receiver.mk id userNext u)).map unpack
          cases IteratorLive.write t id valueKey v <;> rfl
        | _ => rfl
      | _ => rfl
  | none =>
    rw [build,sequence,allocate,emit_effect,IteratorConsumer.build]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,allocate,emit_effect]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,Flow.Linear.effect_of_implements (Flow.PrototypeGraph.set_iff _ _)]
    apply ConcatPlan.bind_map
    rintro ⟨exit,t⟩
    cases exit with
    | normal b => cases b <;> rfl
    | _ => rfl

theorem build_iff :
    Ends (build v cls) h (recv.id,recv.fn) recv.heap ↔
      IteratorConsumer.build h v cls = some recv := by
  rw [relation,Flow.Linear.runs_iff,build_eq]
  constructor
  · intro hit
    obtain ⟨⟨id,fn,t⟩,ran,eq⟩ := Assign.map_some hit
    cases recv
    cases eq
    exact ran
  · intro hit; rw [hit]; rfl

end JsProof.JSCert.Registered.IteratorConsumerVM
