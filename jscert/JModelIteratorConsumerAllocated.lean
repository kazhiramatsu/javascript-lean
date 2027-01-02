import JModelIteratorConsumerBuild

/-!
At the constructor boundary the executable VM identifies the whole heap passed to the property write. The original relation names only the fresh index and the new node. Keep the two assertions separate.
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

open IteratorPlan (iterCtor)

def Constructed (h : Memory) (v : V) (cls : ObjectId) (r : Receiver) : Prop :=
  ∃ p t, cls ≠ iterCtor ∧ IteratorShape.readPrototype h cls = some p ∧
    h.allocate {prototype := some p} = (r.id,t) ∧ r.fn = userNext ∧
    Ends (property r.id v) t () r.heap

theorem built_class {c : ObjectId} :
    Ends (build v (some c)) h (recv.id,recv.fn) recv.heap ↔ Constructed h v c recv := by
  rw [build_iff,IteratorConsumer.build]
  constructor
  · intro made
    obtain ⟨⟨id,mid⟩,init,rest⟩ := Assign.bind_some_iff.mp made
    obtain ⟨u,set,final⟩ := Assign.bind_some_iff.mp rest
    cases final
    change (do
      let (.normal (.object i),t) ← IteratorShape.construct h (some c) | none
      return (i,t)) = some (id,mid) at init
    obtain ⟨⟨exit,t⟩,create,ok⟩ := Assign.bind_some_iff.mp init
    cases exit with
    | normal x =>
      cases x with
      | object k =>
        cases ok
        rw [IteratorShape.construct] at create
        split at create
        · cases create
        next ne =>
          obtain ⟨p,read,hit⟩ := Assign.bind_some_iff.mp create
          cases hit
          exact ⟨p,_,ne,read,rfl,rfl,property_iff.mpr (IteratorLive.written set)⟩
      | _ => cases ok
    | _ => cases ok
  · rintro ⟨p,t,ne,read,allocated,next,wrote⟩
    have create : IteratorShape.construct h (some c) = some (.normal (.object recv.id),t) := by
      rw [IteratorShape.construct,ite_eq_right ne,read]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [allocated]
      rfl
    have stored := property_iff.mp wrote
    have init : IteratorAdapt.instantiate h c true = some (recv.id,t) := by
      rw [IteratorAdapt.instantiate,create]; rfl
    rw [init]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [IteratorLive.write,Objects.set_iff.mp stored,← next]
    rfl

theorem checked_build {cls : Option ObjectId}
    (made : Ends (build v cls) h (recv.id,recv.fn) recv.heap) :
    IteratorConsumer.Built h v cls recv :=
  IteratorConsumer.built (build_iff.mp made)

def ClassBoundary (h : Memory) (v : V) (c : ObjectId) (recv : Receiver) : Prop :=
  ∃ t : Memory, ∃ p, IteratorShape.readPrototype h c = some p ∧ h.node recv.id = none ∧
    t.node recv.id = some {prototype := some p} ∧ recv.fn = userNext ∧
    Ends (property recv.id v) t () recv.heap

theorem boundary_iff {c : ObjectId} :
    ClassBoundary h v c recv ↔ IteratorConsumer.Built h v (some c) recv :=
  exists_congr fun _ => exists_congr fun _ => and_congr static_prototype.symm
    (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl property_iff)))

end JsProof.JSCert.Registered.IteratorConsumerVM
