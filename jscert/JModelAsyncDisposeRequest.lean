import JModelAsyncDelivery
import JModelAsyncDisposeRealm

/-!
Separate capability allocation, GetMethod, Call and adoption. Get and
Call use the same receiver, with the latter seeing the getter's heap.
This includes abrupt reads and absent methods for arbitrary hooks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.Disposal
open Test262 Objects AsyncMachine AsyncDispose
open GeneratorMeta (V key)
open Flow.Linear (Code effect emit emit_effect insist)
open Assignment.Closing (Hooks returnKey invoke)
open Iteration.AsyncDispose (Requested)

variable {S : Type}

def request (hook : Hooks S) (owner : Nat) : Code (Heap S) (Objects.Completion (Option V)) :=
  (Flow.Plan.action (fun s => Objects.get hook.call s owner returnKey (.object owner)
    s.nodes.length) "return getter unavailable").bind fun method =>
      emit fun t => invoke hook owner (method,t)

theorem requested {hook : Hooks S} {owner : Nat} {s t : Heap S} {result : Objects.Completion (Option V)} :
    Ends (request hook owner) s result t ↔ Requested hook s owner (result,t) := by
  rw [relation,Flow.Linear.runs_iff,request,Flow.Linear.sequence,Flow.Linear.action,
    ← Iteration.AsyncDispose.request_iff,Iteration.AsyncDispose.request]
  cases Objects.get hook.call s owner returnKey (.object owner) s.nodes.length with
  | none => rfl
  | some pair =>
    obtain ⟨m,u⟩ := pair
    rw [Option.bind_eq_bind,Option.bind_some,emit_effect]
    rfl

def openRequest (p : Plan) : Code World Cap :=
  (emit allocate).bind fun c =>
  (request (hooks p) p.receiver).bind fun x =>
    .read fun t =>
    AsyncDelivery.proceed (finish c.promise (x,t)) fun _ => .done c

variable {p : Plan} {s t : World} {c : Cap}

theorem launched : Ends (openRequest p) s c t ↔ Launched p s c t := by
  rw [openRequest,AsyncMachine.bind]
  constructor
  · rintro ⟨a,u,allocated,more⟩
    obtain ⟨x,v,call,finish⟩ := AsyncMachine.bind.mp more
    rw [relation,Flow.Linear.runs_iff,effect,AsyncDelivery.through] at finish
    rw [relation,Flow.Linear.runs_iff,emit_effect] at allocated
    cases eq : AsyncDispose.finish a.promise (x,v) <;> rw [eq] at finish <;> cases finish
    exact ⟨_,_,Option.some.inj allocated,requested.mp call,eq⟩
  · rintro ⟨u,⟨x,v⟩,alloc,call,finish⟩
    refine ⟨c,u,?_,AsyncMachine.bind.mpr ⟨x,v,requested.mpr call,?_⟩⟩
    · rw [relation,Flow.Linear.runs_iff,emit_effect,alloc]
    · rw [relation,Flow.Linear.runs_iff,effect,AsyncDelivery.through,finish]
      rfl

def prototype (id : Nat) : Code World Bool :=
  (observe fun h => getValue h promiseCtor (key "prototype")).bind fun v =>
    match v with
    | .object i => observe fun h => Lineage.contains h id i
    | _ => .blocked "invalid Promise prototype"

theorem member {i : Nat} : Ends (prototype i) t true t ↔ Member t i := by
  rw [prototype,AsyncMachine.bind]
  constructor
  · rintro ⟨x,u,read,check⟩
    obtain ⟨selected,rfl⟩ := observe_iff.mp read
    cases x with
    | object j => exact ⟨j,found selected,(observe_iff.mp check).1⟩
    | _ => cases relation.mp check
  · rintro ⟨j,read,valid⟩
    exact ⟨.object j,t,observe_iff.mpr ⟨by rw [getValue,Objects.get_iff.mp read]; rfl,rfl⟩,
      observe_iff.mpr ⟨valid,rfl⟩⟩

end JsProof.JSCert.Registered.Disposal
