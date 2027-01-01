import FlowPromiseNative
import Test262AsyncPromiseOrderSupply

/-!
Project only the native world into a script's store. A subscription
first allocates the child, then registers its callback, and finally
extends the listener table. Failed registration leaves no new record.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseOrderComposition
open AsyncPromiseOrder
open PromiseMethod (World Pair Job)
open PromiseMethodComposition (Small)
open Async (Outcome)
open Flow.Linear (effect machine expansion fetch insist)
open Flow.Linear (store)

abbrev Code := Flow.Linear.Code State

def native : Flow.Linear.Projection World State :=
  Flow.Linear.projection State.world State.replace
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def lift {A : Type} (x : Small A) : Code A := native.lift id x

theorem lift_eq {A : Type} (x : Small A) (s : State) :
    effect (lift x) s = (effect x s.world).map (fun r => (r.1,s.replace r.2)) :=
  Flow.Linear.lift_eq native id x s

theorem lift_store (x : Small Unit) (s : State) :
    Flow.Linear.store (lift x) s = (Flow.Linear.store x s.world).map s.replace := by
  rw [Flow.Linear.store,lift_eq,Flow.Linear.store]
  cases effect x s.world <;> rfl

def listen (id : Nat) (route : Route) : Code Unit :=
  .read fun s =>
    let linked := Listener.mk s.listeners.length id s.world.fresh route
    let create : Small Unit := PromiseNative.grant.bind fun child =>
      PromiseNative.listen id child.dest linked.tag
    (lift create).bind fun _ =>
      .read fun t => .write {t with listeners := linked::t.listeners} (.done ())

theorem install_eq (id : Nat) (l : Listener) (w : World) :
    Flow.Linear.store (PromiseNative.grant.bind fun child =>
      PromiseNative.listen id child.dest l.tag) w = w.allocate.listen id w.fresh.dest l.tag := by
  rw [Flow.Linear.store_bind,PromiseNative.grant_eq]
  exact PromiseNative.listen_eq _ _ _ _

theorem listen_eq (id : Nat) (route : Route) (s : State) :
    Flow.Linear.store (listen id route) s = s.listen id route := by
  rw [listen,Flow.Linear.store_read]
  dsimp only
  rw [Flow.Linear.store_then,lift_store,install_eq,State.listen]
  dsimp only
  let l := Listener.mk s.listeners.length id s.world.fresh route
  cases s.world.allocate.listen id s.world.fresh.dest l.tag <;> rfl

def chain (v : Async.Value) : List Link → Code Async.Value
  | [] => .done v
  | l::ls =>
    .read fun s => match v with
    | .promise id =>
      (listen id (.client l)).bind fun _ => chain (.promise s.world.fresh.dest) ls
    | _ => .blocked "expected promise for then"

theorem chain_eq (v : Async.Value) (ls : List Link) (s : State) :
    effect (chain v ls) s = AsyncPromiseOrder.chain s v ls := by
  induction ls generalizing v s with
  | nil => rfl
  | cons l ls ih =>
    cases v with
    | promise id =>
      rw [chain,effect,AsyncPromiseOrder.chain]
      dsimp only
      rw [Flow.Linear.resume,listen_eq]
      cases s.listen id (.client l) with
      | none => rfl
      | some t => exact ih _ t
    | _ => rfl

end JsProof.Test262.AsyncPromiseOrderComposition
