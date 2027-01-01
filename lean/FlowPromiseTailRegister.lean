import FlowPromiseTailSpecies
import FlowAsyncPromiseFinallyDispatch
import Test262PromiseTailRegister

/-! The same constructor, native resolution and listener plans are used
for the synchronous launch and for registrations during job delivery.
Observation counters and captured species survive each inner call. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseTailComposition
open PromiseTail
open Objects (ObjectId Key)
open PromiseMethod (Pair Job)
open Async (Outcome)
open AsyncPromiseFinally (Constructor Cause)
open Flow.Linear
open Flow.Linear.Query (eval)

def core : Projection AsyncPromiseFinally.State State :=
  projection State.core State.withCore (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def world : Projection PromiseMethod.World State :=
  projection State.world (fun s w => s.withCore (s.core.replace w))
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def ready (family : Constructor) (cause : Cause) (r : Outcome) : Task Nat :=
  core.lift id (AsyncPromiseFinallyComposition.beginWith family cause r)

theorem ready_eq (family : Constructor) (cause : Cause) (r : Outcome) (s : State) :
    effect (ready family cause r) s =
      (AsyncPromiseFinally.immediate s.core family cause r).map (fun p => (p.1,s.withCore p.2)) := by
  rw [ready,lift_eq,AsyncPromiseFinallyComposition.beginWith_eq]; rfl

def claim (cap : Pair) (r : Outcome) : Task Unit :=
  core.lift id (AsyncPromiseFinallyComposition.attempt cap r)

theorem claim_eq (cap : Pair) (r : Outcome) (s : State) :
    store (claim cap r) s = (s.core.attempt cap r).map s.withCore := by
  rw [claim,lift_store,AsyncPromiseFinallyComposition.attempt_eq]; rfl

def listen (source : Nat) (k : Subscription) (family : Constructor) : Task Pair :=
  (core.lift id (AsyncPromiseFinallyComposition.construct family k.route.cause)).bind fun child =>
    (world.lift id (PromiseNative.listen source child.dest (k.encode child))).bind fun _ =>
      .read fun t =>
        let call := AsyncPromiseFinally.Call.mk source k.route child true k.route.arguments.length
        let after := {t.core with calls := t.core.calls ++ [call]}
        .write {t with core := after, observers := k.mark t child} (.done child)

theorem listen_eq (source : Nat) (k : Subscription) (family : Constructor) (s : State) :
    effect (listen source k family) s =
      let child := s.world.fresh
      let after := AsyncPromiseFinally.constructPromise s.core family k.route.cause
      after.world.listen source child.dest (k.encode child) >>= fun w =>
        let call := AsyncPromiseFinally.Call.mk source k.route child true k.route.arguments.length
        let next := {after with world := w,calls := after.calls ++ [call]}
        some (child,{s with core := next,observers := k.mark s child}) := by
  rw [listen,sequence,lift_eq,AsyncPromiseFinallyComposition.construct_eq]
  dsimp only [Option.map,Option.bind_eq_bind,Option.bind,id]
  rw [Flow.Linear.resume,lift_store,PromiseNative.listen_eq]
  dsimp only [core,world,projection,State.world,State.withCore]
  cases (AsyncPromiseFinally.constructPromise s.core family k.route.cause).world.listen
      source s.core.world.fresh.dest (k.encode s.core.world.fresh) with
  | none => rfl
  | some w => cases k <;> rfl

def subscribe (source : Nat) (k : Subscription) : Task Pair :=
  (choose source).bind (listen source k)

theorem subscribe_eq (source : Nat) (k : Subscription) (s : State) :
    effect (subscribe source k) s = register s source k := by
  rw [subscribe,sequence,choose_eq,register]
  cases lookupSpecies s source with
  | none => rfl
  | some pair =>
    obtain ⟨family,t⟩ := pair
    exact listen_eq source k family t

end JsProof.Test262.PromiseTailComposition
