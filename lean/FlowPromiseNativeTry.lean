import FlowPromiseNative
import Test262AsyncPromiseTryCall

/-!
The callback runs synchronously after allocation. Its result is a
fulfilment or rejection candidate passed to the original resolver pair.
A rejected result remains an observable completion of the call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseNative
open PromiseMethod (World Pair Link Head Tag)
open PromiseMethodComposition (Small)
open Flow.Linear (Code effect expansion machine store)
open Flow (Runs)

open AsyncPromiseTry (Body Family Invocation)

def callback (args : List Async.Value) : Body → Small Async.Outcome
  | .exit abrupt v => .done (Async.outcome abrupt v)
  | .raiseTest => .read fun s =>
    .write {s with nextObject := s.nextObject+1} (.done (.rejected (.testError s.nextObject)))
  | .arguments expected => .read fun s =>
    let r := AsyncPromiseTry.test s (AsyncPromiseTry.checkArgs args expected)
    .write r.2 (.done r.1)

def call (args : List Async.Value) (body : Body) : Small Async.Outcome :=
  .read fun s => .write (s.log (.argumentCount args.length)) (callback args body)

theorem call_eq (args : List Async.Value) (body : Body) (s : World) :
    effect (call args body) s = some (AsyncPromiseTry.call s args body) := by
  cases body <;> rfl

def perform (cap : Pair) (family : Family) (args : List Async.Value) (body : Body) :
    Small Invocation :=
  (call args body).bind fun r =>
    (attempt cap r).bind fun _ => .done ⟨cap,family,Async.undef,args,r⟩

theorem perform_eq (cap : Pair) (family : Family) (args : List Async.Value)
    (body : Body) (s : World) :
    effect (perform cap family args body) s =
      (let (r,t) := AsyncPromiseTry.call s args body
       (t.attempt cap r).map (fun w => (⟨cap,family,Async.undef,args,r⟩,w))) := by
  rw [perform,Flow.Linear.sequence,call_eq]
  cases AsyncPromiseTry.call s args body with
  | mk r t =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [Flow.Linear.resume,attempt_eq]
    cases t.attempt cap r <;> rfl

def invoke (family : Family) (args : List Async.Value) (body : Body) : Small Invocation :=
  grant.bind fun cap => perform cap family args body

theorem invoke_eq (family : Family) (args : List Async.Value) (body : Body) (s : World) :
    effect (invoke family args body) s = AsyncPromiseTry.invoke s family args body := by
  rw [invoke,Flow.Linear.sequence,grant_eq,AsyncPromiseTry.invoke]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [perform_eq]
  cases AsyncPromiseTry.call s.allocate args body with
  | mk r t => dsimp only; cases t.attempt s.fresh r <;> rfl

theorem invoke_iff {family : Family} {args : List Async.Value} {body : Body}
    {s t : World} {x : Invocation} :
    Flow.VM.Trace expansion (Flow.VM.start (invoke family args body) s)
      (Flow.VM.start (.done x) t) ↔ AsyncPromiseTry.Performed s family args body x t := by
  rw [Flow.Linear.trace_iff,invoke_eq,AsyncPromiseTry.invoke_iff]

end JsProof.Test262.PromiseNative
