import FlowAsyncPromiseCapabilityCore
import FlowAsyncPromiseMethodScript

/-!
Primitive state updates, function calls, captures and observation.
A native action uses the same PromiseMethod code as a direct script.
The action ledger is outside the projection and survives the call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseCapabilityComposition
open AsyncPromiseCapability hiding Flow
open PromiseMethod (Pair World Job)
open Flow.Linear (Code effect store fetch insist expansion)
open Flow.Linear.Builder (Fragment)
open Async (Outcome)


def mutate (op : World → World) (proof : ∀ w, PromiseMethod.Segment w (op w)) :
    Compiled (update op proof) :=
  ⟨.read fun s => .write {s with world := op s.world} (.done ()),fun _ => rfl⟩

def assign (name : String) (v : Async.Value) : Compiled (reserve name v) :=
  mutate (fun w => w.bind name (.value v)) (fun _ => .refl _)

def install (v : Async.Value) (ops : List PromiseMethod.Call) : Compiled (method v ops) :=
  mutate (fun w => PromiseMethod.install w v (.callable (.custom ops))) (fun _ => .refl _)

def tryResult (cap : Pair) (r : Outcome) : Compiled (attempt cap r) :=
  localStep _ PromiseMethod.Segment.attempt (PromiseNative.attempt cap r)
    (PromiseNative.attempt_eq cap r)

def verifyTest (op : PromiseMethod.Test) : Compiled (verify op) :=
  localStep _ PromiseMethod.Segment.verify (PromiseMethodComposition.statement (.test op))
    (fun s => PromiseNative.changed (PromiseMethodComposition.statement_exact s (.test op)))

def make (err : Bool) : Compiled (fresh err) := by
  unfold fresh
  refine bind inspect fun s => ?_
  refine bind (mutate (fun w => {w with nextObject := w.nextObject+1}) PromiseMethod.Segment.object)
    fun _ => ?_
  exact ret _

def expose (target : Async.Value) (cap : Pair) : Compiled (exposed target cap) := by
  unfold exposed
  refine bind inspect fun s => ?_
  dsimp only
  cases s.world.getThen target with
  | callable m =>
    cases m with
    | custom code =>
      exact localStep _ PromiseMethod.Segment.calls
        (PromiseMethodComposition.calls cap (some target) code)
        (fun w => PromiseNative.changed (PromiseMethodComposition.calls_exact w cap (some target) code))
    | _ => exact halt
  | _ => exact halt

theorem exposed_iff (target : Async.Value) (cap : Pair) (s t : State) :
    Flow.VM.Trace expansion (Flow.VM.start (expose target cap).code s)
      (Flow.VM.start (.done ()) t) ↔ (exposed target cap).erase s = some ((),t) :=
  (expose target cap).trace

end JsProof.Test262.AsyncPromiseCapabilityComposition
