import FlowAsyncPromiseCapabilityOps
import Test262AsyncPromiseCapabilityConstructor

/-!
An intrinsic constructor allocates a fresh pair. A capability may also
reuse a saved pair, return a separate object, or throw in its resolve
function. A JavaScript throw is carried to the caller with its effects.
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


def build (b : Builder) : Compiled (construct b) := by
  cases b with
  | intrinsic => exact bind grant fun cap => ret (native cap)
  | custom reason replace =>
    unfold construct
    refine bind inspect fun s => ?_
    refine bind (note (.create s.world.tasks.fresh)) fun _ => ?_
    refine bind grant fun cap => ?_
    exact bind (note (.enter cap.dest)) fun _ => ret (supplied cap reason replace)
  | returning saved =>
    exact bind (note (.explicit (.promise saved.dest))) fun _ => ret (native saved)
  | subclass v =>
    unfold construct
    refine bind inspect fun s => ?_
    cases s.bad with
    | false => exact bind grant fun cap => ret (native cap)
    | true => exact bind (note (.explicit v)) fun _ => ret (Capability.mk v (.external false) (.external true))

def reason (e : Reason) : Compiled e.value := by
  cases e with
  | saved v => exact ret v
  | fresh => exact make true

def call (f : Resolver) (v : Async.Value) : Compiled (f.invoke v) := by
  cases f with
  | native cap b => exact bind (tryResult cap (Async.outcome b v)) fun _ => ret (Completion.normal ())
  | raising id e =>
    unfold Resolver.invoke
    refine bind (reason e) fun err => ?_
    exact bind (note (.throws id v err)) fun _ => ret (Completion.abrupt (α := Unit) err)
  | rejecting cap b =>
    unfold Resolver.invoke
    cases b
    · refine bind (ret v) fun w => ?_
      refine bind (note (.reject cap.dest v w)) fun _ => ?_
      exact bind (tryResult cap (.rejected w)) fun _ => ret (Completion.normal ())
    · refine bind (make true) fun w => ?_
      refine bind (note (.reject cap.dest v w)) fun _ => ?_
      exact bind (tryResult cap (.rejected w)) fun _ => ret (Completion.normal ())
  | external => exact halt

def allocateAndResolve (b : Builder) (v : Async.Value) : Compiled (do
    let c ← construct b
    match ← c.resolve.invoke v with
    | .normal () => return Completion.normal c.result
    | .abrupt e => return .abrupt e) := by
  refine bind (build b) fun c => ?_
  refine bind (call c.resolve v) fun r => ?_
  cases r <;> exact ret _

def castValue (b : Builder) (v : Async.Value) : Compiled (resolveAs b v) := by
  cases b with
  | intrinsic =>
    cases v with
    | promise i => exact bind (note (.cast i)) fun _ => ret (Completion.normal (Async.Value.promise i))
    | _ => exact allocateAndResolve .intrinsic _
  | _ => exact allocateAndResolve _ _

theorem abrupt (s t : State) (f : Resolver) (v e : Async.Value) :
    Flow.VM.Trace expansion (Flow.VM.start (call f v).code s)
      (Flow.VM.start (.done (.abrupt e)) t) ↔
      (f.invoke v).erase s = some (.abrupt e,t) := (call f v).trace

end JsProof.Test262.AsyncPromiseCapabilityComposition
