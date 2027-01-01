import FlowAsyncPromiseCapabilityIterator
import Test262AsyncPromiseCapabilityRace

/-!
Capture a resolver during an overridden static call. Reusing it for
the same promise must take the self-resolution path. The custom
receiver can trigger a different thenable in a subsequent job.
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


def staticCall (v : Async.Value) : Compiled (staticResolve v) := by
  unfold staticResolve
  refine bind inspect fun s => ?_
  cases s.override with
  | true => exact bind (note (.identity v)) fun _ => ret v
  | false =>
    refine bind (castValue .intrinsic v) fun r => ?_
    cases r with
    | normal x => exact ret x
    | abrupt => exact halt

def save (v : Async.Value) : Compiled (saveResolver v) := by
  unfold saveResolver
  refine bind grant fun cap => ?_
  refine bind (staticCall v) fun input => ?_
  refine bind (expose input cap) fun _ => ?_
  refine bind inspect fun s => ?_
  cases own s with
  | none => exact halt
  | some pair =>
    refine bind (note (.capture pair)) fun _ => ?_
    exact bind (assign "self" (.promise cap.dest)) fun _ => ret cap

def captureCall : Compiled capture := by
  unfold capture
  refine bind (assign "resolve" Async.undef) fun _ => ?_
  refine bind (make false) fun v => ?_
  refine bind (install v [.save "resolve" false]) fun _ => ?_
  refine bind (overrideOn true) fun _ => ?_
  refine bind (save v) fun cap => ?_
  exact bind (overrideOn false) fun _ => ret cap

def savedRace : Compiled raceSelf := by
  unfold raceSelf
  refine bind captureCall fun cap => ?_
  let st := PromiseMethod.Statement.invoke "resolve" (.read "self")
  refine bind (localStep (fun w => PromiseMethod.execute w st) PromiseMethod.Segment.execute
    (PromiseMethodComposition.statement st)
    (fun w => PromiseNative.changed (PromiseMethodComposition.statement_exact w st))) fun _ => ?_
  exact ret cap

def savedResolve : Compiled resolveSelf := by
  unfold resolveSelf
  refine bind grant fun cap => ?_
  refine bind (castValue (.returning cap) (.promise cap.dest)) fun r => ?_
  cases r with
  | normal => exact ret cap
  | abrupt => exact halt

def selfCall (race : Bool) : Compiled (selfInput race) := by
  cases race with
  | true => exact savedRace
  | false => exact savedResolve

def custom : Compiled customRace := by
  unfold customRace
  refine bind (make false) fun v => ?_
  refine bind (assign "value" v) fun _ => ?_
  refine bind (make false) fun bridge => ?_
  refine bind (assign "thenableValue" bridge) fun _ => ?_
  refine bind (install bridge methodCode) fun _ => ?_
  refine bind grant fun input => ?_
  refine bind (tryResult input Async.unitResult) fun _ => ?_
  refine bind (install (.promise input.dest) [.invoke false (.read "thenableValue")]) fun _ => ?_
  refine bind grant fun output => ?_
  refine bind (staticCall (.promise input.dest)) fun receiver => ?_
  exact bind (expose receiver output) fun _ => ret output

theorem custom_queue :
    ∃ t, Flow.VM.Trace expansion (Flow.VM.start custom.code {})
      (Flow.VM.start (.done ⟨1,1⟩) t) ∧ t.world.tasks.queue = [deferred] ∧
        (∀ later, t.world.attempt ⟨1,1⟩ later = some t.world) ∧
        ∃ u, PromiseMethod.engine.step t.world = some u ∧
          u.tasks.lookup 1 = some (.settled (.fulfilled (.object 0))) ∧
          u.tasks.queue = [] ∧ u.claimed = [2,1,0] := by
  obtain ⟨s,h,_,_,_,_,_,q,left,run⟩ := transfer
  exact ⟨s,custom.trace.mpr h,q,left,run⟩

end JsProof.Test262.AsyncPromiseCapabilityComposition
