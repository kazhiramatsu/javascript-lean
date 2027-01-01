import FlowAsyncPromiseCapabilityRace

/-!
A derived capability can return a normal object. Its then path
subscribes directly to the source without a result-promise slot.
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


def forward (p : Pair) : Compiled (nativeStep (subscribe p) subscribe_local) :=
  localStep (subscribe p) subscribe_local
    (AsyncTaskComposition.operation PromiseNative.tasks (.on p.dest (passTag p)))
    (fun s => by
      rw [AsyncTaskComposition.operation_eq,subscribe]
      change (s.tasks.subscribe p.dest (passTag p)).map _ = _
      cases s.tasks.subscribe p.dest (passTag p) <;> rfl)

def customThen (input : Pair) (cap : Capability) : Compiled (externalThen input cap) := by
  unfold externalThen
  cases cap.resolve with
  | external b =>
    cases b with
    | true => exact halt
    | false =>
      dsimp only
      cases cap.reject with
      | external b =>
        cases b with
        | false => exact halt
        | true =>
          refine bind (forward input) fun _ => ?_
          exact bind (note (.observe input.dest cap.result)) fun _ => ret cap.result
      | _ => exact halt
  | _ => exact halt

def subclass : Compiled derived := by
  unfold derived
  refine bind (make false) fun obj => ?_
  refine bind (assign "object" obj) fun _ => ?_
  refine bind inspect fun s => ?_
  refine bind (castValue (.subclass obj) obj) fun r => ?_
  cases r with
  | abrupt => exact halt
  | normal =>
    refine bind (derivedOn true) fun _ => ?_
    refine bind (build (.subclass obj)) fun child => ?_
    refine bind (customThen s.world.fresh child) fun v => ?_
    refine bind (assign "q" v) fun _ => ?_
    refine bind (derivedOn false) fun _ => ?_
    refine bind (verifyTest (.same (.read "q") (.read "object"))) fun _ => ?_
    exact ret _

theorem only_source :
    ∃ s, Flow.VM.Trace expansion (Flow.VM.start subclass.code {})
      (Flow.VM.start (.done ⟨⟨0,0⟩,.object 0⟩) s) ∧
      s.bad = false ∧ s.world.tasks.fresh = 1 ∧
      s.world.tasks.lookup 0 = some (.settled (.fulfilled (.object 0))) ∧
      s.world.tasks.queue = [(passTag ⟨0,0⟩,.fulfilled (.object 0))] ∧
      s.world.host.trace = [.check true] ∧
      s.actions = [.derived true,.explicit (.object 0),.observe 0 (.object 0),.derived false] := by
  obtain ⟨s,h,ok⟩ := no_result_slot
  exact ⟨s,subclass.trace.mpr h,ok⟩

end JsProof.Test262.AsyncPromiseCapabilityComposition
