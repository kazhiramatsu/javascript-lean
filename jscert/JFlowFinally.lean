import FlowControl
import Test262ThrowValueLaws
import JTryExecution

/-!
Compare all finalizer paths to the independent Test262 control model,
including effects after return, break, continue, or throw. The payload
distinguishes native exceptions from arbitrary thrown JavaScript values.
Normal statement values are unobserved in the function-body fragment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.FlowBridge
open JsProof.Flow JsProof.Test262
set_option maxRecDepth 14000
set_option maxHeartbeats 5000000

inductive Payload where
  | js (v : Val)
  | typeError
  | rangeError
  | referenceError
  | syntaxError

def undef := Payload.js .undef

def control : Exit Unit → TryFlow.Result Payload
  | .ok _ => .normal (some undef)
  | .error (.ret v) => .returned (.js v)
  | .error (.throwValue v) => .thrown (.js v)
  | .error .typeError => .thrown .typeError
  | .error .rangeError => .thrown .rangeError
  | .error .referenceError => .thrown .referenceError
  | .error .syntaxError => .thrown .syntaxError
  | .error .breakLoop => .stop none (some undef)
  | .error .nextLoop => .next none (some undef)

def decode : TryFlow.Result Payload → Option (Exit Unit)
  | .normal (some (.js (.primitive .undef))) => some (.ok ())
  | .returned (.js v) => some (.error (.ret v))
  | .thrown (.js v) => some (.error (.throwValue v))
  | .thrown .typeError => some (.error .typeError)
  | .thrown .rangeError => some (.error .rangeError)
  | .thrown .referenceError => some (.error .referenceError)
  | .thrown .syntaxError => some (.error .syntaxError)
  | .stop none (some (.js (.primitive .undef))) => some (.error .breakLoop)
  | .next none (some (.js (.primitive .undef))) => some (.error .nextLoop)
  | _ => none

theorem decode_control (x : Exit Unit) : decode (control x) = some x := by
  cases x with
  | ok _ => rfl
  | error a => cases a <;> rfl

theorem control_injective {x y} (eq : control x = control y) : x = y :=
  Option.some.inj ((decode_control x).symm.trans ((congrArg decode eq).trans (decode_control y)))

theorem filled (x : Exit Unit) : (control x).fill undef = control x := by
  cases x with
  | ok _ => rfl
  | error a => cases a <;> rfl

variable {sys : Machine} {s u t : World} {x y z : Exit Unit} {n k : Nat}
  {p f : Action Unit}

def action (sys : Machine) (n : Nat) (p : Action Unit) : TryFlow.Action World Payload :=
  fun s => match Flow.run sys.expand n p s with
  | .done x t => some (control x, t)
  | .exhausted | .blocked _ => none

theorem done_action (h : Flow.run sys.expand n p s = .done x t) :
    action sys n p s = some (control x,t) := by
  rw [action,h]

theorem action_done {out : TryFlow.Outcome World Payload}
    (h : action sys n p s = some out) :
    ∃ a t, Flow.run sys.expand n p s = .done a t ∧ out = (control a,t) := by
  unfold action at h
  cases r : Flow.run sys.expand n p s with
  | done a t =>
    rw [r] at h
    exact ⟨a,t,rfl,(Option.some.inj h).symm⟩
  | blocked _ | exhausted => rw [r] at h; contradiction

theorem compose (body : Flow.run sys.expand n p s = .done x u)
    (after : Flow.run sys.expand k f u = .done y t) :
    TryFlow.Execution undef (action sys n p) none (some (action sys k f))
      s (control (resume x y),t) := by
  cases y with
  | ok _ =>
    have h := TryFlow.normal_keeps (u := undef) (done_action body) .absent
      (f := action sys k f) (slot := some undef) (w := t) (done_action after)
    rw [filled] at h
    exact h
  | error a =>
    have abrupt : (control (.error a)).normalExit = false := by cases a <;> rfl
    have h := TryFlow.abrupt_replaces (u := undef) (done_action body) .absent
      (f := action sys k f) (w := t) (done_action after) abrupt
    rw [filled] at h
    exact h

theorem finalizer_present {first final : TryFlow.Outcome World Payload}
    {act : TryFlow.Action World Payload}
    (h : TryFlow.Cleaned undef (some act) first final) :
    ∃ out, act first.2 = some out := by
  cases h with
  | normal hit _ | abrupt hit _ => exact ⟨_,hit⟩

/-- No assumption that either subcomputation terminates. Each model
can reconstruct the other model's *completed* runs. -/
theorem cleanup_iff : Runs sys.erase (Act.cleanup p f) s z t ↔
    ∃ n k, TryFlow.Execution undef (action sys n p) none (some (action sys k f))
      s (control z,t) := by
  constructor
  · intro h
    obtain ⟨a,w,b,first,second,rfl⟩ := Runs.cleanup_iff.mp h
    obtain ⟨n,body⟩ := Flow.run_iff.mp first
    obtain ⟨k,last⟩ := Flow.run_iff.mp second
    exact ⟨n,k,compose body last⟩
  · rintro ⟨n,k,exec⟩
    have inv := exec
    obtain ⟨r,prior,first,handled,cleaned⟩ := inv
    cases handled
    obtain ⟨a,w,body,rfl⟩ := action_done first
    obtain ⟨pair,hit⟩ := finalizer_present cleaned
    obtain ⟨b,v,last,rfl⟩ := action_done hit
    have eq := exec.deterministic (compose body last)
    obtain ⟨values,states⟩ := Prod.mk.inj eq
    cases control_injective values
    cases states
    exact (Flow.run_iff.mpr ⟨_,body⟩).cleanup (Flow.run_iff.mpr ⟨_,last⟩)

end JsProof.JSCert.FlowBridge
