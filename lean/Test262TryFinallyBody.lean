import Test262TryFinallyCall

/-!
The two own data properties hold counters. A reverse trace records entry and the caught payload. Exact arithmetic for JavaScript is needed only for the zero-to-one increments after reset. The generic counter theorem uses unbounded mathematical counts.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryFinally
open JsProof.Values (Text)
open TryFlow (Action Handler)

inductive Payload where
  | undef
  | text (msg : Text)
  | error (msg : Text)
  deriving Lean.ToExpr, DecidableEq

inductive Step where
  | normal (msg : Text)
  | give (msg : Text)
  | raise (msg : Text)
  | fail (msg : Text)
  deriving Lean.ToExpr

def Step.done : Step → TryFlow.Result Payload
  | .normal x => .normal (some (.text x))
  | .give x => .returned (.text x)
  | .raise x => .thrown (.text x)
  | .fail x => .thrown (.error x)

def Step.exit (fallback : Text) : Step → Except Payload Payload
  | .normal _ => .ok (.text fallback)
  | .give x => .ok (.text x)
  | .raise x => .error (.text x)
  | .fail x => .error (.error x)

theorem Step.discharged (x : Step) (fallback : Text) :
    TryFlow.Discharged (.text fallback) (x.done.fill .undef) (x.exit fallback) := by
  cases x with
  | normal => exact .fallbackValue
  | give => exact .returned
  | raise | fail => exact .thrown

inductive Effect where
  | enter
  | caught (x : Payload)
  | cleanup
  deriving DecidableEq

structure Store where
  catches : Nat := 0
  finalizers : Nat := 0
  log : List Effect := []

def enter (s : Store) : Store := {s with log := .enter :: s.log}

def caught (x : Payload) (s : Store) : Store :=
  {s with catches := s.catches + 1, log := .caught x :: s.log}

def clean (s : Store) : Store :=
  {s with finalizers := s.finalizers + 1, log := .cleanup :: s.log}

structure Body where
  attempt : Step
  rescue : Step
  always : Step
  fallback : Text
  deriving Lean.ToExpr

def Body.begin (b : Body) : Action Store Payload := fun s =>
  some (b.attempt.done,enter s)

def Body.handle (b : Body) : Handler Store Payload := fun x s =>
  some (b.rescue.done,caught x s)

def Body.finish (b : Body) : Action Store Payload := fun s =>
  some (b.always.done,clean s)

def Body.invoke (b : Body) :=
  TryFlow.call .undef (.text b.fallback) b.begin (some b.handle) (some b.finish)

def Body.Called (b : Body) :=
  TryFlow.Called .undef (.text b.fallback) b.begin (some b.handle) (some b.finish)

theorem invoke_iff {b : Body} {s v t} : b.invoke s = some (v,t) ↔ b.Called s v t :=
  TryFlow.call_iff

def Body.prior (b : Body) : Step :=
  if b.attempt.done.fault.isSome then b.rescue else b.attempt

def Body.out (b : Body) : Except Payload Payload :=
  if b.always.done.normalExit then b.prior.exit b.fallback
  else b.always.exit b.fallback

def Body.beforeCleanup (b : Body) (s : Store) : Store :=
  match b.attempt.done.fault with
  | some x => caught x (enter s)
  | none => enter s

def Body.after (b : Body) (s : Store) := clean (b.beforeCleanup s)

theorem Body.handled (b : Body) (s : Store) :
    TryFlow.Handled (some b.handle) (b.attempt.done,enter s)
      (b.prior.done,b.beforeCleanup s) := by
  unfold prior beforeCleanup
  cases e : b.attempt.done.fault with
  | none => exact .bypass e
  | some x => exact .caught e rfl

theorem Body.progress (b : Body) (s : Store) : b.Called s b.out (b.after s) := by
  have h : b.begin s = some (b.attempt.done,enter s) := rfl
  have f : b.finish (b.beforeCleanup s) = some (b.always.done,b.after s) := rfl
  unfold out
  cases eq : b.always.done.normalExit with
  | false =>
    exact ⟨_,TryFlow.abrupt_replaces (e := b.always.done) h (b.handled s) f eq,
             b.always.discharged _⟩
  | true =>
    cases a : b.always with
    | normal msg =>
      rw [a] at f
      exact TryFlow.cleanup_normal (slot := some (Payload.text msg)) h (b.handled s) f
        (b.prior.discharged _)
    | _ => rw [a] at eq;cases eq

theorem Body.invoked (b : Body) (s : Store) :
    b.invoke s = some (b.out,b.after s) := invoke_iff.mpr (b.progress s)

theorem effects {b : Body} {s answer t} (ran : b.Called s answer t) :
    answer = b.out ∧ t.catches = s.catches + (if b.attempt.done.fault.isSome then 1 else 0) ∧
    t.finalizers = s.finalizers + 1 ∧
    t.log = .cleanup :: (match b.attempt.done.fault with
      | some x => .caught x :: .enter :: s.log
      | none => .enter :: s.log) := by
  obtain ⟨rfl,rfl⟩ := TryFlow.Called.deterministic ran (b.progress s)
  unfold Body.after Body.beforeCleanup
  cases b.attempt.done.fault <;> exact ⟨rfl,rfl,rfl,rfl⟩

end JsProof.Test262.TryFinally
