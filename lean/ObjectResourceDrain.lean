import ObjectResourceErrors
import ObjectAssignPlan

/-! Synchronous part of DisposeResources. Every supported call
returns its own updated heap. Throwing changes the saved completion
and proceeds to the next entry in exactly the same traversal. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Resources
variable {S A : Type}

def syncCall (e : Entry) : Option Invocation :=
  if e.asyncOnly then none else e.invocation

def drain (proto : ObjectId) (invoke : Invoke S) :
    List Entry → Pending A → State S → Option (Pending A × State S)
  | [],prior,h => some (prior,h)
  | e :: rest,prior,h => do
    let call ← syncCall e
    let answer ← invoke call h
    let (next,t) := combine proto prior answer
    drain proto invoke rest next t

/-- Relational rules keep invocation, exceptional control flow and
the allocation of a fresh suppression object as separate premises. -/
inductive Drained (proto : ObjectId) (invoke : Invoke S) :
    List Entry → Pending A → State S → Pending A × State S → Prop where
  | nil : Drained proto invoke [] c h (c,h)
  | normal : syncCall e = some call → invoke call h = some (.ok v,t) →
      Drained proto invoke rest c t out → Drained proto invoke (e :: rest) c h out
  | first : syncCall e = some call → invoke call h = some (.error err,t) →
      Drained proto invoke rest (.error err) t out →
      Drained proto invoke (e :: rest) (.ok a) h out
  | additional : syncCall e = some call → invoke call h = some (.error err,t) →
      suppress proto err prev t = (i,u) →
      Drained proto invoke rest (.error (.object i)) u out →
      Drained proto invoke (e :: rest) (.error prev) h out

variable {proto : ObjectId} {invoke : Invoke S} {entries : List Entry}
  {prior : Pending A} {h : State S} {out : Pending A × State S}

theorem drain_iff :
    drain proto invoke entries prior h = some out ↔ Drained proto invoke entries prior h out := by
  constructor
  · induction entries generalizing prior h with
    | nil => intro ok; cases ok; exact .nil
    | cons e rest ih =>
      intro ok
      rw [drain] at ok
      obtain ⟨call,target,run⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨⟨answer,t⟩,got,last⟩ := Assign.bind_some_iff.mp run
      cases answer with
      | ok v => exact .normal target got (ih last)
      | error err =>
        cases prior with
        | ok a => exact .first target got (ih last)
        | error prev =>
          exact .additional target got (Prod.ext rfl rfl) (ih last)
  · intro done
    induction done with
    | nil => rfl
    | normal target got _ ih | first target got _ ih =>
      rw [drain,target]
      simp only [Option.bind_eq_bind,Option.bind_some,got]
      exact ih
    | additional target got made _ ih =>
      rw [drain,target]
      simp only [Option.bind_eq_bind,Option.bind_some,got,combine,made]
      exact ih

theorem deterministic {other : Pending A × State S}
    (a : Drained proto invoke entries prior h out)
    (b : Drained proto invoke entries prior h other) : out = other :=
  Option.some.inj ((drain_iff.mpr a).symm.trans (drain_iff.mpr b))

/-- Disposing newer registrations, then older registrations, threads
all user effects and failures, including an existing pending throw. -/
theorem append (proto : ObjectId) (invoke : Invoke S) (newer older : List Entry)
    (prior : Pending A) (h : State S) :
    drain proto invoke (newer ++ older) prior h =
      (drain proto invoke newer prior h).bind (fun r => drain proto invoke older r.1 r.2) := by
  induction newer generalizing prior h with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.cons_append,drain,Option.bind_eq_bind]
    cases syncCall e with
    | none => rfl
    | some call =>
      simp only [Option.bind_some]
      cases invoke call h with
      | none => rfl
      | some result => exact ih ..

def dispose (proto : ObjectId) (invoke : Invoke S) (x : Value) (h : State S) :
    Option (Except Failure (Pending Value) × State S) := do
  match beginDispose .sync x h with
  | (.normal taken,t) =>
    let (c,u) ← drain proto invoke taken (.ok .undef) t
    return (.ok c,u)
  | (.typeError,t) => return (.error .typeError,t)
  | _ => none

theorem repeat_dispose {i : ObjectId} (hit : h.extra.stacks i = some (.sync,.disposed))
    (proto : ObjectId) (invoke : Invoke S) :
    dispose proto invoke (.object i) h = some (.ok (.ok .undef),h) := by
  rw [dispose,(closed hit).2.2]
  rfl

theorem sync_started {i : ObjectId} (hit : h.extra.stacks i = some (.sync,.pending entries))
    (proto : ObjectId) (invoke : Invoke S) :
    let t := install i .sync .disposed h
    dispose proto invoke (.object i) h =
      (drain proto invoke entries (.ok .undef : Pending Value) t).bind
        (fun r => some (.ok r.1,r.2)) := by
  rw [dispose,(started hit).2.1]
  rfl

end JsProof.Objects.Resources
