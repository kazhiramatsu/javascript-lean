import FlowAsyncForWriteStartup

/-! Before notifying a listener, restore the outer arguments binding
    and execute its own checks on the assignment heap, in source order.
    An unexpected outcome bypasses the checks but is still delivered. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncForWriteComposition
open AsyncForWrite (World Job Exit)
open Destructuring (State)
open Flow (Runs)

open AsyncForWrite (Observer Listener protocol outside)
open AsyncForBinding (delivered)

def wantsError : Listener → Bool
  | .rejects .. | .rejection .. => true
  | _ => false

def checkPost (obs : Observer) (d : State) (k : State → Code Unit) : Code Unit :=
  select (guard (obs.checks.all AsyncForWrite.extra)) fun _ =>
    assign d (AssignmentComposition.many (AssignmentComposition.check false) obs.checks) fun
      | .error _,_ => .blocked "callback check failed"
      | .ok (),t => k t

def observe (obs : Observer) (d : State) (r : Async.Outcome)
    (k : State → Code Unit) : Code Unit :=
  if wantsError obs.listener != r.isRejection then k d else checkPost obs d k

variable {m : System}

private def post (obs : Observer) (d : State) : Option State := do
  guard (obs.checks.all AsyncForWrite.extra)
  let (.ok (),t) ← (Destructuring.commands (Destructuring.Write.observe false) obs.checks).run d
    | none
  return t

private theorem route (obs : Observer) (d : State) (r : Async.Outcome) :
    AsyncForWrite.observePost obs d r =
      if wantsError obs.listener != r.isRejection then some d else post obs d := by
  unfold AsyncForWrite.observePost
  cases obs.listener <;> rfl

theorem Installed.observe (fit : Installed m) (obs : Observer) (d : State) (r : Async.Outcome)
    {k : State → Code Unit} {f : State → Option World}
    (ok : ∀ t, Implements m (k t) (f t)) :
    Implements m (observe obs d r k) (AsyncForWrite.observePost obs d r >>= f) := by
  rw [AsyncForWriteComposition.observe,route]
  split
  · exact ok _
  · rw [checkPost,post]
    rw [nested]
    apply Implements.select
    intro _
    rw [nested]
    apply fit.assign (AssignmentComposition.many_exact (AssignmentComposition.check_exact _) _)
    intro out u
    cases out with
    | error => exact Implements.blocked
    | ok => exact ok _

def notify (dest : Nat) (r : Async.Outcome) (client : Listener) : AsyncGenComposition.Action :=
  match client, r with
  | .countOnly _, .rejected reason => AsyncGenComposition.settle dest (.rejected reason)
  | .rejection _, .rejected _ => AsyncGenComposition.settle dest Async.unitResult
  | _,_ => AsyncGenComposition.observe dest (client.action r) r

theorem notify_exact (s : AsyncGen.World) (dest : Nat) (r : Async.Outcome)
    (client : Listener) : AsyncGenComposition.Exact (notify dest r client) s
      (client.notify s dest r) := by
  cases client <;> cases r <;> simp only [notify,Listener.notify] <;> first
    | exact AsyncGenComposition.settle_exact _ _
    | exact AsyncGenComposition.observe_exact _ _ _

def inspect (p : AsyncForWrite.Program) (s : World) (dest : Nat) (result : Async.Outcome) :
    Code Unit :=
  match s.stage with
  | .written r d =>
    let check := observe p.observer (outside p.argumentsSlot s.start.outer d) result fun final =>
      generator (protocol p s.start.value)
        {s with core := s.core.push .inspect, stage := .observed r d final}
          (notify dest result p.observer.listener)
    select (guard (delivered p.form s.core r result)) fun _ =>
      match r with
      | .ok () =>
        select (guard (Destructuring.global d "iterCount" = some (.num s.core.count))) fun _ =>
          check
      | .error _ => check
  | _ => .blocked "missing or duplicate inspection"

theorem Installed.inspect (fit : Installed m) (p : AsyncForWrite.Program) (s : World)
    (dest : Nat) (result : Async.Outcome) :
    Implements m (inspect p s dest result) (AsyncForWrite.inspect p s dest result) := by
  rw [AsyncForWriteComposition.inspect,AsyncForWrite.inspect]
  cases s.stage with
  | written r d =>
    apply Implements.select
    intro _
    cases r with
    | error =>
      apply fit.observe
      exact fun _ => fit.generator _ _ (notify_exact _ _ _ _)
    | ok =>
      apply Implements.select
      intro _
      apply fit.observe
      exact fun _ => fit.generator _ _ (notify_exact _ _ _ _)
  | _ => exact Implements.blocked

end JsProof.Test262.AsyncForWriteComposition
