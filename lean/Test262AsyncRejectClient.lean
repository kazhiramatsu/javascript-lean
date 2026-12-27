import Test262AsyncRejectRoute
import Test262AsyncDelegatePlan

/-!
An inline rejecting callback runs in the first reaction. A separate
catch must first forward the rejection. If that separate handler throws
before the second request, the last promise is unhandled and $DONE is
never called. These are two observable failures.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncReject
open Async (Outcome unitResult)
open AsyncDelegate (Frame Client Selection enter select statusAfter nextCompleted
  completeCell secondChecks observeRequest recheck checked_again selected Assertion
  Expected Step secondOutcome rejectedAssertion respond)

def reason := Async.Value.object 3

def running (p : Program) : Option Frame := do
  let selected ← select p.form
  enter ⟨selected,0,.suspendedStart⟩

def active (p : Program) : Frame := ⟨p.form.selection,1,.executing⟩

theorem started (p : Program) : running p = some (active p) := by
  rw [running,selected]
  rfl

def closed (f : Frame) := {f with status := AsyncDelegate.Status.completed}

def client (p : Program) (f : Frame) : Option Client :=
  observeRequest (.reject p.expected none) 0 (closed f) (.failed .reason)

def observed : Expected → Client
  | .reason => ⟨[.isReason .reason],secondChecks completeCell,.retry⟩
  | .typeError => ⟨[.constructorType .reason],[],.caught⟩

theorem result (p : Program) (f : Frame) :
    client p f = some (observed p.expected) := by
  unfold client
  cases p.expected <;> rfl

def retry (c : Client) : Bool := decide (c.route = .retry)

theorem comparison (expected : Expected) :
    retry (observed expected) = true ↔ expected = .reason := by
  cases expected <;> decide

def sync (p : Program) (f : Frame) : Bool :=
  (Assertion.counter f.count p.expectedCount).holds &&
    recheck p.form f.selected.checked

theorem sync_iff (p : Program) :
    sync p (active p) = true ↔ (Assertion.counter 1 p.expectedCount).holds = true := by
  unfold sync active
  dsimp only
  rw [checked_again,Bool.and_true]

def forwarded (k : Nat) (ok : Bool) : List Step :=
  let r := Outcome.rejected reason
  let relay : Step := ⟨.reaction (.first,r),[.settle k r]⟩
  if ok then
    [relay,
     ⟨.reaction (.recover,r),
       [.alloc,.settle (k+2) secondOutcome,.alloc,.on (k+2) .second,
        .alloc,.on (k+3) .report,.settle (k+1) unitResult]⟩,
     ⟨.reaction (.second,secondOutcome),[.settle (k+3) unitResult]⟩,
     ⟨.reaction (.report,unitResult),[.settle (k+4) unitResult]⟩]
  else
    [relay,⟨.reaction (.recover,r),[.settle (k+1) rejectedAssertion]⟩]

def replies (listener : Listener) (k : Nat) (ok : Bool) : List Step :=
  match listener with
  | .separate => forwarded k ok
  | .inlineThen _ => respond k (.failed .reason) (if ok then .retry else .caught)

def plan (src : Source) (listener : Listener) (ok : Bool) :=
  jobs src.links reason ++ replies listener src.base ok

def report (listener : Listener) (x : Step) : Option Async.Value :=
  match listener,x.turn with
  | .separate,.reaction (.recover,_) => none
  | _,_ => x.notification

def reports (listener : Listener) (ok : Bool) : List Async.Value :=
  if ok then [Async.undef] else
    match listener with
    | .separate => []
    | .inlineThen _ => [.testError 18]

def unhandled (listener : Listener) (k : Nat) (ok : Bool) : List Nat :=
  if ok then [] else
    match listener with
    | .separate => [k+1]
    | .inlineThen _ => []

theorem ignore_extra (k : Nat) (ok : Bool) :
    replies (.inlineThen true) k ok = replies (.inlineThen false) k ok := rfl

theorem notifications (src : Source) (listener : Listener) (ok : Bool) :
    (plan src listener ok).filterMap (report listener) = reports listener ok := by
  cases src with
  | via p => cases p <;> cases listener <;> cases ok <;> rfl
  | _ => cases listener <;> cases ok <;> rfl

theorem reports_iff (l : Listener) (ok : Bool) :
    reports l ok = [Async.undef] ↔ ok = true := by
  cases l <;> cases ok
  all_goals first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | constructor <;> intro h <;> cases h

end JsProof.Test262.AsyncReject
