import Test262AsyncDelegateQueue

/-!
Promise 0 serves the first request. Awaiting the delegated next result
adds promise 1. The outer handler and the trailing catch/then each
allocate one more capability. A failed delegation with a successful
rejection handler creates three further promises. The nested observer
is queued *before* that handler returns. The catch without a fulfillment
handler then propagates undefined without calling $DONE.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncDelegate
open Async (Outcome unitResult undef)

def Delay.base : Delay → Nat
  | .none => 1
  | _ => 2

def Delay.host : Delay → Option Nat
  | .assimilating fn _ => some fn
  | _ => Option.none

def Observer.tail : Observer → Tag
  | .reject .. => .recover
  | .yieldValue _ => .report

def openRequest (d : Delay) (a : Answer) : List Command :=
  match d with
  | .none => [.alloc,.settle 0 a.outcome]
  | .awaiting r => [.alloc,.alloc,.settle 1 r.outcome,.on 1 .resume]
  | .assimilating .. => [.alloc,.alloc,.on 1 .resume]

def register (k : Nat) (tag : Tag) : List Command :=
  [.alloc,.on 0 .first,.alloc,.on k tag]

def launch (d : Delay) (a : Answer) (tag : Tag) : Option Machine := do
  let q ← AsyncEdge.issue {} (openRequest d a ++ register d.base tag)
  return ⟨d.host,q⟩

def wake (a : Answer) (r : Ready) : Step :=
  ⟨.reaction (.resume,r.outcome),[.settle 0 a.outcome]⟩

def Delay.steps (d : Delay) (a : Answer) : List Step :=
  match d with
  | .none => []
  | .awaiting r => [wake a r]
  | .assimilating fn r => [⟨.host fn,[.settle 1 r.outcome]⟩,wake a r]

def secondOutcome := Outcome.fulfilled (.object 17)

def respond (k : Nat) (a : Answer) (r : Route) : List Step :=
  match r with
  | .retry =>
    [⟨.reaction (.first,a.outcome),
       [.alloc,.settle (k+2) secondOutcome,.alloc,.on (k+2) .second,
        .alloc,.on (k+3) .report,.settle k unitResult]⟩,
     ⟨.reaction (.second,secondOutcome),[.settle (k+3) unitResult]⟩,
     ⟨.reaction (.recover,unitResult),[.settle (k+1) unitResult]⟩,
     ⟨.reaction (.report,unitResult),[.settle (k+4) unitResult]⟩]
  | .caught =>
    [⟨.reaction (.first,a.outcome),[.settle k rejectedAssertion]⟩,
     ⟨.reaction (.recover,rejectedAssertion),[.settle (k+1) unitResult]⟩]
  | _ =>
    [⟨.reaction (.first,a.outcome),[.settle k r.output]⟩,
     ⟨.reaction (.report,r.output),[.settle (k+1) unitResult]⟩]

def schedule (d : Delay) (a : Answer) (r : Route) :=
  d.steps a ++ respond d.base a r

def Step.notification (x : Step) : Option Async.Value :=
  match x.turn with
  | .reaction (.report,.fulfilled v)
  | .reaction (.report,.rejected v)
  | .reaction (.recover,.rejected v) => some v
  | _ => none

theorem one_report (d : Delay) (a : Answer) (r : Route) :
    (schedule d a r).filterMap Step.notification = [r.notification] := by
  cases d <;> cases r <;> rfl

def Route.handler : Route → Tag
  | .retry | .caught => .recover
  | _ => .report

theorem client_handler {p : Program} {o : Origin} {t : Process} {c : Client}
    (observed : client p o t = some c) : c.route.handler = p.observer.tail := by
  rw [client_result] at observed
  cases observed
  unfold decision
  cases p.observer <;> cases t.answer <;> try rfl
  all_goals dsimp only; split <;> rfl

def clean (s : Machine) : Prop :=
  s.host = none ∧ s.tasks.queue = [] ∧ s.tasks.unhandled = []

instance (s : Machine) : Decidable (clean s) := by unfold clean; infer_instance

end JsProof.Test262.AsyncDelegate
