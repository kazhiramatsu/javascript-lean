import FlowAsyncReentryInspect

/-!
The first observer checks the iterator result before it submits the
third request. If the generator is still executing the new capability
stays pending. A completed generator can settle it immediately.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncReentryComposition
open AsyncReentry
open AsyncGeneratorQueue (Step Continuation Response beginRequest)
open Values (Datum Text)
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

def submit (a : Actor) (id : Nat) : Emit :=
  let t := {a with queue := a.queue.push id,seen := some a.phase}
  match a.phase with
  | .executing => .done (t,[.alloc])
  | .completed =>
    (suspendOrReply t (id+1) id (beginRequest id .completed .next)).bind
      fun reply => .done (reply.1,.alloc :: reply.2)
  | .draining => .blocked "return in progress"

theorem submit_eq (a id w) :
    effect (submit a id) w = (submitLast a id).map (fun x => (x,w)) := by
  unfold submit submitLast
  dsimp only
  cases a.phase with
  | executing | draining => rfl
  | completed =>
    dsimp only
    rw [Flow.Linear.sequence,reply_eq]
    rcases finish _ _ _ _ with _|⟨_,_⟩ <;> rfl

theorem queued (a id w) (h : a.phase = .executing) :
    effect (submit a id) w = some (({a with queue := a.queue.push id,seen := some .executing},
      [.alloc]),w) := by
  rw [submit_eq,queue_while_executing a id h]
  rfl

theorem immediate (a id w) (h : a.phase = .completed) (empty : a.queue.pending = []) :
    effect (submit a id) w = some (({a with phase := .completed,seen := some .completed,queue := ((a.queue.push id).reply id AsyncGeneratorRequests.ended []).close},
      [.alloc,.settle id (AsyncGeneratorRequests.ended.result id)]),w) := by
  rw [submit_eq,immediate_when_completed a id h empty]
  rfl

def startLast (p : Client) (fresh : Nat) (a : Actor) (out : Async.Outcome) (dst : Nat) :
    Emit :=
  match p with
  | .nested _ _ _ test _ =>
    (receive a 0 out).bind fun r =>
      match r with
      | .item val done =>
        let b := resultFields a val done test
        insist (b.checks.all id) <|
          (submit b fresh).bind fun issued =>
            .done (issued.1, issued.2 ++ watch fresh (fresh+1) (.last fresh (fresh+1)) ++ [success dst])
      | .reject _ => .blocked "first request rejected"
  | _ => .blocked "no nested request"

theorem startLast_eq (p fresh a out dst w) :
    effect (startLast p fresh a out dst) w =
      (first p fresh a out dst).map (fun x => (x,w)) := by
  cases p with
  | one | message => rfl
  | nested _ _ _ test _ =>
    rw [startLast,Flow.Linear.sequence,receive_eq,first]
    dsimp only
    rcases delivered _ _ _ with _|⟨v,d⟩|⟨e⟩
    · rfl
    · dsimp only [bind,Option.bind,Option.map]
      cases (resultFields a v d test).checks.all id
      · rfl
      · change effect (Flow.Plan.bind (submit _ _) _) w =
          Option.map _ (Option.bind (submitLast _ _) _)
        rw [Flow.Linear.sequence,submit_eq]
        rcases submitLast _ _ with _|⟨_,_⟩ <;> rfl
    · rfl

end JsProof.Test262.AsyncReentryComposition
