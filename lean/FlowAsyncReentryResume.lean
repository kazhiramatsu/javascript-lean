import FlowAsyncEdgePlan
import Test262AsyncReentryRules

/-!
The generator's pending request buffer is independent of the Promise job
queue. Completing a request settles the head before closing the remaining
requests. A pause subscribes a continuation without consuming the head.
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

abbrev Client := AsyncReentry.Program
abbrev Batch := Actor × List AsyncReentry.Op
abbrev Emit := Code World Batch

def complete (a : Actor) (id : Nat) (r : Response) : Emit :=
  match a.queue.pending with
  | [] => .blocked "no pending request"
  | n :: more =>
    insist (decide (id = n)) <|
      .done ({a with phase := .completed,queue := (a.queue.reply id r more).close},
        .settle id (r.result id) :: drain more)

def suspendOrReply (a : Actor) (fresh id : Nat) : Step → Emit
  | ⟨.pause (.scalar v) k,none⟩ => .done (a,waitOps fresh id v k)
  | ⟨.answer .completed r,none⟩ => complete a id r
  | _ => .blocked "unhandled generator continuation"

theorem reply_eq (a fresh id step w) : effect (suspendOrReply a fresh id step) w =
    (finish a fresh id step).map (fun x => (x,w)) := by
  obtain ⟨cmd,caught⟩ := step
  cases caught with
  | some =>
    cases cmd with
    | answer cursor _ => cases cursor <;> rfl
    | pause src _ => cases src <;> rfl
  | none =>
    cases cmd with
    | pause src _ => cases src <;> rfl
    | answer cursor r =>
      cases cursor with
      | start | body | cleanup => rfl
      | completed =>
        rw [suspendOrReply,complete,finish]
        cases a.queue.pending with
        | nil => rfl
        | cons n rest =>
          by_cases h : id = n
          · dsimp only [guard]
            rw [ite_eq_left h,decide_eq_true h]
            rfl
          · dsimp only [guard]
            rw [ite_eq_right h,decide_eq_false h]
            rfl

def transfer (a : Actor) (fresh : Nat) (inner : Interrupt) (tail : Tail) (r : Response) :
    Emit :=
  match a.queue.pending with
  | outer :: next :: rest =>
    insist (decide (outer = 0 ∧ next = 1)) <|
      let q := a.queue.reply outer r (next::rest)
      (suspendOrReply {a with queue := q} fresh next (afterYield next tail inner.request)).bind
        fun out => .done (out.1,.settle outer (r.result outer) :: out.2)
  | _ => .blocked "missing reentrant request"

theorem transfer_eq (a fresh i tail r w) :
    effect (transfer a fresh i tail r) w = (yielded a fresh i tail r).map (fun x => (x,w)) := by
  rw [transfer,yielded]
  rcases a.queue.pending with _|⟨x,_|⟨y,rest⟩⟩
  · rfl
  · rfl
  · by_cases ready : x = 0 ∧ y = 1
    · rcases ready with ⟨rfl,rfl⟩
      change effect (Flow.Plan.bind _ _) w = Option.map _ (Option.bind (finish _ _ _ _) _)
      rw [Flow.Linear.sequence,reply_eq]
      rcases finish _ _ _ _ with _|⟨_,_⟩ <;> rfl
    · dsimp only [guard]
      rw [ite_eq_right ready,decide_eq_false ready]
      rfl

def awaken (p : Client) (fresh : Nat) (a : Actor) (id : Nat) (step : Step) : Emit :=
  match step,p with
  | ⟨.answer (.body .propagate) r,none⟩,.nested _ i tail .. => transfer a fresh i tail r
  | _,_ => suspendOrReply a fresh id step

theorem awaken_eq (p fresh a id k out w) :
    effect (awaken p fresh a id (AsyncGeneratorQueue.resume id k out)) w =
      (continueAt p fresh a id k out).map (fun x => (x,w)) := by
  unfold continueAt awaken
  generalize AsyncGeneratorQueue.resume id k out = step
  obtain ⟨cmd,caught⟩ := step
  cases cmd with
  | pause => exact reply_eq _ _ _ _ _
  | answer cursor r =>
    cases cursor with
    | start | cleanup | completed => exact reply_eq _ _ _ _ _
    | body handler =>
      cases handler with
      | propagate =>
        cases caught with
        | some => exact reply_eq _ _ _ _ _
        | none =>
          cases p with
          | nested => exact transfer_eq _ _ _ _ _ _
          | message | one => exact reply_eq _ _ _ _ _
      | _ => exact reply_eq _ _ _ _ _

end JsProof.Test262.AsyncReentryComposition
