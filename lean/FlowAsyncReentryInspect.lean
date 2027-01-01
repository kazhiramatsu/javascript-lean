import FlowAsyncReentryLaunch
import FlowLinearIsolate

/-!
An observer reads only a response with the right request id and
matching outcome. The message handler executes an assignment, then
tests the truthiness of the right-hand side in the updated store.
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

def receive (a : Actor) (n : Nat) (out : Async.Outcome) : Code World Response :=
  fetch (a.queue.find n) fun r => insist (decide (out = r.result n)) (.done r)

theorem receive_eq (a n out w) :
    effect (receive a n out) w = (delivered a n out).map (fun x => (x,w)) := by
  rw [receive,delivered]
  cases a.queue.find n with
  | none => rfl
  | some r =>
    dsimp only [fetch,bind,Option.bind,guard]
    by_cases h : out = r.result n
    · rw [ite_eq_left h,decide_eq_true h]; rfl
    · rw [ite_eq_right h,decide_eq_false h]; rfl

def assign (text : Text) : Code GeneratorMeta.Store Bool :=
  .read fun heap =>
    fetch (Objects.set GeneratorMeta.poisonCall heap 1 (GeneratorMeta.key "message")
      (.primitive (.text text)) (.object 1) 1) fun result =>
      match result with
      | (.normal true,t) => .write t (.done (!Values.Text.truth text))
      | _ => .blocked "message was not written"

theorem assign_eq (text s) : effect (assign text) s = write s text := by
  rw [assign,effect,write]
  rcases Objects.set _ _ _ _ _ _ _ with _|⟨x,_⟩
  · rfl
  · cases x with
    | normal b => cases b <;> rfl
    | _ => rfl

theorem changed (old text) :
    Flow.VM.Trace expansion (Flow.VM.start (assign text) (errorHeap old))
      (Flow.VM.start (.done false) (errorHeap text)) ↔ text ≠ [] := by
  rw [Flow.Linear.trace_iff,assign_eq]
  exact branch _ _

def inspect (p : Client) (a : Actor) (out : Async.Outcome) (dst : Nat) : Emit :=
  (receive a 0 out).bind fun r =>
    match p,r with
    | .one _ true,.item (.scalar v) done =>
      .done ({a with checks := a.checks ++ shape (.primitive v) done},[success dst])
    | .message text,.reject (.object 1) =>
      (isolate a.heap (assign text)).bind fun result =>
        .done ({a with heap := result.2,assignments := a.assignments ++ [text]},
          [if result.1 then failure dst else success dst])
    | .message _,.item .. => .done (a,[failure dst])
    | _,_ => .blocked "observer expected another response"

theorem inspect_eq (p a out dst w) :
    effect (inspect p a out dst) w = (inspectResult p a out dst).map (fun x => (x,w)) := by
  rw [inspect,Flow.Linear.sequence,receive_eq,inspectResult]
  cases delivered a 0 out with
  | none => rfl
  | some r =>
    cases p with
    | nested => rfl
    | one m check =>
      cases r with
      | item v _ => cases check <;> cases v <;> rfl
      | reject => cases check <;> rfl
    | message text =>
      cases r with
      | item => rfl
      | reject reason =>
        cases reason with
        | object i =>
          rcases i with _|(_|i)
          · rfl
          · change effect (Flow.Plan.bind (isolate a.heap (assign text)) _) w =
              Option.map _ (Option.bind (write a.heap text) _)
            rw [Flow.Linear.sequence,Flow.Linear.isolate_eq,assign_eq]
            rcases write _ _ with _|⟨_,_⟩ <;> rfl
          · rfl
        | _ => rfl

end JsProof.Test262.AsyncReentryComposition
