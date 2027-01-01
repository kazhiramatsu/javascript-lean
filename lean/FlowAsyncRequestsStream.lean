import FlowLinearIsolate
import Test262AsyncGeneratorRequestsInvariant

/-!
Private generator storage contains the request FIFO, remaining code,
resolver and counter. A submission made while executing appends to the
queue without entering the body. Closing an exhausted stream emits one
settlement per outstanding request in order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncRequestsComposition
open AsyncGeneratorRequests
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

abbrev Frame := AsyncGeneratorRequests.Stream

def pump (fresh : Nat) : Code Frame Ops :=
  .read fun s => match s.buffer.pending,s.code with
  | [],_ => .write {s with executing := false} (.done [])
  | _ :: _,[] =>
    .write {s with executing := false,buffer := s.buffer.close}
      (.done (s.buffer.pending.map fun id => settle id ended))
  | id :: _,(slot,x) :: rest =>
    .write {s with executing := true,code := rest} <|
      .read fun current =>
        let out := current.suspend fresh id slot x
        .write out.1 (.done out.2)

theorem pump_eq (fresh : Nat) (s : Frame) :
    effect (pump fresh) s = some (s.pump fresh).swap := by
  rw [pump,effect,AsyncGeneratorRequests.Stream.pump]
  cases s.buffer.pending with
  | nil => rfl
  | cons =>
    cases s.code with
    | nil => rfl
    | cons h => cases h; rfl

def submit (fresh : Nat) : Code Frame Ops :=
  .read fun s => .write (s.enqueue fresh) <|
    if s.executing then .done [.alloc]
    else (pump (fresh+1)).bind fun ops => .done (.alloc :: ops)

theorem submit_eq (fresh : Nat) (s : Frame) :
    effect (submit fresh) s = some (s.submit fresh).swap := by
  rw [submit,effect,effect,AsyncGeneratorRequests.Stream.submit]
  cases s.executing with
  | true => rfl
  | false => rw [ite_eq_right Bool.false_ne_true,Flow.Linear.sequence,pump_eq]; rfl

theorem reentrant {s : Frame} (live : s.executing = true) (id : Nat) :
    Runs machine (submit id) s [.alloc] (s.enqueue id) := by
  rw [Flow.Linear.runs_iff,submit_eq,AsyncGeneratorRequests.Stream.busy live]
  rfl

theorem ordered {i s ops t} (h : Runs machine (submit i) s ops t) (ok : s.Ordered) :
    t.Ordered := by
  rw [Flow.Linear.runs_iff,submit_eq] at h
  have eq : (s.submit i).1 = t := congrArg Prod.snd (Option.some.inj h)
  rw [← eq]
  exact ok.submit i

def complete (fresh request : Nat) (tail : List Nat) (v : Values.Datum) : Code Frame Ops :=
  .read fun s =>
    let item := AsyncGeneratorQueue.Response.item (.scalar v) false
    .write {s with buffer := s.buffer.reply request item tail} <|
      (pump fresh).bind fun ops => .done (settle request item :: ops)

theorem complete_eq (fresh req tail v) (s : Frame) :
    effect (complete fresh req tail v) s = some (s.complete fresh req tail v).swap := by
  rw [complete,effect,effect,Flow.Linear.sequence,pump_eq]
  rfl

def resume (fresh request : Nat) (r : Async.Outcome) : Code Frame Ops :=
  .read fun s =>
    fetch (guard s.executing) fun _ =>
      match s.buffer.pending with
      | [] => .blocked "no requests"
      | id :: tail =>
        fetch (guard (id = request)) fun _ =>
          match r with
          | .fulfilled (.scalar v) => complete fresh request tail v
          | _ => .blocked "unsupported producer"

theorem resume_eq (f id r) (s : Frame) :
    effect (resume f id r) s = (s.resume f id r).map Prod.swap := by
  rw [resume,effect,AsyncGeneratorRequests.Stream.resume]
  cases (guard s.executing : Option Unit) with
  | none => rfl
  | some =>
    cases s.buffer.pending with
    | nil => rfl
    | cons req tail =>
      dsimp only [fetch,Bind.bind,Option.bind]
      cases (guard (req = id) : Option Unit) with
      | none => rfl
      | some =>
        cases r with
        | rejected => rfl
        | fulfilled value =>
          cases value with
          | scalar => exact complete_eq _ _ _ _ _
          | object | promise | testError => rfl

theorem resume_iff {f id r s t ops} :
    Runs machine (resume f id r) s ops t ↔ s.resume f id r = some (t,ops) := by
  rw [Flow.Linear.runs_iff,resume_eq]
  rcases s.resume f id r with _|⟨_,_⟩ <;> constructor <;> intro h <;> cases h <;> rfl

theorem preserved {f id r s t ops} (run : Runs machine (resume f id r) s ops t)
    (ok : s.Ordered) : t.Ordered := ok.resume (resume_iff.mp run)

end JsProof.Test262.AsyncRequestsComposition
