import JModelIteratorConcatControl

/-!
The suspended phase chooses the next request. Re-entry, early return and a failed step never close a pending iterable. A return at yield runs IteratorClose on precisely the current record.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.ConcatPlan
open Test262 Objects
open Assignment.Closing (Hooks)
open Iteration (Record Move)
open Iteration.Concat (Input)
open Iteration.Helper (Cell Memory Segment Answer Request phase finish finishClose completed Yielded)
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq)
variable {S : Type}

def resume (ops : Hooks (Cell S)) (p : ObjectId) (is : List Input) (q : Request) :
    Code (Memory S) Reply :=
  .read fun h => match h.extra.phase,q with
  | .executing,_ => .done (is,.typeError)
  | .completed,_ => output p [] .undef true
  | .suspendedStart,.leave => .write (phase h .completed) (output p [] .undef true)
  | .suspendedStart,.next => .write (phase h .executing) ((scan ops is).bind (settle p))
  | .suspendedYield (some r),.next =>
    .write (phase h .executing) ((advance ops is r).bind (settle p))
  | .suspendedYield (some r),.leave => .write (phase h .executing) (leave ops p r)
  | .suspendedYield none,_ => .blocked "invalid concatenation record"

theorem resume_eq (ops : Hooks (Cell S)) (p : ObjectId) (is : List Input) (q : Request)
    (h : Memory S) :
    effect (resume ops p is q) h = (Iteration.Concat.resume ops p is h q).map pack := by
  rw [resume,effect]
  unfold Iteration.Concat.resume
  cases h.extra.phase with
  | executing | completed => rfl
  | suspendedStart =>
    cases q with
    | leave => rfl
    | next => exact emitted p (scan_eq ops is (phase h .executing))
  | suspendedYield inner =>
    cases inner with
    | none => cases q <;> rfl
    | some r =>
      cases q with
      | next => exact emitted p (advance_eq ops is r (phase h .executing))
      | leave => exact leave_eq ops p r (phase h .executing)

variable {ops : Hooks (Cell S)} {p : ObjectId} {is rest : List Input} {r : Record}
  {q : Request} {h t : Memory S} {v : Objects.Completion Objects.Value}

theorem resume_iff :
    Ends (resume ops p is q) h (rest,v) t ↔ Iteration.Concat.Resumed ops p is h q (rest,v,t) := by
  rw [relation,Flow.Linear.runs_iff,resume_eq,packed,Iteration.Concat.resume_iff]

theorem before (fresh : h.extra.phase = .suspendedStart) :
    Ends (resume ops p is .leave) h ([],(completed p (phase h .completed)).1)
      (completed p (phase h .completed)).2 :=
  resume_iff.mpr (.before fresh)

theorem during (saved : h.extra.phase = .suspendedYield (some r)) :
    Ends (resume ops p is .leave) h (rest,v) t ↔
      rest = [] ∧ ∃ z, Assignment.Closing.Closed ops (phase h .executing) r.iterator
        (.normal ()) z ∧ finishClose p z = (v,t) := by
  rw [← leave_iff,relation,relation,Flow.Linear.runs_iff,Flow.Linear.runs_iff,
    resume,effect,saved]
  rfl

theorem failed {atOp why} (saved : h.extra.phase = .suspendedYield (some r))
    (bad : Ends (Flow.TypedSequence.advance ops r) (phase h .executing)
      (.failed atOp why) t) :
    Ends (resume ops p is .next) h
      ([],(finish p (Iteration.Concat.project r (.failed atOp why,t))).1) (phase t .completed) := by
  have run := Iteration.Concat.failed_step (p:=p) (is:=is) saved
    (Flow.TypedSequence.advance_iff.mp bad)
  cases why <;> exact resume_iff.mpr run.1

theorem reentrant (busy : h.extra.phase = .executing) :
    Ends (resume ops p is q) h (is,.typeError) h := resume_iff.mpr (.busy busy)

end JsProof.JSCert.Registered.ConcatPlan
