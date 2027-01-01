import FlowPromiseTailRegister
import Test262PromiseTailDispatch

/-! Siblings read different callback entries. A counter update remains
visible even when the first callback throws. The second callback reports
the first failed check and stops evaluating the remaining assertions. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseTailComposition
open PromiseTail
open Objects (ObjectId Key)
open PromiseMethod (Pair Job)
open Async (Outcome)
open AsyncPromiseFinally (Constructor Cause)
open Flow.Linear
open Flow.Linear.Query (eval)

def increment (op : Increment) : Task Outcome :=
  .read fun s => .write {s with counts := s.counts.bump op.rejectedCounter} <|
    if op.abrupt then .read fun t =>
      let id := t.world.nextObject
      let core := t.core.replace {t.world with nextObject := id+1}
      .write {t with core,errors := t.errors ++ [id]} (.done (.rejected (.object id)))
    else .done Async.unitResult

theorem increment_eq (op : Increment) (s : State) :
    effect (increment op) s = some (bumped s op) := by
  rw [increment,effect,effect,bumped]
  dsimp only
  cases op.abrupt <;> rfl

def react (cap : Pair) (op : Increment) : Task Unit :=
  (increment op).bind (claim cap)

theorem react_eq (cap : Pair) (op : Increment) (s : State) :
    store (react cap op) s = respond s cap op := by
  rw [react,store_bind,increment_eq,respond]
  generalize bumped s op = pair
  obtain ⟨r,t⟩ := pair
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [claim_eq]
  cases t.core.attempt cap r <;> rfl

def test (g : Guarded) : Task (Option Async.Value) :=
  .read fun s => if s.counts.read g.rejectedCounter == g.expected then .done none
    else .done (some (.scalar (.text g.message)))

def signal : Notice → Task Async.Value
  | .failed msg => .done (.scalar (.text msg))
  | .guarded xs => Flow.ShortSeries.finish test Async.undef xs

theorem signal_eq (notice : Notice) (s : State) :
    effect (signal notice) s = some (notice.signal s.counts,s) := by
  cases notice with
  | failed => rfl
  | guarded xs =>
    rw [signal,Notice.signal]
    induction xs with
    | nil => rfl
    | cons g xs ih =>
      rw [Flow.ShortSeries.next,test,effect,checkCounts]
      cases (s.counts.read g.rejectedCounter == g.expected) with
      | true => exact ih
      | false => rfl

def notify (cap : Pair) (notice : Notice) : Task Unit :=
  (signal notice).bind fun v => core.lift id (AsyncPromiseFinallyComposition.report v cap)

theorem notify_eq (cap : Pair) (notice : Notice) (s : State) :
    store (notify cap notice) s = PromiseTail.observe s cap notice := by
  rw [notify,store_bind,signal_eq,PromiseTail.observe]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [lift_store,AsyncPromiseFinallyComposition.report_eq]
  dsimp only [core,projection]
  cases s.core.report (notice.signal s.counts) cap <;> rfl

def siblingCall (b : Siblings) (cap : Pair) (r : Outcome) : Task Unit :=
  .read fun s => fetch (PromiseMethod.lookup cap.dest s.observers) fun second =>
    (core.lift id (AsyncPromiseFinallyComposition.handler cap r 1)).bind fun _ =>
      if second then notify cap (b.observation r) else react cap (b.action r)

theorem sibling_eq (b : Siblings) (cap : Pair) (r : Outcome) (s : State) :
    store (siblingCall b cap r) s = sibling s b cap r := by
  rw [siblingCall,store_read,store_fetch,sibling]
  cases PromiseMethod.lookup cap.dest s.observers with
  | none => rfl
  | some second =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [store_then,lift_store,AsyncPromiseFinallyComposition.handler_eq]
    cases second with
    | false => exact react_eq cap (b.action r) (s.withCore (s.core.handler cap r 1))
    | true => exact notify_eq cap (b.observation r) (s.withCore (s.core.handler cap r 1))

end JsProof.Test262.PromiseTailComposition
