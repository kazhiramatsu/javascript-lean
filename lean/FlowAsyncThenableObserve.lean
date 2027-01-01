import FlowAsyncThenableCheck

/-! Publication distinguishes a chained observer, immediate reporting,
propagation of the parent outcome and rejection of a derived promise. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncThenableComposition
open PromiseMethod (Pair World Job)
open Async (Outcome)
open Flow.Linear (Code effect store store_then store_bind store_read store_write store_fetch
  store_prefix store_continue store_test fetch insist modify_eq update_eq)

open AsyncThenable (Decision)

def publish (chained : Bool) (child : Pair) (r : Outcome) : Decision → Command
  | .verified =>
    .read fun s => .write (s.check true) (.read fun t =>
      .write (if chained then t else t.report Async.undef) (attempt child Async.unitResult))
  | .assertion =>
    .read fun s => .write (s.check false) (attempt child (.rejected AsyncThenable.failure))
  | .complaint msg =>
    .read fun s => .write (s.report (.scalar (.text msg))) (attempt child Async.unitResult)
  | .propagate => attempt child r

theorem publish_eq (chained : Bool) (child : Pair) (r : Outcome) (choice : Decision) (s : Frame) :
    store (publish chained child r choice) s = AsyncThenable.publish s chained child r choice := by
  cases choice with
  | verified =>
    rw [publish,store_read,store_write,store_read,store_write,attempt_eq]
    rfl
  | assertion | complaint =>
    rw [publish,store_read,store_write,attempt_eq]
    rfl
  | propagate => exact attempt_eq _ _ s

def inspect (f : File) (child : Pair) (r : Outcome) : Command :=
  .read fun s =>
    let sample := s.sampleNow r
    insist s.sample.isNone
      ((decision f sample).bind fun choice =>
        .read fun t => .write (t.snapshot sample) (publish f.client.chained child r choice))

theorem inspect_eq (f : File) (child : Pair) (r : Outcome) (s : Frame) :
    store (inspect f child r) s = AsyncThenable.inspect f s child r := by
  rw [inspect,store_read]
  dsimp only
  rw [store_test,store_bind,decision_eq,AsyncThenable.inspect]
  cases s.sample.isNone with
  | false => rfl
  | true =>
    dsimp only [guard,Option.bind_eq_bind,Option.bind]
    cases f.decide (s.sampleNow r) with
    | none => rfl
    | some a => exact publish_eq f.client.chained child r a (s.snapshot (s.sampleNow r))

def report (child : Pair) (r : Outcome) : Command :=
  .read fun s => .write (s.report (PromiseMethod.value r)) (attempt child Async.unitResult)

theorem report_eq (child : Pair) (r : Outcome) (s : Frame) :
    store (report child r) s = AsyncThenable.report s child r := by
  rw [report,store_read,store_write,attempt_eq]; rfl

end JsProof.Test262.AsyncThenableComposition
