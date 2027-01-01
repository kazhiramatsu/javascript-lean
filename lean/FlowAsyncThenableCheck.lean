import FlowAsyncThenableCode
import FlowShortSeriesEffect
import Test262AsyncThenableObserve

/-! Assertions run against a fixed sample captured before later jobs.
Reading an absent operand blocks that step. A failed assertion stops the
remaining checks, yielding its own assertion or complaint result. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncThenableComposition
open PromiseMethod (Pair World Job)
open Async (Outcome)
open Flow.Linear (Code effect store store_then store_bind store_read store_write store_fetch
  store_prefix store_continue store_test fetch insist modify_eq update_eq)

open AsyncThenable (Decision Sample)

def test (op : AsyncPromiseIter.Op) (sample : Sample) (x : AsyncThenable.Check) :
    Task (Option Decision) :=
  .read fun _ => fetch (x.evaluate op sample) fun ok => .done (if ok then none else some x.failed)

def verify (op : AsyncPromiseIter.Op) (sample : Sample) :=
  Flow.ShortSeries.finish (test op sample) .verified

theorem verify_eq (op : AsyncPromiseIter.Op) (sample : Sample)
    (xs : List AsyncThenable.Check) (s : Frame) :
    effect (verify op sample xs) s =
      (AsyncThenable.verify op sample xs).map (fun b => (b,s)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [verify,Flow.ShortSeries.finish_cons,test,effect,Flow.Linear.lookup,AsyncThenable.verify]
    cases x.evaluate op sample with
    | none => rfl
    | some ok =>
      cases ok with
      | false => rfl
      | true => exact ih

def decision (f : File) (sample : Sample) : Task Decision :=
  .read fun _ =>
    if sample.value.isRejection == f.client.rejection then
      verify f.operation sample f.client.checks
    else
      match f.client.fallback with
      | none => .done .propagate
      | some msg => .done (.complaint msg)

theorem decision_eq (f : File) (sample : Sample) (s : Frame) :
    effect (decision f sample) s = (f.decide sample).map (fun b => (b,s)) := by
  rw [decision,effect,AsyncThenable.File.decide]
  cases (sample.value.isRejection == f.client.rejection)
  · cases f.client.fallback <;> rfl
  · exact verify_eq ..

theorem verified {f : File} {sample : Sample} {s t : Frame} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (decision f sample) s)
      (Flow.VM.start (.done .verified) t) ↔
    s = t ∧ sample.value.isRejection = f.client.rejection ∧
      ∀ x ∈ f.client.checks, x.evaluate f.operation sample = some true := by
  rw [Flow.Linear.trace_iff,decision_eq,← f.decide_iff]
  cases f.decide sample with
  | none =>
    constructor
    · intro h; cases h
    · rintro ⟨_,h⟩; cases h
  | some d =>
    constructor
    · intro h; cases h; exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,h⟩; cases h; rfl

end JsProof.Test262.AsyncThenableComposition
