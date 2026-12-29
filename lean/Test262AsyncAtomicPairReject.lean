import Test262AsyncAtomicPairFinish

/-!
The callback fails its notify-count assertion before requesting any report. The transient rejection becomes handled during adoption. The worker that received a notification can still report, independently of that failure.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicPair
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Step Reply Record Serial Transfer)
open AtomicAgent (View)
open AtomicImmediate (area fmt inspected)
open AtomicNotify (Effect Waiter)
open AsyncAtomicNotify (sleeper notifiedText)
open AsyncAtomicAgent (Ledger message unit)
open Async (Outcome)
open AsyncAtomicRace (Clock Serviced Polling Repeated First applySchedule clear pending sent notify Cut)

open AsyncAtomicAgent (Base queue relay scriptStart Launch launched relayed popped pop value Job
  order Frame adopt adoption read resuming present suspend_total Pair forward report FinishedJobs)

open AsyncAtomicRace (Caught failed)

theorem caught (ok : Started v s) : ∃ out, Caught s out := by
  let rejected := s.notify 3 [] failed
  let t : Ledger := {queue rejected [] with
    unhandled := rejected.unhandled.erase 3
    queue := [(.forward,failed)]}
  let u := (queue t []).notify 1 [.done] failed
  let m := u.notify 4 [] unit
  let k := (queue m []).notify 2 [] unit
  have openInner : s.lookup 3 = some (.pending []) := ok.reading.inner
  have start : s.settle 3 failed = some rejected :=
    Async.State.settle_pending openInner _ rfl
  have quiet : rejected.queue = [] := by
    change s.queue ++ [] = []
    rw [ok.empty]
    rfl
  have interim : rejected.unhandled = [3] := by
    change 3::s.unhandled = [3]
    rw [ok.reading.clean]
  have queued : (AsyncAtomicAgent.append rejected [adoption]).queue = [adoption] := by
    change rejected.queue ++ [adoption] = _
    rw [quiet]
    rfl
  have handled : adopt (AsyncAtomicAgent.append rejected [adoption]) = some t :=
    repack (popped queued)
      (Async.State.subscribe_settled
        (show (queue (AsyncAtomicAgent.append rejected [adoption]) []).lookup 3 =
          some (.settled failed) from s.put_here _ _) .forward)
  have clean : t.unhandled = [] := by
    change rejected.unhandled.erase 3 = []
    rw [interim]
    rfl
  have old : ∀ i, i ≠ 3 → t.lookup i = s.lookup i :=
    fun i ne => s.notify_preserves 3 i [] failed (Ne.symm ne)
  have first : (queue t []).lookup 1 = some (.pending [.done]) :=
    (old 1 (by decide)).trans ok.reading.outer
  have aux : u.lookup 4 = some (.pending []) :=
    ((queue t []).notify_preserves 1 4 [.done] failed (by decide)).trans
      ((old 4 (by decide)).trans ok.reading.ignored)
  have run : forward t failed = some m :=
    repack (popped (show t.queue = [(.forward,failed)] from rfl))
      (repack (Async.State.settle_pending first failed rfl)
        (Async.State.settle_pending aux unit rfl))
  have last : (queue m []).lookup 2 = some (.pending []) :=
    (u.notify_preserves 4 2 [] unit (by decide)).trans
    (((queue t []).notify_preserves 1 2 [.done] failed (by decide)).trans
      ((old 2 (by decide)).trans ok.reading.last))
  have heard : report m failed = some ⟨k,[failed]⟩ :=
    repack (popped (show m.queue = [(.done,failed)] from rfl))
      (repack (Async.State.settle_pending last unit rfl) rfl)
  exact ⟨⟨k,[failed]⟩,⟨_,_,_,start,quiet,interim,handled,clean,rfl,run,rfl,heard⟩,
    rfl,rfl,clean,(queue m []).put_here _ _⟩

end JsProof.Test262.AsyncAtomicPair
