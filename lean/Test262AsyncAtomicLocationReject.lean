import Test262AsyncAtomicLocationGate

/-!
When the first report was ready, the callback can fail on its second notification with adoption already queued. Rejection is transiently unhandled. Processing the existing adoption routes it to the second argument of then.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicLocation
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
open AsyncAtomicRace (Clock Serviced Polling Repeated First clear pending sent failed Caught)
open AsyncAtomicPair (Agent expected second counters)
open AtomicWaitGate (Layout)

open AsyncAtomicAgent (adoption adopt pop popped queue forward report present resuming
  read FinishedJobs Pair)
open AsyncAtomicPair (Reading Started)

structure Early (s : Ledger) (out : AsyncAtomicAgent.Result) : Prop where
  trace : ∃ rejected forwarded toDone,
    s.settle 3 failed = some rejected ∧
    rejected.queue = [adoption] ∧ rejected.unhandled = [3] ∧
    adopt rejected = some forwarded ∧
    forwarded.unhandled = [] ∧ forwarded.queue = [(.forward,failed)] ∧
    forward forwarded failed = some toDone ∧ toDone.queue = [(.done,failed)] ∧
    report toDone failed = some out
  calls : out.calls = [failed]
  empty : out.ledger.queue = []
  clean : out.ledger.unhandled = []
  script : out.ledger.lookup 2 = some (.settled unit)

theorem early (ok : Reading s v false) (pending : s.queue = [adoption]) :
    ∃ out, Early s out := by
  let rejected := s.notify 3 [] failed
  let t : Ledger := {queue rejected [] with
    unhandled := rejected.unhandled.erase 3
    queue := [(.forward,failed)]}
  let u := (queue t []).notify 1 [.done] failed
  let m := u.notify 4 [] unit
  let k := (queue m []).notify 2 [] unit
  have openInner : s.lookup 3 = some (.pending []) := ok.inner
  have start : s.settle 3 failed = some rejected :=
    Async.State.settle_pending openInner _ rfl
  have quiet : rejected.queue = [adoption] := by
    change s.queue ++ [] = [adoption]
    rw [pending]
    rfl
  have interim : rejected.unhandled = [3] := by
    change 3::s.unhandled = [3]
    rw [ok.clean]
  have handled : adopt rejected = some t :=
    repack (popped quiet)
      (Async.State.subscribe_settled
        (show (queue rejected []).lookup 3 =
          some (.settled failed) from s.put_here _ _) .forward)
  have clean : t.unhandled = [] := by
    change rejected.unhandled.erase 3 = []
    rw [interim]
    rfl
  have old : ∀ i, i ≠ 3 → t.lookup i = s.lookup i :=
    fun i ne => s.notify_preserves 3 i [] failed (Ne.symm ne)
  have first : (queue t []).lookup 1 = some (.pending [.done]) :=
    (old 1 (by decide)).trans ok.outer
  have aux : u.lookup 4 = some (.pending []) :=
    ((queue t []).notify_preserves 1 4 [.done] failed (by decide)).trans
      ((old 4 (by decide)).trans ok.ignored)
  have run : forward t failed = some m :=
    repack (popped (show t.queue = [(.forward,failed)] from rfl))
      (repack (Async.State.settle_pending first failed rfl)
        (Async.State.settle_pending aux unit rfl))
  have last : (queue m []).lookup 2 = some (.pending []) :=
    (u.notify_preserves 4 2 [] unit (by decide)).trans
    (((queue t []).notify_preserves 1 2 [.done] failed (by decide)).trans
      ((old 2 (by decide)).trans ok.last))
  have heard : report m failed = some ⟨k,[failed]⟩ :=
    repack (popped (show m.queue = [(.done,failed)] from rfl))
      (repack (Async.State.settle_pending last unit rfl) rfl)
  exact ⟨⟨k,[failed]⟩,⟨_,_,_,start,quiet,interim,handled,clean,rfl,run,rfl,heard⟩,
    rfl,rfl,clean,(queue m []).put_here _ _⟩

end JsProof.Test262.AsyncAtomicLocation
