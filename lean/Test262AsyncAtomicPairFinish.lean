import Test262AsyncAtomicPairAdopt

/-!
Propagate an async handler result after the two awaits. Forwarded resolutions preserve the original helper's count and the two reactions deliver a single terminal signal.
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

theorem forwarded (ok : Reading s v true) (idle : s.queue = []) (r : Outcome)
    (allowed : r.supported = true) : ∃ out, FinishedJobs s r out := by
  let t := s.notify 3 [.forward] r
  let u := (queue t []).notify 1 [.done] r
  let m := u.notify 4 [] unit
  let k := (queue m []).notify 2 [] unit
  have first : (queue t []).lookup 1 = some (.pending [.done]) :=
    (s.notify_preserves _ _ [.forward] r (show 3 ≠ 1 from by decide)).trans ok.outer
  have next : t.queue = [(.forward,r)] := by
    change s.queue ++ _ = _
    rw [idle]
    rfl
  have aux : u.lookup 4 = some (.pending []) :=
    ((queue t []).notify_preserves 1 4 [.done] r (by decide)).trans
    ((s.notify_preserves 3 4 [.forward] r (by decide)).trans ok.ignored)
  have run : forward t r = some m :=
    repack (popped next) (repack (Async.State.settle_pending first r allowed)
      (Async.State.settle_pending aux unit rfl))
  have last : (queue m []).lookup 2 = some (.pending []) :=
    (u.notify_preserves 4 2 [] unit (by decide)).trans
    (((queue t []).notify_preserves 1 2 [.done] r (by decide)).trans
    ((s.notify_preserves 3 2 [.forward] r (by decide)).trans ok.last))
  have probed : report m r = some ⟨k,[r]⟩ :=
    repack (popped (show m.queue = [(.done,r)] from rfl))
      (repack (Async.State.settle_pending last unit rfl) rfl)
  have prior : ∀ i, i ≠ 2 → k.lookup i = m.lookup i :=
    fun i ne => (queue m []).notify_preserves _ _ _ _ (Ne.symm ne)
  refine ⟨⟨k,[r]⟩,⟨t,m,Async.State.settle_pending
    (show s.lookup 3 = some (.pending [.forward]) from ok.inner) r allowed,
    next,run,rfl,probed⟩,rfl,?_,?_,(queue m []).put_here _ _,?_,rfl,?_⟩
  · exact (prior 3 (by decide)).trans ((u.notify_preserves 4 3 [] unit (by decide)).trans
      (((queue t []).notify_preserves 1 3 [.done] r (by decide)).trans (s.put_here _ _)))
  · exact (prior 1 (by decide)).trans
      ((u.notify_preserves 4 1 [] unit (by decide)).trans ((queue t []).put_here _ _))
  · exact (prior 4 (by decide)).trans (u.put_here _ _)
  · cases r <;> exact ok.clean

end JsProof.Test262.AsyncAtomicPair
