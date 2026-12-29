import Test262AsyncAtomicAgentAdopt

/-!
Show the routing of both normal and abrupt callback results, including the reaction queue after each step and both ignored capabilities.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicAgent
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (area fmt inspected)
open AtomicAgent (View Mail Event Steps Finished Body Summary Executed)
open Async (Outcome)

/-- The thenable job attached the native resolvers of result 1.
Its continuation also resolves a fresh ignored capability. -/
def forward (s : Ledger) (r : Outcome) : Option Ledger := do
  let t ← pop s .forward r
  let u ← t.settle 1 r
  u.settle 4 unit

structure Result where
  ledger : Ledger
  calls : List Outcome

/-- Both callbacks are the same $DONE function. Record the selected arm
and its argument before fulfilling the otherwise unused Script value. -/
def report (s : Ledger) (r : Outcome) : Option Result := do
  let t ← pop s .done r
  let u ← t.settle 2 unit
  pure ⟨u,[r]⟩

structure FinishedJobs (s : Ledger) (r : Outcome) (out : Result) : Prop where
  trace : ∃ t u, s.settle 3 r = some t ∧ t.queue = [(.forward,r)] ∧
    forward t r = some u ∧ u.queue = [(.done,r)] ∧ report u r = some out
  calls : out.calls = [r]
  handler : out.ledger.lookup 3 = some (.settled r)
  first : out.ledger.lookup 1 = some (.settled r)
  second : out.ledger.lookup 2 = some (.settled unit)
  auxiliary : out.ledger.lookup 4 = some (.settled unit)
  empty : out.ledger.queue = []
  clean : out.ledger.unhandled = []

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

theorem FinishedJobs.unique (a : FinishedJobs s r x) (b : FinishedJobs s r y) : x = y := by
  obtain ⟨_,_,one,_,two,_,three⟩ := a.trace
  obtain ⟨_,_,one',_,two',_,three'⟩ := b.trace
  cases Option.some.inj (one.symm.trans one')
  cases Option.some.inj (two.symm.trans two')
  exact Option.some.inj (three.symm.trans three')

end JsProof.Test262.AsyncAtomicAgent
