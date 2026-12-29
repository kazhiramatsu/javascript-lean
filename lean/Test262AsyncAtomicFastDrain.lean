import Test262AsyncAtomicFastParent

/-!
A callback ending before subscription temporarily registers a rejection when it throws. The adoption job attaches the handler, clears that registration and dispatches the original outcome once.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicFast
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (area fmt inspected)
open AtomicAgent (View Mail Event Steps Finished initial Ordered Merge Together counterLog sent)
open Async (Outcome)
open AtomicImmediate (Context Timeout Dispatch Delay Answer Query Response Environment Responds)
open AsyncAtomicAgent (Work Ledger Job queue message unit value)

open AsyncAtomicAgent (adoption adopt popped forward report Reading Started)

inductive Settled (s : Ledger) (r : Outcome) : Bool → Ledger → Prop where
  | subscribed : s.settle 3 r = some t → Settled s r true t
  | finished : s.settle 3 r = some t → t.queue = [adoption] →
      t.lookup 3 = some (.settled r) →
      t.unhandled = (if r.isRejection then [3] else []) →
      adopt t = some u → Settled s r false u

structure Reaction (t : Ledger) (r : Outcome) : Prop where
  inner : t.lookup 3 = some (.settled r)
  outer : t.lookup 1 = some (.pending [.done])
  script : t.lookup 2 = some (.pending [])
  ignored : t.lookup 4 = some (.pending [])
  jobs : t.queue = [(.forward,r)]
  clean : t.unhandled = []

theorem settle (ok : Reading s v b) (due : s.queue = waiting b) (r : Outcome)
    (allowed : r.supported = true) :
    ∃ t, Settled s r b t ∧ Reaction t r := by
  let w := AsyncAtomicAgent.watched b
  let t := s.notify 3 w r
  have paid : s.settle 3 r = some t := Async.State.settle_pending ok.inner r allowed
  have inner : t.lookup 3 = some (.settled r) := s.put_here _ _
  have one := (s.notify_preserves 3 1 w r (by decide)).trans ok.outer
  have two := (s.notify_preserves 3 2 w r (by decide)).trans ok.last
  have four := (s.notify_preserves 3 4 w r (by decide)).trans ok.ignored
  cases b with
  | true =>
    refine ⟨t,.subscribed paid,inner,one,two,four,?_,?_⟩
    · change s.queue ++ _ = _
      rw [due]
      rfl
    · cases r <;> exact ok.clean
  | false =>
    have next : t.queue = [adoption] := by
      change s.queue ++ _ = _
      rw [due]
      rfl
    have temporary : t.unhandled = (if r.isRejection then [3] else []) := by
      change (if r.isRejection && true then 3::s.unhandled else s.unhandled) = _
      rw [ok.clean,Bool.and_true]
    let u : Ledger := { queue t [] with
      queue := [(.forward,r)]
      unhandled := t.unhandled.erase 3 }
    have run : adopt t = some u :=
      repack (popped next) (Async.State.subscribe_settled
        (show (queue t []).lookup 3 = some (.settled r) from inner) .forward)
    refine ⟨u,.finished paid next inner temporary run,inner,one,two,four,rfl,?_⟩
    change t.unhandled.erase 3 = []
    rw [temporary]
    cases r <;> rfl

structure Complete (s : Ledger) (r : Outcome) (subscribed : Bool)
    (out : AsyncAtomicAgent.Result) : Prop where
  jobs : ∃ t u, Settled s r subscribed t ∧ Reaction t r ∧
      forward t r = some u ∧ u.queue = [(.done,r)] ∧ report u r = some out
  calls : out.calls = [r]
  inner : out.ledger.lookup 3 = some (.settled r)
  handler : out.ledger.lookup 1 = some (.settled r)
  script : out.ledger.lookup 2 = some (.settled unit)
  empty : out.ledger.queue = []
  clean : out.ledger.unhandled = []

theorem complete (ok : Reading s v b) (due : s.queue = waiting b) (r : Outcome)
    (allowed : r.supported = true) : ∃ out, Complete s r b out := by
  obtain ⟨t,path,ready⟩ := settle ok due r allowed
  let u := (queue t []).notify 1 [.done] r
  let m := u.notify 4 [] unit
  let k := (queue m []).notify 2 [] unit
  have first : (queue t []).lookup 1 = some (.pending [.done]) := ready.outer
  have aux : u.lookup 4 = some (.pending []) :=
    ((queue t []).notify_preserves 1 4 [.done] r (by decide)).trans ready.ignored
  have run : forward t r = some m :=
    repack (popped ready.jobs) (repack (Async.State.settle_pending first r allowed)
      (Async.State.settle_pending aux unit rfl))
  have last : (queue m []).lookup 2 = some (.pending []) :=
    (u.notify_preserves 4 2 [] unit (by decide)).trans
    (((queue t []).notify_preserves 1 2 [.done] r (by decide)).trans ready.script)
  have probed : report m r = some ⟨k,[r]⟩ :=
    repack (popped (show m.queue = [(.done,r)] from rfl))
      (repack (Async.State.settle_pending last unit rfl) rfl)
  have prior : ∀ i, i ≠ 2 → k.lookup i = m.lookup i :=
    fun i ne => (queue m []).notify_preserves _ _ _ _ (Ne.symm ne)
  refine ⟨⟨k,[r]⟩,⟨t,m,path,ready,run,rfl,probed⟩,rfl,?_,?_,(queue m []).put_here _ _,rfl,?_⟩
  · exact (prior 3 (by decide)).trans ((u.notify_preserves 4 3 [] unit (by decide)).trans
      (((queue t []).notify_preserves 1 3 [.done] r (by decide)).trans ready.inner))
  · exact (prior 1 (by decide)).trans
      ((u.notify_preserves 4 1 [] unit (by decide)).trans ((queue t []).put_here _ _))
  · cases r <;> exact ready.clean

theorem finish (v : View) {flags : List Bool} {xs : List Text}
    (same : flags.length = xs.length) (used : xs ≠ []) (r : Outcome)
    (allowed : r.supported = true) :
    ∃ s b t out, Started v s ∧ Receiving s flags xs b t ∧ Complete t r b out := by
  obtain ⟨s,start⟩ := AsyncAtomicAgent.started v
  obtain ⟨b,t,path,ready,due⟩ := receives start same used
  obtain ⟨out,done⟩ := complete ready due r allowed
  exact ⟨s,b,t,out,start,path,done⟩

end JsProof.Test262.AsyncAtomicFast
