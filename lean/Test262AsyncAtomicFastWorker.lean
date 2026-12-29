import Test262AsyncAtomicFastBatch

/-!
The worker callback owns a native promise. Awaited immediate reads each allocate one temporary promise and one resume job. Direct reports allocate neither.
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

open AsyncAtomicAgent (read resuming present popped)

def newlyStarted : Ledger := ({} : Ledger).alloc

structure Active (s : Ledger) : Prop where
  ticket : 0 < s.fresh
  openHandler : s.lookup 0 = some (.pending [])
  queue : s.queue = []
  clean : s.unhandled = []

theorem started : Active newlyStarted :=
  ⟨Nat.zero_lt_succ _,Async.State.allocated _,rfl,rfl⟩

/-- The report argument is either read directly, or obtained through
await on a primitive. In the second case the call to report follows a
separate resume job even though the input is a string. -/
inductive BeforeSend : Ledger → Sent → Ledger → Prop where
  | direct : BeforeSend s ⟨false,reply⟩ s
  | waited : read s true reply.answer.string [] = some t →
      t.lookup s.fresh = some (.settled (message reply.answer.string)) →
      t.queue = [resuming reply.answer.string] →
      t.lookup 0 = some (.pending []) →
      present t reply.answer.string = some u →
      BeforeSend s ⟨true,reply⟩ u

theorem next (ok : Active s) (item : Sent) :
    ∃ t, BeforeSend s item t ∧ Active t ∧
      t.fresh = s.fresh + (if item.suspended then 1 else 0) := by
  obtain ⟨flag,reply⟩ := item
  cases flag with
  | false => exact ⟨s,.direct,ok,rfl⟩
  | true =>
    obtain ⟨t,wait,keep,bound,jobs⟩ :=
      AsyncAtomicAgent.suspend_total true s ok.clean (.text reply.answer.string) .resume []
    rw [ok.queue] at jobs
    change t.queue = [resuming reply.answer.string] at jobs
    have openHandler := (keep.old 0 ok.ticket).trans ok.openHandler
    refine ⟨queue t [],.waited wait bound jobs openHandler (popped jobs),?_,keep.fresh⟩
    refine ⟨?_,openHandler,rfl,keep.clean⟩
    change 0 < t.fresh
    rw [keep.fresh]
    exact Nat.zero_lt_succ _

theorem BeforeSend.unique (a : BeforeSend s item t) (b : BeforeSend s item u) :
    t = u := by
  cases a with
  | direct => cases b; rfl
  | waited one _ _ _ two =>
    cases b with
    | waited one' _ _ _ two' =>
      cases Option.some.inj (one.symm.trans one')
      exact Option.some.inj (two.symm.trans two')

inductive Worker : Ledger → List Sent → List Text → Ledger → Prop where
  | done : s.settle 0 unit = some t → Worker s [] [] t
  | send : BeforeSend s item t → Worker t items tail u →
      Worker s (item::items) (item.text::tail) u

def suspensions : List Sent → Nat
  | [] => 0
  | i::rest => (if i.suspended then 1 else 0) + suspensions rest

structure Left (out : Ledger) (reserved : Nat) : Prop where
  ended : out.lookup 0 = some (.settled unit)
  empty : out.queue = []
  clean : out.unhandled = []
  count : out.fresh = reserved

theorem worker_total (ok : Active s) (items : List Sent) :
    ∃ t, Worker s items (messages items) t ∧ Left t (s.fresh + suspensions items) := by
  induction items generalizing s with
  | nil =>
    let t := s.notify 0 [] unit
    refine ⟨t,.done (Async.State.settle_pending ok.openHandler _ rfl),
      s.put_here _ _,?_,ok.clean,rfl⟩
    change s.queue ++ [] = []
    rw [ok.queue]
    rfl
  | cons item items ih =>
    obtain ⟨t,step,active,count⟩ := next ok item
    obtain ⟨u,tail,left⟩ := ih active
    refine ⟨u,.send step tail,left.ended,left.empty,left.clean,?_⟩
    rw [left.count,count,Nat.add_assoc]
    rfl

theorem Worker.unique (a : Worker s items xs t) (b : Worker s items ys u) :
    xs = ys ∧ t = u := by
  induction a generalizing ys u with
  | done one =>
    cases b with
    | done two => exact ⟨rfl,Option.some.inj (one.symm.trans two)⟩
  | send step _ ih =>
    cases b with
    | send other tail =>
      cases step.unique other
      obtain ⟨same,eq⟩ := ih tail
      exact ⟨congrArg (List.cons _) same,eq⟩

theorem Worker.ordered (run : Worker newlyStarted items xs t) :
    xs = messages items ∧ Left t (1 + suspensions items) := by
  obtain ⟨u,legal,done⟩ := worker_total started items
  obtain ⟨same,rfl⟩ := run.unique legal
  exact ⟨same,done⟩

end JsProof.Test262.AsyncAtomicFast
