import Test262AsyncAtomicPairStart

/-!
Both report arrivals are independent. Reuse AsyncAtomicAgent.Pair and its original ledger while preserving the supplied counter value.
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

theorem adopted (ok : Reading s v false) (jobs : s.queue = adoption::rest) :
    ∃ t, adopt s = some t ∧ Reading t v true ∧ t.queue = rest := by
  let u := queue s rest
  let t := u.put 3 (.pending [.forward])
  have inner : u.lookup 3 = some (.pending []) := ok.inner
  have prior : ∀ k, k ≠ 3 → t.lookup k = s.lookup k :=
    fun k ne => u.put_other 3 k _ (Ne.symm ne)
  exact ⟨t,repack (popped jobs) (Async.State.subscribe_pending inner .forward),
    ⟨ok.fresh,(prior 0 (by decide)).trans ok.first,(prior 1 (by decide)).trans ok.outer,
      (prior 2 (by decide)).trans ok.last,u.put_here _ _,
      (prior 4 (by decide)).trans ok.ignored,ok.clean⟩,rfl⟩

theorem read_total (ok : Reading s v bound) (ready : Bool) (x : Text) (post : List Job) :
    ∃ t, read s ready x post = some t ∧ Reading t v bound ∧
      t.queue = order ready s.queue (resuming x) post := by
  obtain ⟨t,run,saved,_,jobs⟩ := suspend_total ready s ok.clean (.text x) .resume post
  exact ⟨t,run,ok.next saved,jobs⟩

theorem read_next (ok : Reading s v bound) (ready : Bool) (x : Text) :
    ∃ t, read s ready x [] = some t ∧ Reading t v bound ∧
      t.queue = s.queue ++ [resuming x] := by
  obtain ⟨t,run,saved,jobs⟩ := read_total ok ready x []
  refine ⟨t,run,saved,?_⟩
  rw [jobs]
  cases ready <;> simp only [order,List.append_nil] <;> rfl

theorem resumed (ok : Reading s v bound) (jobs : s.queue = resuming x :: rest) :
    ∃ t, present s x = some t ∧ Reading t v bound ∧ t.queue = rest :=
  ⟨_,popped jobs,ok.shifted _,rfl⟩

theorem paired (start : Started v s) (x y : Text) (first second : Bool) :
    ∃ t, Pair s x y second first t ∧ Reading t v true ∧ t.queue = [] := by
  obtain ⟨a,one,sa,qa⟩ := read_total start.reading first x [adoption]
  rw [start.empty] at qa
  cases first with
  | true =>
    change a.queue = [resuming x,adoption] at qa
    obtain ⟨b,two,sb,qb⟩ := resumed sa qa
    obtain ⟨c,three,sc,qc⟩ := read_next sb second y
    rw [qb] at qc
    change c.queue = [adoption,resuming y] at qc
    obtain ⟨d,four,sd,qd⟩ := adopted sc qc
    obtain ⟨t,five,st,qt⟩ := resumed sd qd
    exact ⟨t,.ready one qa two three qc four five,st,qt⟩
  | false =>
    change a.queue = [adoption,resuming x] at qa
    obtain ⟨b,two,sb,qb⟩ := adopted sa qa
    obtain ⟨c,three,sc,qc⟩ := resumed sb qb
    obtain ⟨d,four,sd,qd⟩ := read_next sc second y
    rw [qc] at qd
    change d.queue = [resuming y] at qd
    obtain ⟨t,five,st,qt⟩ := resumed sd qd
    exact ⟨t,.later one qa two three four five,st,qt⟩

end JsProof.Test262.AsyncAtomicPair
