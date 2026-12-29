import Test262AsyncAtomicBoundaryWorker
import Test262AsyncAtomicAgentRun

/-!
The asyncTest harness subscribes to the async callback before its first resumption. Accesses to getReportAsync occur in order. A miss schedules another poll and does not settle the pending promise.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicBoundary
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicViews (Generator Shape span History Instruction Boundary Accessed memory)
open Objects.TypedArrays (Element Witness)
open TypedArrayResize (format)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Step Reply Record Serial Transfer)
open AtomicImmediate (Answer)
open AsyncAtomicAgent (Ledger unit message queue resuming present read pop popped)
open AtomicAgent (Mail Steps Finished)
open Async (Outcome)

/-- Capability 0 denotes testFunc(), 1 its first getReportAsync,
and 2 the promise returned by testFunc().then(...). In the pending
case the first poll succeeds only after .then is installed. -/
def launch (ready : Bool) (x : Text) : Option Ledger := do
  let start := ({} : Ledger).alloc
  if ready then
    let t ← read start true x []
    t.alloc.subscribe 0 .done
  else
    let t ← start.alloc.subscribe 1 .resume
    let u ← t.alloc.subscribe 0 .done
    u.settle 1 (message x)

structure Busy (s : Ledger) : Prop where
  outer : s.lookup 0 = some (.pending [.done])
  last : s.lookup 2 = some (.pending [])
  supply : 2 < s.fresh
  empty : s.queue = []
  clean : s.unhandled = []

structure Started (ready : Bool) (x : Text) (s : Ledger) : Prop where
  trace : ∃ t, launch ready x = some t ∧ t.queue = [resuming x] ∧ present t x = some s
  settled : s.lookup 1 = some (.settled (message x))
  active : Busy s
  count : s.fresh = 3

theorem launched (ready : Bool) (x : Text) : ∃ s, Started ready x s := by
  cases ready
  · let t := ({} : Ledger).alloc.alloc.put 1 (.pending [.resume])
    let u := (t.alloc.put 0 (.pending [.done])).notify 1 [.resume] (message x)
    exact ⟨_,⟨u,rfl,rfl,popped rfl⟩,rfl,⟨rfl,rfl,Nat.lt_succ_self _,rfl,rfl⟩,rfl⟩
  · let t := AsyncAtomicAgent.offered ({} : Ledger).alloc (.text x)
    let u := (queue t [resuming x]).alloc.put 0 (.pending [.done])
    exact ⟨_,⟨u,rfl,rfl,popped rfl⟩,rfl,⟨rfl,rfl,Nat.lt_succ_self _,rfl,rfl⟩,rfl⟩

inductive Collect : Ledger → List Bool → List Text → Ledger → Prop where
  | empty : Collect s [] [] s
  | push : read s ready x [] = some t → t.queue = [resuming x] →
      present t x = some u → Collect u bs xs v →
      Collect s (ready::bs) (x::xs) v

theorem collect {flags : List Bool} {xs : List Text} (ok : Busy s)
    (same : flags.length = xs.length) :
    ∃ t, Collect s flags xs t ∧ Busy t ∧ t.fresh = s.fresh + xs.length := by
  induction xs generalizing flags s with
  | nil =>
    cases flags with
    | nil => exact ⟨_,.empty,ok,rfl⟩
    | cons => cases same
  | cons x xs ih =>
    cases flags with
    | nil => cases same
    | cons ready flags =>
      obtain ⟨t,asked,frame,_,jobs⟩ :=
        AsyncAtomicAgent.suspend_total ready s ok.clean (.text x) .resume []
      rw [ok.empty] at jobs
      have jobs : t.queue = [resuming x] := by cases ready <;> exact jobs
      have busy : Busy (queue t []) :=
        ⟨(frame.old 0 (Nat.lt_trans (by decide) ok.supply)).trans ok.outer,
         (frame.old 2 ok.supply).trans ok.last,
         by change 2 < t.fresh; rw [frame.fresh]; exact Nat.le.step ok.supply,rfl,frame.clean⟩
      obtain ⟨v,tail,final,count⟩ := ih busy (Nat.succ.inj same)
      refine ⟨v,.push asked jobs (popped jobs) tail,final,?_⟩
      change v.fresh = t.fresh + xs.length at count
      rw [count,frame.fresh,Nat.add_assoc,Nat.add_comm 1]
      rfl

theorem Collect.unique (a : Collect s flags xs t) (b : Collect s flags xs u) : t = u := by
  induction a generalizing u with
  | empty => cases b; rfl
  | push ask _ got _ ih =>
    cases b with
    | push ask' _ got' rest =>
      cases Option.some.inj (ask.symm.trans ask')
      cases Option.some.inj (got.symm.trans got')
      exact ih rest

theorem Started.unique (a : Started ready x s) (b : Started ready x t) : s = t := by
  obtain ⟨_,one,_,two⟩ := a.trace
  obtain ⟨_,one',_,two'⟩ := b.trace
  cases Option.some.inj (one.symm.trans one')
  exact Option.some.inj (two.symm.trans two')

end JsProof.Test262.AsyncAtomicBoundary
