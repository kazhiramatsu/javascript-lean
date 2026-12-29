import Test262AsyncAtomicWakeInvariant

/-!
Both branches await the value field. A mismatch still requires a resume job on the string, while a pending wait requires timeout delivery and the awaited reaction. The worker reports duration before status, then leaves.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicWake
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
open AtomicWaitGate (Layout)
open AsyncAtomicExpiry (expired)

open AtomicImmediate (Answer)
open AsyncAtomicAgent (present resuming queue)
open AsyncAtomicFast (Active newlyStarted BeforeSend)
open AsyncAtomicRace (waiting)

open AsyncAtomicNotify (Prototypes allocate)

/-- The active wait returns a Promise. It is not settled on this stack. -/
theorem pendingObject (p : Prototypes) (h : Objects.Heap S) (call : Objects.Calls S) :
    let (x,k) := allocate p 1 h
    h.node x.promise = none ∧ x.capability = 1 ∧
    Objects.get call k x.result AtomicImmediate.asyncKey (.object x.result) 1 =
      some (.normal (.primitive (.flag true)),k) ∧
    Objects.get call k x.result AtomicImmediate.valueKey (.object x.result) 1 =
      some (.normal (.object x.promise),k) ∧
    x.waiter 1 = sleeper 1 1 :=
  let fetched := AsyncAtomicRace.object p h call
  ⟨fetched.1,fetched.2.1,fetched.2.2.1,fetched.2.2.2.1,fetched.2.2.2.2 1⟩

theorem immediateObject (h : AtomicImmediate.World S) (proto : Objects.ObjectId)
    (call : Objects.Calls (AtomicImmediate.External S)) :
    let (id,k) := AtomicImmediate.publish h proto .mismatch
    Objects.get call k id AtomicImmediate.asyncKey (.object id) 1 =
      some (.normal (.primitive (.flag false)),k) ∧
    Objects.get call k id AtomicImmediate.valueKey (.object id) 1 =
      some (.normal (.primitive (.text (ascii "not-equal"))),k) :=
  AtomicImmediate.reads h proto .mismatch call

inductive Resumed : Answer → List Effect → Ledger → Prop where
  | quick : BeforeSend newlyStarted ⟨true,⟨[],.mismatch⟩⟩ t →
      Resumed .mismatch [] t
  | expired :
      newlyStarted.alloc.subscribe 1 .resume = some waiting →
      waiting.lookup 1 = some (.pending [.resume]) →
      waiting.queue = [] →
      waiting.settle 1 (message expired) = some s →
      s.queue = [resuming expired] →
      present s expired = some t →
      t.lookup 1 = some (.settled (message expired)) →
      Resumed .timed [AsyncAtomicExpiry.signal 1] t

theorem resumed (a : Answer) :
    ∃ t, Resumed a (published a) t ∧ Active t := by
  cases a with
  | mismatch =>
    obtain ⟨t,run,active,_⟩ := AsyncAtomicFast.next AsyncAtomicFast.started ⟨true,⟨[],.mismatch⟩⟩
    exact ⟨t,.quick run,active⟩
  | timed =>
    let s := waiting.notify 1 [.resume] (message expired)
    let t := queue s []
    have settled : waiting.settle 1 (message expired) = some s :=
      Async.State.settle_pending AsyncAtomicRace.suspended.2.2.1 _ rfl
    have ready : s.queue = [resuming expired] := rfl
    exact ⟨t,.expired AsyncAtomicRace.suspended.1 AsyncAtomicRace.suspended.2.2.1
      AsyncAtomicRace.suspended.2.2.2.1 settled ready (AsyncAtomicAgent.popped ready)
      (waiting.put_here _ _),by exact ⟨by decide,rfl,rfl,rfl⟩⟩

def reports (r : Sample) (a : Answer) : List Text := [r.report,a.string]

structure Worker (c : Clock) (r : Sample) (a : Answer) (out : Ledger) : Prop where
  beforeMessages : ∃ t, Resumed a (published a) t ∧ Active t ∧ t.settle 0 unit = some out
  sampled : Measured c r
  callback : out.lookup 0 = some (.settled unit)
  idle : out.queue = []
  handled : out.unhandled = []
  ready : ∀ value ∈ reports r a, (Datum.text value).truth = true

theorem worker (ok : Measured c r) (a : Answer) : ∃ out, Worker c r a out := by
  obtain ⟨t,step,active⟩ := resumed a
  let out := t.notify 0 [] unit
  have settled : t.settle 0 unit = some out :=
    Async.State.settle_pending active.openHandler _ rfl
  refine ⟨out,⟨t,step,active,settled⟩,ok,t.put_here _ _,?_,active.clean,?_⟩
  · change t.queue ++ [] = []
    rw [active.queue]; rfl
  · intro x mem
    cases mem with
    | head => exact ok.delivered
    | tail _ mem =>
      cases mem with
      | head => cases a <;> rfl
      | tail _ no => cases no

end JsProof.Test262.AsyncAtomicWake
