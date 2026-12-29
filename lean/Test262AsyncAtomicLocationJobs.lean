import Test262AsyncAtomicLocationReject

/-!
Parent jobs after zero, one or both read requests. Before a pending first report is resumed the adopting reaction is already attached. An immediate report allows the callback to attempt its fourth notification before the adoption job.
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

inductive Interrupt (s : Ledger) : Bool → AsyncAtomicAgent.Result → Prop where
  | immediate :
      read s true notifiedText [adoption] = some t →
      t.queue = [resuming notifiedText,adoption] →
      present t notifiedText = some u → Early u out → Interrupt s true out
  | delayed :
      read s false notifiedText [adoption] = some t →
      t.queue = [adoption,resuming notifiedText] →
      adopt t = some u → present u notifiedText = some w →
      FinishedJobs w failed out → Interrupt s false out

theorem stopped (start : Started v s) (ready : Bool) :
    ∃ out, Interrupt s ready out := by
  obtain ⟨state,run,safe,jobs⟩ :=
    AsyncAtomicPair.read_total start.reading ready notifiedText [adoption]
  rw [start.empty] at jobs
  cases ready with
  | true =>
    change state.queue = [resuming notifiedText,adoption] at jobs
    obtain ⟨next,pop,valid,post⟩ := AsyncAtomicPair.resumed safe jobs
    obtain ⟨out,error⟩ := early valid post
    exact ⟨out,.immediate run jobs pop error⟩
  | false =>
    change state.queue = [adoption,resuming notifiedText] at jobs
    obtain ⟨middle,forward,known,wait⟩ := AsyncAtomicPair.adopted safe jobs
    obtain ⟨last,pop,valid,empty⟩ := AsyncAtomicPair.resumed known wait
    obtain ⟨out,error⟩ := AsyncAtomicPair.forwarded valid empty failed rfl
    exact ⟨out,.delayed run jobs forward pop error⟩

def Branch.outcome : Branch → Outcome
  | .passed => unit
  | _ => failed

def Branch.reads : Branch → Nat
  | .missB => 0
  | .missA => 1
  | .passed => 2

inductive Parent (s : Ledger) (readB readA : Bool) :
    Branch → AsyncAtomicAgent.Result → Prop where
  | none : Caught s out → Parent s readB readA .missB out
  | once : Interrupt s readB out → Parent s readB readA .missA out
  | twice : Pair s notifiedText notifiedText readA readB t → FinishedJobs t unit out →
      Parent s readB readA .passed out

theorem parent (start : Started v s) (readB readA : Bool) (e : Branch) :
    ∃ out, Parent s readB readA e out := by
  cases e with
  | missB =>
    obtain ⟨out,error⟩ := AsyncAtomicPair.caught start
    exact ⟨out,.none error⟩
  | missA =>
    obtain ⟨out,error⟩ := stopped start readB
    exact ⟨out,.once error⟩
  | passed =>
    obtain ⟨t,both,safe,idle⟩ :=
      AsyncAtomicPair.paired start notifiedText notifiedText readB readA
    obtain ⟨out,done⟩ := AsyncAtomicPair.forwarded safe idle unit rfl
    exact ⟨out,.twice both done⟩

def Settled (out : AsyncAtomicAgent.Result) (r : Outcome) :=
  out.calls = [r] ∧ out.ledger.queue = [] ∧ out.ledger.unhandled = [] ∧
    out.ledger.lookup 2 = some (.settled unit)

theorem settled (jobs : FinishedJobs s r out) : Settled out r :=
  ⟨jobs.calls,jobs.empty,jobs.clean,jobs.second⟩

theorem Parent.exactly (done : Parent s i j e out) : Settled out e.outcome := by
  cases done with
  | none bad => exact ⟨bad.calls,bad.empty,bad.clean,bad.script⟩
  | once wait =>
    cases wait with
    | immediate _ _ _ bad => exact ⟨bad.calls,bad.empty,bad.clean,bad.script⟩
    | delayed _ _ _ _ bad => exact settled bad
  | twice _ ok => exact settled ok

end JsProof.Test262.AsyncAtomicLocation
