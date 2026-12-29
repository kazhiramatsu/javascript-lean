import Test262AsyncAtomicPairDelivery
import Test262AsyncAtomicPairReject
import Test262AsyncAtomicPairSchedule

/-!
The check concerns schedule classification. A successful count plus service of both jobs and repeated polling suffices for progress. Either first reporter gives exactly the same sorted assertions. A missing registration instead routes to the failure callback.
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

open AsyncAtomicRace (failed Caught)
open AsyncAtomicAgent (Pair FinishedJobs Result)

structure Program where
  view : View
  form : Form
  checks : List Text
  deriving Lean.ToExpr, Repr

def output (x : Agent) (c : Clock x.id) (i : Nat) :=
  (c.phase i).messages.map (fun s => x.label ++ s)

theorem output_hit {x : Agent} {c : Clock x.id} (seen : First c r n) :
    output x c (r.poll n) = [x.message] ∧
    (c.phase (r.poll n)).state.queue = [] ∧
    (c.phase (r.poll n)).state.unhandled = [] := by
  rw [output,seen.hit]
  exact ⟨rfl,rfl,rfl⟩

def decideRoute (p : Program) (registered : Agent) (lag : Lag) (first : Agent) :
    Option Outcome := do
  if (wake registered lag).1 ≠ 2 then pure failed
  else do
    let _ ← ordered (sequence first)
    pure (if p.checks = sequence .a then unit else failed)

structure Success (p : Program) (registered : Agent) (lag : Lag)
    (cs : Clocks) (r : Polling) (first : Agent) (n k : Nat) (out : AsyncAtomicAgent.Result) : Prop where
  route : decideRoute p registered lag first = some unit
  count : (wake registered lag).1 = 2
  empty : (wake registered lag).2.waiting 0 = []
  dispatch : (wake registered lag).2.events = [sent registered.id,sent registered.other.id]
  arrival : Arrival cs r first n k
  left : output first (cs first) (r.poll n) = [first.message]
  right : output first.other (cs first.other) ((next r n).poll k) = [first.other.message]
  sort : Objects.ArraySort.Ordered textual ((sequence first).map boxed) (p.checks.map boxed)
  reactions : ∃ s t, Started (expected p.view) s ∧
    Pair s first.message first.other.message (decide (k=0)) (decide (n=0)) t ∧
    FinishedJobs t unit out

theorem Success.effect (ok : Success p x lag cs r first n k out) :
    out.calls = [unit] ∧ out.ledger.queue = [] ∧ out.ledger.unhandled = [] ∧
    out.ledger.lookup 2 = some (.settled unit) := by
  obtain ⟨_,_,_,_,jobs⟩ := ok.reactions
  exact ⟨jobs.calls,jobs.empty,jobs.clean,jobs.second⟩

structure Lost (p : Program) (x : Agent) (lag : Lag) : Prop where
  notice : (wake x lag).1 ≠ 2
  abandoned : (wake x lag).2.waiting 0 ≠ []
  rejected : ∀ first, decideRoute p x lag first = some failed
  parent : ∃ s out, Started (expected p.view) s ∧ Caught s out

def run (_strict : Bool) (p : Program) : Option Nat :=
  if p.checks = sequence .a then some 5 else none

structure Runs (_strict : Bool) (p : Program) (n : Nat) : Prop where
  checks : p.checks = sequence .a
  tests : n = 5
  safety : ∀ reg lag first, decideRoute p reg lag first = some unit ↔ lag = .neither
  missed : ∀ reg (lag : Lag), lag ≠ .neither → Lost p reg lag
  memory : ∀ little firstAdd reg lag, ∃ t, AtomicAgent.Together p.view.format
    (p.view.data little) (p.view.counter little) (project p.view false (central firstAdd reg lag))
    zeros t ∧ (p.view.data little).read t = 0 ∧ (p.view.counter little).read t = 2

theorem run_iff : run strict p = some n ↔ Runs strict p n := by
  constructor
  · intro ok
    rw [run] at ok
    split at ok
    next checks =>
      cases ok
      refine ⟨checks,rfl,?_,?_,realistic p.view⟩
      · intro reg lag first
        rw [decideRoute]
        by_cases two : (wake reg lag).1 = 2
        · rw [ite_eq_right (fun h => h two),messages,checks]
          exact ⟨fun _ => (wakes_iff reg lag).mp two,
            fun _ => rfl⟩
        · rw [ite_eq_left two]
          exact ⟨(fun h => by cases h),fun e => False.elim (two ((wakes_iff reg lag).mpr e))⟩
      · intro reg lag missed
        have short : (wake reg lag).1 ≠ 2 := fun two => missed ((wakes_iff reg lag).mp two)
        obtain ⟨s,start⟩ := started (expected p.view)
        obtain ⟨out,err⟩ := caught start
        refine ⟨short,?_,fun first => ?_,s,out,start,err⟩
        · rw [(all_waiters reg lag).waiting]
          cases lag
          · exact False.elim (missed rfl)
          · intro bad; cases bad
          · intro bad; cases bad
        · rw [decideRoute,ite_eq_left short]
          rfl
    next => cases ok
  · intro ok
    rw [run,ite_eq_left ok.checks,ok.tests]

theorem Runs.either (ok : Runs strict p m) (reg first : Agent) (fair : Fair cs)
    (again : Repeated r) (order : Leads cs first) :
    ∃ n k out, Success p reg .neither cs r first n k out := by
  obtain ⟨n,k,arr⟩ := arrived fair again order
  obtain ⟨s,start⟩ := started (expected p.view)
  obtain ⟨t,path,safe,idle⟩ := paired start first.message first.other.message
    (decide (n=0)) (decide (k=0))
  obtain ⟨out,done⟩ := forwarded safe idle unit rfl
  obtain ⟨count,empty,jobs⟩ := full reg
  exact ⟨n,k,out,(ok.safety ..).mpr rfl,count,empty,jobs,arr,
    (output_hit arr.first).1,(output_hit arr.second).1,by rw [ok.checks]; exact stable first,
    s,t,start,path,done⟩

theorem Runs.observation_iff (ok : Runs strict p m) (reg : Agent) (lag : Lag)
    (cs : Clocks) (r : Polling) (again : Repeated r) :
    (∃ first n k out, Success p reg lag cs r first n k out) ↔ lag = .neither ∧ Fair cs := by
  constructor
  · rintro ⟨_,_,_,_,result⟩
    exact ⟨(wakes_iff _ _).mp result.count,result.arrival.served⟩
  · rintro ⟨rfl,fair⟩
    obtain ⟨first,order⟩ := leader fair
    exact ⟨first,ok.either reg first fair again order⟩

end JsProof.Test262.AsyncAtomicPair
