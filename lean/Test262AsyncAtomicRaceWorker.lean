import Test262AsyncAtomicRaceCut

/-!
A cross-agent job settles the native wait capability. A separate Promise reaction resumes the worker, reports one string and exits. Scheduler delays are erased from the job count.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicRace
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
open AsyncAtomicAgent (Ledger message unit Reading Started)
open Async (Outcome)

open AsyncAtomicNotify (Prototypes allocate Exposed)
open AsyncAtomicAgent (resuming present)

theorem object (p : Prototypes) (h : Objects.Heap S) (ops : Objects.Calls S) :
    let (x,k) := allocate p 1 h
    h.node x.promise = none ∧ x.capability = 1 ∧
    Objects.get ops k x.result AtomicImmediate.asyncKey (.object x.result) 1 =
      some (.normal (.primitive (.flag true)),k) ∧
    Objects.get ops k x.result AtomicImmediate.valueKey (.object x.result) 1 =
      some (.normal (.object x.promise),k) ∧
    (∀ agent, x.waiter agent = pending agent) := by
  obtain ⟨present,id,fresh,_⟩ := AsyncAtomicNotify.allocated p 1 h
  obtain ⟨flag,value⟩ := present.reads ops
  exact ⟨fresh,id,flag,value,fun _ => rfl⟩

def waiting : Ledger :=
  ({} : Ledger).alloc.alloc.put 1 (.pending [.resume])

theorem suspended :
    ({} : Ledger).alloc.alloc.subscribe 1 .resume = some waiting ∧
      waiting.lookup 0 = some (.pending []) ∧ waiting.lookup 1 = some (.pending [.resume]) ∧
      waiting.queue = [] ∧ waiting.unhandled = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- A host job is target-specific. The caller cannot settle this
capability. Jobs for a different agent do not enter this queue. -/
def deliver (agent : Nat) (e : Effect) (s : Ledger) : Option Ledger := do
  let .send target id result := e | none
  guard (target = agent)
  s.settle id (message result)

theorem wrong_realm (foreign : x ≠ y) (s : Ledger) :
    deliver y (sent x) s = none := by
  rw [sent,deliver]
  rw [guard,ite_eq_right foreign]
  rfl

def awakened := waiting.notify 1 [.resume] (message notifiedText)
def reporting := AsyncAtomicAgent.queue awakened []
def exited := reporting.notify 0 [] unit

theorem awakened_once (agent : Nat) :
    deliver agent (sent agent) waiting = some awakened ∧
    awakened.lookup 1 = some (.settled (message notifiedText)) ∧
    awakened.queue = [resuming notifiedText] ∧
    deliver agent (sent agent) awakened = some awakened := by
  have self : guard (agent = agent) = some () := by rw [guard,ite_eq_left rfl]; rfl
  exact ⟨repack self rfl,rfl,rfl,repack self rfl⟩

theorem resumed :
    present awakened notifiedText = some reporting ∧
    reporting.queue = [] ∧ reporting.lookup 0 = some (.pending []) ∧
    reporting.settle 0 unit = some exited ∧ exited.lookup 0 = some (.settled unit) ∧
    exited.lookup 1 = some (.settled (message notifiedText)) ∧
    exited.queue = [] ∧ exited.unhandled = [] :=
  ⟨by kernel_rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- A prefix may stop before delivery of the queued job or between
delivery and the await reaction. The channel is written by the reaction. -/
inductive Phase where
  | pendingJob | awaiting | reported
  deriving Repr, DecidableEq

def Phase.state : Phase → Ledger
  | .pendingJob => waiting
  | .awaiting => awakened
  | .reported => exited

def Phase.messages : Phase → List Text
  | .reported => [notifiedText]
  | _ => []

inductive Tick (agent : Nat) : Phase → Phase → Prop where
  | resolve : deliver agent (sent agent) waiting = some awakened →
      Tick agent .pendingJob .awaiting
  | resume : present awakened notifiedText = some reporting →
      reporting.settle 0 unit = some exited →
      Tick agent .awaiting .reported

inductive Steps (agent : Nat) : Phase → Nat → Phase → Prop where
  | idle : Steps agent p 0 p
  | next : Tick agent p q → Steps agent q n r → Steps agent p (n+1) r

theorem no_duplicate (run : Steps agent p n q) :
    q.messages.length ≤ 1 ∧ q.state.unhandled = [] ∧
    (q = .reported → q.state.queue = [] ∧ q.state.lookup 0 = some (.settled unit)) := by
  cases q with
  | pendingJob | awaiting => exact ⟨Nat.zero_le _,rfl,fun bad => by cases bad⟩
  | reported => exact ⟨Nat.le_refl _,rfl,fun _ => ⟨rfl,rfl⟩⟩

def remaining : Phase → Nat
  | .pendingJob => 2
  | .awaiting => 1
  | .reported => 0

theorem cost (run : Steps agent p n q) : n + remaining q = remaining p := by
  induction run with
  | idle => exact Nat.zero_add _
  | next event _ ih =>
    rw [Nat.succ_add,ih]
    cases event <;> rfl

theorem progress (agent : Nat) (p : Phase) :
    Steps agent p (remaining p) .reported := by
  have finish : Tick agent .awaiting .reported :=
    .resume resumed.1 resumed.2.2.2.1
  cases p with
  | reported => exact .idle
  | awaiting => exact .next finish .idle
  | pendingJob => exact .next (.resolve (awakened_once agent).1) (.next finish .idle)

theorem ends (run : Steps agent .pendingJob 2 q) : q = .reported := by
  have total := cost run
  cases q with
  | pendingJob | awaiting => cases total
  | reported => rfl

end JsProof.Test262.AsyncAtomicRace
