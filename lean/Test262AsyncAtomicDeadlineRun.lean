import Test262AsyncAtomicDeadlineRealm
import Test262AsyncAtomicDeadlineSchedule

/-!
Combine the wait-list event suffix with Promise jobs. A finite positive count, exact timeout conversion and the actual source claim are checked separately.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicDeadline
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (Query Response Probe Environment Responds respond respond_iff admitted
  gate area fmt inspected Good good_iff)

open AtomicNotify (Effect Waiter)
open AsyncAtomicImmediate (Work Ledger Job reserved arrayResult unitResult failedResult entry
  sequence Pending listen Ready During Collected collect shift Assertion Verified asserted
  asserted_iff ResultLog signal Delivered)

open AsyncAtomicNotify (WaitState Woken sleeper add signals notifiedText notifiedValue
  fulfilled deliver direct Single Prototypes Exposed Present allocate)

structure Program where
  deadline : Nat
  count : Nat
  expected : Text
  deriving Repr, Lean.ToExpr

def Program.checks (p : Program) : List Assertion := [⟨0,.text p.expected⟩]

def Program.allowed (p : Program) :=
  admits p.deadline && decide (0 < p.count ∧ p.count ≤ 2^53)

structure Supported (p : Program) : Prop where
  delay : Finite p.deadline
  positive : 0 < p.count
  exactCount : p.count ≤ 2^53

theorem support_iff {p : Program} : p.allowed = true ↔ Supported p := by
  rw [Program.allowed,Bool.and_eq_true,finite_iff,decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.delay,h.positive,h.exactCount⟩⟩

/-- All states here are after the initial Script job. A timeout job can
be queued, but cannot run between the two atomic data events. -/
structure Checkpoint (S : Type) where
  returned : Nat
  bytes : Bytes
  now : State S

def launch (p : Program) (caller key : Nat) (little : Bool) (s : WaitState S) :
    Option (Checkpoint S) := do
  guard p.allowed
  let waiting := add caller key exposed.capability s
  let first ← listen reserved
  let changed := written little
  let (n,t) := AtomicNotify.notify caller key (AtomicNotify.normalize (.ofNat p.count)) waiting
  let queued ← deliver first (t.events.drop s.events.length)
  pure ⟨n,changed,t,queued,[]⟩

structure Called (p : Program) (caller key : Nat) (little : Bool) (s : WaitState S)
    (start : Checkpoint S) (out : ResultLog) : Prop where
  returned : start.returned = 1
  serial : Serial (fmt layout) (area layout little) [inspected layout 0,increment] zeros start.bytes
  after : (area layout little).read start.bytes = 1
  notifications : Woken s start.now.waiters key 0 1
  ready : start.now.ledger.queue = [(.examine,fulfilled)]
  trace : Reactions caller key start.now.waiters p.checks out
  runs : ∀ xs, actions xs = [.check,.done] →
    drain caller key p.checks xs start.now =
      some ⟨start.now.waiters,out.ledger,out.reports.map reported⟩

theorem Supported.total {p : Program} (ok : Supported p)
    (caller key : Nat) (little : Bool) (s : WaitState S) (clear : s.waiting key = []) :
    ∃ start out, launch p caller key little s = some start ∧
      Called p caller key little s start out := by
  let w := (notified caller key p.count s).2
  have complete : (notified caller key p.count s).1 = 1 ∧ Woken s w key 0 1 :=
    completed ok.positive ok.exactCount clear caller
  obtain ⟨out,ran⟩ := scheduled complete.2.cleared caller p.checks
  obtain ⟨first,queued,listenOk,_,_,fired,ready,steps⟩ := ran.ready
  let start : Checkpoint S := ⟨1,written little,w,queued,[]⟩
  refine ⟨start,out,?_,rfl,(memory little).1,(memory little).2.1,complete.2,ready,ran,steps⟩
  have sent : w.events.drop s.events.length = signals 0 1 := by
    rw [complete.2.delivered,List.drop_left]
  rw [launch,support_iff.mpr ok]
  refine repack (show guard true = some () from rfl) (repack listenOk ?_)
  change (do
    let jobs ← deliver first (w.events.drop s.events.length)
    pure (Checkpoint.mk (notified caller key p.count s).1 (written little)
      ⟨w,jobs,[]⟩)) = some start
  rw [sent,fired,complete.1]
  rfl

def run (_strict : Bool) (p : Program) : Option Nat :=
  if p.allowed && p.checks.all (Assertion.check [notifiedValue]) then some 1 else none

structure Runs (_strict : Bool) (p : Program) (n : Nat) : Prop where
  count : n = 1
  supported : Supported p
  expected : Verified [notifiedValue] p.checks

theorem run_iff : run strict p = some n ↔ Runs strict p n := by
  rw [run]
  constructor
  · intro ok
    split at ok
    next good =>
      cases ok
      rw [Bool.and_eq_true,support_iff,AsyncAtomicImmediate.verified_iff] at good
      exact ⟨rfl,good.1,good.2⟩
    next => cases ok
  · rintro ⟨rfl,allowed,checks⟩
    rw [support_iff.mpr allowed,AsyncAtomicImmediate.verified_iff.mpr checks]
    rfl

theorem Runs.effects (ok : Runs strict p n)
    (caller key : Nat) (little : Bool) (s : WaitState S) (clear : s.waiting key = []) :
    ∃ start out, launch p caller key little s = some start ∧
      Called p caller key little s start out ∧ start.returned = n ∧
      out.reports.map reported = [[]] ∧ out.ledger.queue = [] ∧ out.ledger.unhandled = [] := by
  obtain ⟨start,out,boot,exec⟩ := ok.supported.total caller key little s clear
  obtain ⟨once,idle,clean⟩ := exec.trace.once
  exact ⟨start,out,boot,exec,exec.returned.trans ok.count.symm,once.mpr ok.expected,idle,clean⟩

end JsProof.Test262.AsyncAtomicDeadline
