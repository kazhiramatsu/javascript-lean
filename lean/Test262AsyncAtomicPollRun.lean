import Test262AsyncAtomicPollProgress

/-!
Source acceptance covers the finite time conversions and control choices, including an unserved queue. Eventual test success depends on the actual host schedule and elapsed times.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicPoll
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Bytes zeros)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (area fmt inspected)
open AtomicNotify (Effect Waiter)
open AsyncAtomicNotify (sleeper requests addAll)
open AsyncAtomicExpiry (expired)
open AtomicWaitGate (Layout)
open AsyncAtomicImmediate (Work Ledger Job unitResult arrayResult)
open Async (Outcome)

/-- The single call destructures both fields immediately. In the
aggregate case the self-invoking poll happens before the three waits.
The first timer cannot run during the initial Script job. -/
inductive Stage where
  | launch
  | initialPoll
  | subscribe
  deriving Repr, Lean.ToExpr, DecidableEq

def Kind.setup : Kind → List Stage
  | .single => [.launch,.initialPoll,.subscribe]
  | .group _ => [.initialPoll,.launch,.subscribe]

def Kind.probes (k : Kind) := Decision.complete.tests k

def run (_strict : Bool) (p : Program) : Option Nat :=
  if p.expected = p.kind.results then some p.kind.probes else none

structure Runs (_strict : Bool) (p : Program) (count : Nat) : Prop where
  expected : p.expected = p.kind.results
  probes : count = p.kind.probes
  objects : ∀ h, AsyncAtomicExpiry.Linked h → ∃ u vs,
    Registered h p.kind.first p.kind.inputs u vs ∧
    (enrolled p.kind).waiting 0 = vs.map (AsyncAtomicNotify.Exposed.waiter 0)
  memory : ∀ little, Serial (fmt p.kind.layout) (area p.kind.layout little)
      (loads p.kind) zeros zeros
  total : ∀ order xs, Admitted p.kind order xs → ∃ s t u,
    Finished p.kind order xs s t u

theorem run_iff : run strict p = some n ↔ Runs strict p n := by
  constructor
  · intro ok
    rw [run] at ok
    split at ok
    next expected =>
      cases ok
      refine ⟨expected,rfl,?_,fun b => (physical p.kind b).1,fun _ _ => finishes⟩
      intro h linked
      obtain ⟨u,vs,t⟩ := register linked p.kind.first p.kind.inputs
      exact ⟨_,_,t,(t.installed (k := p.kind)).1⟩
    next => cases ok
  · intro ok
    rw [run,ite_eq_left ok.expected,ok.probes]

theorem Runs.boot (ok : Runs strict p n) (clock : Timed start now late) :
    ∃ s, Starts p.kind s ∧ poll p start now s =
      some (if late then .deadline else .later) ∧
      (p.kind.setup = [.launch,.initialPoll,.subscribe] ∨
       p.kind.setup = [.initialPoll,.launch,.subscribe]) := by
  obtain ⟨s,_,_,before⟩ := ok.total _ _ (admitted p.kind .abc .separate)
  exact ⟨s,before.launch,first p clock before.launch.unanswered,
    by cases p.kind with | single => exact .inl rfl | group => exact .inr rfl⟩

theorem Runs.outcomes (ok : Runs strict p n) (valid : Admitted p.kind order xs)
    (misses : Nat) :
    ∃ s t u, Finished p.kind order xs s t u ∧
      Stop p t0 s (track xs misses) edge u .complete ∧
      Stop p t0 s (track xs misses) past u .deadline ∧
      Stop p t0 s [] past s .deadline := by
  obtain ⟨s,t,u,run⟩ := ok.total _ _ valid
  exact ⟨_,_,_,run,run.progress ok.expected misses⟩

theorem Runs.unserved (ok : Runs strict p n) (misses : Nat) :
    ∃ s, Starts p.kind s ∧ Loop p t0 s (List.replicate misses (.check t0)) s ∧
      s.tasks.queue = [] ∧ s.reply = none ∧ s.archive.waiting 0 ≠ [] := by
  obtain ⟨s,start,check,_⟩ := ok.boot beginning
  have again : poll p t0 t0 s = some .later := check
  have retry := (Loop.nil (p := p) (s := s) (start := t0)).retry again misses
  rw [List.append_nil] at retry
  refine ⟨s,start,retry,start.vacant,start.unanswered,?_⟩
  rw [start.waiters]
  cases p.kind <;> intro no <;> cases no

end JsProof.Test262.AsyncAtomicPoll
