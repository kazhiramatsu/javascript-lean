import Test262AsyncAtomicBoundaryRun

/-!
All finite fair schedules use the same immutable channel projection. Any unfinished finite prefix has a finite completion. A failing comparison after collecting all messages instead delivers a single Test262Error argument.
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

open AsyncAtomicAgent (availability)
open AtomicAgent (Event Accounted)

/-- Both parties can poll immediately. No counter or startup signal
is used and neither side can observe the worker's private buffer. -/
def mailbox (xs : List Text) : Mail :=
  {active := true, observed := true, future := xs}

theorem intact (xs : List Text) : Accounted xs (mailbox xs) :=
  ⟨rfl,fun _ => rfl,fun h => by cases h⟩

theorem delivered (walk : Steps (mailbox xs) trace s) (done : Finished s) :
    s.received = xs ∧ AtomicAgent.sent trace = xs := by
  have ok := walk.preserves (intact xs)
  have split := ok.split
  have rest := (ok.closed done.exited).2
  have all := walk.produced
  rw [done.drained,rest,List.nil_append,List.append_nil] at split
  rw [rest,List.append_nil] at all
  exact ⟨split,all.symm⟩

theorem live (walk : Steps (mailbox xs) trace s) :
    s.active = true ∧ s.observed = true := by
  suffices ∀ a b es, Steps a es b → a.active = true → a.observed = true →
      b.active = true ∧ b.observed = true from this _ _ _ walk rfl rfl
  intro a b es steps
  induction steps with
  | done => exact fun x y => ⟨x,y⟩
  | cons e _ ih =>
    intro x y
    cases e with
    | announce => exact ih rfl y
    | see => exact ih x rfl
    | spin | leave | send | miss | take => exact ih x y

theorem can_finish (walk : Steps (mailbox xs) trace s) :
    ∃ more t, Steps s more t ∧ Finished t ∧ t.received = xs := by
  obtain ⟨es,t,more,done⟩ := AtomicAgent.started s (live walk).1
    (walk.preserves (intact xs))
  exact ⟨es,t,more,done,(delivered (walk.append more) done).1⟩

theorem delivery (walk : Steps (mailbox (reports gs)) trace s) (done : Finished s)
    (checks : List Text) :
    ∃ out, Consumption (availability true trace) s.received checks out := by
  have count := AsyncAtomicAgent.arrival_length walk true
  change 0 + _ = _ at count
  rw [Nat.zero_add] at count
  apply consume count
  rw [(delivered walk done).1]
  intro bad
  cases bad

structure Passed (p : Program) (trace : List Event) (s : Mail) (out : Completion) : Prop where
  sent : AtomicAgent.sent trace = p.checks
  received : s.received = p.checks
  jobs : Consumption (availability true trace) s.received p.checks out
  one : out.calls = [[]]
  count : out.ledger.fresh = 5
  loop : Counts (.ofNat 0) s.received.length

theorem Runs.observed (ok : Runs strict p n)
    (walk : Steps (mailbox (reports p.indices)) trace s) (done : Finished s) :
    ∃ out, Passed p trace s out := by
  obtain ⟨out,consumed⟩ := delivery walk done p.checks
  obtain ⟨received,sent⟩ := delivered walk done
  refine ⟨out,sent.trans ok.expected,received.trans ok.expected,consumed,?_,?_,?_⟩
  · rw [received,ok.expected] at consumed
    exact consumed.success
  · rw [consumed.supply,received]
    rfl
  · rw [received]
    exact three

theorem wrong {p : Program} (bad : reports p.indices ≠ p.checks)
    (walk : Steps (mailbox (reports p.indices)) trace s) (done : Finished s) :
    ∃ out, Consumption (availability true trace) s.received p.checks out ∧
      out.calls = [[.testError 0]] := by
  obtain ⟨out,run⟩ := delivery walk done p.checks
  exact ⟨out,run,run.rejected (by rw [(delivered walk done).1]; exact bad)⟩

end JsProof.Test262.AsyncAtomicBoundary
