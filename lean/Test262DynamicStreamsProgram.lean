import Test262DynamicStreamsWatch
import Test262DynamicStreamsRead

/-!
All accepted reply timings end in one successful notification. The ordinary array loop returns the final native promise. The generator clients return undefined through asyncTest. For two generators, the second consumer checks its own observations only after completing the first. Its request promises may already have settled by then.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicStreams
open Objects.Assign (bind_some_iff)
open ModuleDynamic (returned assertionFailed)

def loopClient (p : Program) (early : Nat → Bool) : Option Notice := do
  let exit ← consume p.values early [] eager
  finish false (← rejectionHandler p.values p.unexpected exit)

def client (p : Program) (first second : Schedule) : Option Notice := do
  let pass ← match p.other with
    | none => inspect p.values .loop first p.values
    | some secondChecks => do
      let ok ← inspect p.values .direct first p.values
      if ok then inspect p.values .explicit second secondChecks else pure false
  finish true (if pass then returned else assertionFailed)

structure Eager (p : Program) : Prop where
  issued : ∃ b, issue p.paths {} eager = some b ∧ b.tasks.fresh = 4 ∧
    b.requests = [packet p.paths.first 0,packet p.paths.second 1,packet p.paths.last 2,
      packet p.paths.first 3]
  stops : ∀ early, consume p.values early [] eager = some (stopped p.values)
  leftover : ∃ t, ({} : Engine).alloc.settle 0 (Source.first.loaded p.values) = some t ∧
    t.queue = [] ∧ t.unhandled = [] ∧ t.lookup 0 = some (.settled (.fulfilled (.object 0)))
  done : ∀ early, loopClient p early = some ⟨.promise 2,[[.scalar .undef]]⟩

theorem eager_run (p : Program) : Eager p := by
  obtain ⟨b,raw,fresh,rs,_⟩ := issued p.paths
  refine ⟨⟨b,raw,fresh,rs⟩,ignored p.values,last_fulfilled p.values,?_⟩
  intro early
  unfold loopClient
  exact bind_some_iff.mpr ⟨_,ignored _ _,bind_some_iff.mpr ⟨_,handled _ _,direct_notice⟩⟩

structure ProducerRun (p : Program) (mode : Producer) (expectedValues : Results) : Prop where
  start : (submittedThree mode).buffer.pending = [0,1,2]
  firstIssued : (submittedThree mode).sent = initial mode
  secondIssued : (one p.values mode).sent = firstSent mode
  lastIssued : (two p.values mode).sent = elements
  requests : ∃ b, issue p.paths {} (complete p.values mode).sent = some b ∧
    b.tasks.fresh = 3 ∧ b.requests =
      [packet p.paths.first 0,packet p.paths.second 1,packet p.paths.last 2]
  completeRun : ∀ timing, run p.values mode timing = some (complete p.values mode)
  fifo : (complete p.values mode).buffer.Ordered
  empty : (complete p.values mode).buffer.pending = []
  closed : (complete p.values mode).closed = decide (mode = .loop)
  finalResponse : (complete p.values mode).buffer.find 2 = some (.reject p.values.error)
  observed : ∀ timing, inspect p.values mode timing expectedValues = some true

theorem generator_run (p : Program) (mode : Producer) : ProducerRun p mode p.values := by
  have order := (finished p.values mode ⟨false,false,false⟩).2.1
  exact ⟨rfl,rfl,rfl,rfl,⟨_,rfl,rfl,rfl⟩,fun t => (finished _ _ t).1,order,
    rfl,rfl,rfl,fun t => (inspection _ _ t _).mpr rfl⟩

def Clean (p : Program) := ∀ a b, client p a b = some ⟨.scalar .undef,[[]]⟩

theorem single_ok {p : Program} (ok : p.other = none) : Clean p := by
  intro a b
  rw [client,ok]
  exact bind_some_iff.mpr ⟨_,(generator_run p .loop).observed a,helper_notice⟩

theorem paired_ok {p : Program} (ok : p.other = some p.values) : Clean p := by
  intro a b
  rw [client,ok]
  exact bind_some_iff.mpr ⟨_,(generator_run p .direct).observed a,
    bind_some_iff.mpr ⟨_,(generator_run p .explicit).observed b,helper_notice⟩⟩

def compatible (p : Program) : Form → Bool
  | .paired => decide (p.other = some p.values)
  | _ => decide (p.other = none)

inductive Observed (p : Program) : Form → Prop where
  | loop : Eager p → Observed p .loop
  | generator : ProducerRun p .loop p.values → Clean p → Observed p .generator
  | paired : ProducerRun p .direct p.values → ProducerRun p .explicit p.values →
      p.other = some p.values → Clean p → Observed p .paired

theorem all_modes {p f} (h : compatible p f = true) : Observed p f := by
  cases f with
  | loop => exact .loop (eager_run _)
  | generator => exact .generator (generator_run _ _) (single_ok (of_decide_eq_true h))
  | paired =>
    have eq : p.other = some p.values := of_decide_eq_true h
    exact .paired (generator_run _ _) (generator_run _ _) eq (paired_ok eq)

end JsProof.Test262.DynamicStreams
