import Test262IteratorAttemptExpect

/-!
A verified call must have invoked the callback and reached its
resize attempt. The assertions inspect the exact return value, every
ordered argument list and the result heap. The second call keeps the
first call's result heap and the expectation bindings already set.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorAttempt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (Bytes zeros)
open Resizable (Block)
open ForOf.Resize (scalar load)
open TypedArrayResize (format)
open IteratorResize (Buffer Region owner)
open ArrayCallback (Method Invocation Trail)
open IteratorResizeCallback (State Memory Plan callbackId initial operations)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat)
open Assign (lengthKey indexKey)

def Frame.outputs (q : Frame) (env : Assignments) (z : Trail State) : Bool :=
  match z.result with
  | .normal v =>
    z.heap.extra.resized &&
      (columns env z.events 0 q.call.assertions.arguments &&
       matchesResult env z.heap q.before.nodes.length v q.call.assertions.result)
  | _ => false

def Frame.evaluate (q : Frame) (env : Assignments) : Option (Trail State) := do
  let z ← q.run
  guard (q.outputs env z)
  return z

structure Verified (q : Frame) (env : Assignments) (z : Trail State) : Prop where
  steps : ArrayCallback.Executes q.ops q.before q.request z
  bound : z.events.length ≤ 3
  attempted : z.heap.extra.resized = true
  arguments : Recorded env z.events 0 q.call.assertions.arguments
  result : ∃ v, z.result = .normal v ∧
    Satisfied env z.heap q.before.nodes.length v q.call.assertions.result

variable {q : Frame} {env : Assignments} {z w : Trail State}

theorem verified_iff : q.evaluate env = some z ↔ Verified q env z := by
  constructor
  · intro ok
    obtain ⟨_,run,ok⟩ := unpack ok
    obtain ⟨_,checked,done⟩ := unpack ok
    cases done
    obtain ⟨steps,bound⟩ := ArrayCallback.run_iff.mp run
    have outputs := guarded checked
    rw [Frame.outputs] at outputs
    cases result : z.result with
    | typeError | throwValue => rw [result] at outputs;cases outputs
    | normal v =>
      rw [result] at outputs
      obtain ⟨tried,rest⟩ := Bool.and_eq_true_iff.mp outputs
      obtain ⟨args,test⟩ := Bool.and_eq_true_iff.mp rest
      exact ⟨steps,bound,tried,columns_iff.mp args,v,result,matches_iff.mp test⟩
  · intro ok
    have run : q.run = some z := ArrayCallback.run_iff.mpr ⟨ok.steps,ok.bound⟩
    obtain ⟨v,result,matchResult⟩ := ok.result
    have outputs : q.outputs env z = true := by
      rw [Frame.outputs,result]
      exact Bool.and_eq_true_iff.mpr ⟨ok.attempted,Bool.and_eq_true_iff.mpr
        ⟨columns_iff.mpr ok.arguments,matches_iff.mpr matchResult⟩⟩
    rw [Frame.evaluate]
    refine repack run ?_
    rw [outputs]
    rfl

theorem Verified.unique (a : Verified q env z) (b : Verified q env w) : z = w :=
  a.steps.deterministic b.steps

theorem Verified.invocation (a : Verified q env z) (small : q.size ≤ 3) :
    ∃ ev ∈ z.events, ∃ fn, ev.call = some fn := by
  have hit := (chronological small a.steps).2.mp a.attempted
  suffices ∀ events : List ArrayCallback.Event, 0 < (events.filterMap q.observation).length →
      ∃ ev ∈ events, ∃ fn, ev.call = some fn from this _ hit
  intro events
  induction events with
  | nil => intro bad;cases bad
  | cons ev rest ih =>
    intro visited
    cases called : ev.call with
    | some fn => exact ⟨_,.head _,_,called⟩
    | none =>
      have skipped : q.observation ev = none := by rw [Frame.observation,called];rfl
      rw [List.filterMap_cons,skipped] at visited
      obtain ⟨x,mem,fn,called⟩ := ih visited
      exact ⟨x,.tail _ mem,fn,called⟩

def Program.first (p : Program) (allowed : Bool) : Frame :=
  ⟨p.shrink,⟨IteratorResize.heap.nodes,{}⟩,3,allowed⟩

def Program.second (p : Program) (firstOK secondOK : Bool) (z : Trail State) : Frame :=
  ⟨p.grow,z.heap,(p.first firstOK).after,secondOK⟩

def Frame.writes (q : Frame) :=
  if q.allowed then q.attempt.success else q.attempt.failure

def Program.schedule (p : Program) (a b : Bool) : Option (Trail State × Trail State) := do
  let env ← (p.first a).writes
  let first ← (p.first a).evaluate env
  let none := (p.second a b first).writes | none
  let second ← (p.second a b first).evaluate env
  return (first,second)

structure Success (p : Program) (a b : Bool) (env : Assignments) (z w : Trail State) : Prop where
  selected : (p.first a).writes = some env
  shrink : Verified (p.first a) env z
  inherited : (p.second a b z).writes = none
  grow : Verified (p.second a b z) env w

variable {p : Program} {a b : Bool}

theorem schedule_iff : p.schedule a b = some (z,w) ↔ ∃ env, Success p a b env z w := by
  constructor
  · intro ok
    obtain ⟨env,selected,ok⟩ := unpack ok
    obtain ⟨first,shrink,ok⟩ := unpack ok
    cases updates : (p.second a b first).writes with
    | some => rw [updates] at ok;cases ok
    | none =>
      rw [updates] at ok
      obtain ⟨_,grow,done⟩ := unpack ok
      cases done
      exact ⟨env,selected,verified_iff.mp shrink,updates,verified_iff.mp grow⟩
  · rintro ⟨env,yes⟩
    refine repack yes.selected (repack (verified_iff.mpr yes.shrink) ?_)
    rw [yes.inherited]
    exact repack (verified_iff.mpr yes.grow) rfl
end JsProof.Test262.IteratorAttempt
