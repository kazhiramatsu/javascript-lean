import FlowRun
import FlowClassAbruptHeap
import FlowClassAbruptOrder
import FlowClassEvents

/-! One heap is threaded from scope setup through all assertions.
    Every accepted assertion is a finite trace with a blocked property
    continuation, even when later assertions allocate further objects. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.KeyAbruptFlow
open Values Objects KeyAbrupt
open Flow (Runs)
open Flow.Effect (Implements)

variable {s : Scope} {h t u : Store} {xs ys : List Assertion}
  {events other : List KeyAbrupt.Observation} {p : KeyAbrupt.Program}

def sequence (s : Scope) (xs : List Assertion) : Task (List KeyAbrupt.Observation) :=
  Flow.Events.compile (observe s) xs

theorem sequence_iff :
    Runs machine (sequence s xs) h events t ↔ Checked s h xs events t := by
  induction xs generalizing h events with
  | nil =>
    constructor
    · intro run; cases run; exact .done
    · intro ok; cases ok; exact .done
  | cons x xs ih =>
    rw [sequence,Flow.Events.cons]
    constructor
    · rintro ⟨_,_,_,head,tail,rfl⟩
      exact .next (observe_iff.mp head) (ih.mp tail)
    · intro ok
      cases ok with
      | next a b => exact ⟨_,_,_,observe_iff.mpr a,ih.mpr b,rfl⟩

def Evaluates (s : Scope) (h : Store) (xs : List Assertion)
    (events : List KeyAbrupt.Observation) (t : Store) : Prop :=
  Flow.VM.Trace expand (Flow.VM.start (sequence s xs) h) (Flow.VM.start (.done events) t)

theorem evaluates_iff : Evaluates s h xs events t ↔ Checked s h xs events t :=
  Flow.VM.execution_iff.trans sequence_iff

theorem append_iff : Evaluates s h (xs ++ ys) events t ↔
    ∃ first mid last, Evaluates s h xs first mid ∧ Evaluates s mid ys last t ∧
      events = first ++ last := Flow.Events.trace_append

theorem observed_at {a : Assertion} (ran : Evaluates s h (xs ++ a :: ys) events t) :
    ∃ before after first o last fault, events = first ++ o::last ∧
      Evaluates s h xs first before ∧ Runs machine (observe s a) before o after ∧
      Matches after fault a.expected ∧
      (∀ k, Runs machine (follow (computed s a.definition.term) k)
        before ⟨.error fault,o.events⟩ after) ∧ Evaluates s after ys last t := by
  obtain ⟨_,_,_,_,_,eq,pre,ok,post⟩ := (evaluates_iff.mp ran).at_assertion
  obtain ⟨_,matched,blocked⟩ := no_continuation (observe_iff.mpr ok)
  exact ⟨_,_,_,_,_,_,eq,evaluates_iff.mpr pre,observe_iff.mpr ok,matched,blocked,
    evaluates_iff.mpr post⟩

def program (p : KeyAbrupt.Program) : Task (List KeyAbrupt.Observation) :=
  (prepare p.setup).bind fun scope => sequence scope p.assertions

def Execution (p : KeyAbrupt.Program) (events : List KeyAbrupt.Observation) (t : Store) : Prop :=
  Flow.VM.Trace expand (Flow.VM.start (program p) start.2) (Flow.VM.start (.done events) t)

theorem execution_iff : Execution p events t ↔
    Checked (KeyAbrupt.prepare p.setup).1 (KeyAbrupt.prepare p.setup).2 p.assertions events t := by
  rw [Execution,Flow.VM.execution_iff,program,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,init,rest⟩
    rw [prepare_iff.mp init]
    exact sequence_iff.mp rest
  · intro ok
    exact ⟨_,_,prepare_iff.mpr rfl,sequence_iff.mpr ok⟩

theorem unique (a : Execution p events t) (b : Execution p other u) :
    events = other ∧ t = u :=
  (Flow.VM.execution_iff.mp a).deterministic (Flow.VM.execution_iff.mp b)

theorem count (a : Execution p events t) : events.length = p.assertions.length :=
  Flow.Events.length (sequence_iff.mpr (execution_iff.mp a))

def Success (p : KeyAbrupt.Program) : Prop := p.assertions ≠ [] ∧ ∃ events t, Execution p events t

theorem success_iff : Success p ↔ p.Success :=
  ⟨fun ⟨live,_,_,run⟩ => ⟨live,_,_,execution_iff.mp run⟩,
   fun ⟨live,_,_,ok⟩ => ⟨live,_,_,execution_iff.mpr ok⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith KeyAbrupt.lexAll strict effective ts ∧
    KeyAbrupt.parse ts = some p ∧ Success p

theorem pass_iff {strict effective} :
    Pass strict effective ↔ KeyAbrupt.Pass strict effective := by
  constructor
  · rintro ⟨_,_,lex,parsed,ok⟩
    exact ⟨_,_,lex,parsed,success_iff.mp ok⟩
  · rintro ⟨_,_,lex,parsed,ok⟩
    exact ⟨_,_,lex,parsed,success_iff.mpr ok⟩

end JsProof.Test262.Classes.KeyAbruptFlow
