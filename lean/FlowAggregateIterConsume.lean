import FlowClassSpreadCollect
import FlowErrorSequencePhases
import Test262AggregateIterList

/-!
The spread machine captures the iterator once and threads its heap
through next, done and value. Publication follows exhaustion only.
An abrupt read returns its exception without IteratorClose. Missing
semantics and a spent iteration budget block the current continuation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AggregateIterComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Heap ObjectId Key)
open Values (Text)
open ErrorTextComposition (Operation)
open Objects.Assignment.Closing (Hooks)
open Objects.Keyed.Constructor (Reason)
open AggregateIter (V Receipt)
variable {S : Type} {h t : Heap S} {i j proto self key fuel : Nat} {v : V}
  {items : List V} {c : Objects.Completion V} {ops : Hooks S} {r : Receipt S}

open Flow.OrdinaryAccess (fresh)
open Flow.ObjectEffect (next)
open ErrorCauseComposition (define next_eq define_eq)
open AggregateIter (errorsKey)

def publish (proto i : ObjectId) (items : List V) : Operation S V :=
  fetch (Objects.Arrays.literal (some proto) (items.map some)) fun arr =>
    (fresh arr).bind fun id =>
    next (define i errorsKey (.object id)) fun _ => .done (.normal (.object i))

theorem publish_eq (proto i : ObjectId) (items : List V) (w : Heap S) :
    effect (publish proto i items) w = AggregateIter.publish proto i w items := by
  rw [publish,AggregateIter.publish]
  apply lookup_eq
  intro arr
  rw [sequence,fresh,effect,effect,effect]
  exact next_eq (define_eq ..) (fun _ _ => rfl)

theorem publish_iff :
    Trace (publish proto i items) h c t ↔ AggregateIter.Published proto i h items (c,t) := by
  rw [Trace,trace_iff,publish_eq,AggregateIter.publish_iff]

def finish (proto i : ObjectId) (batch : Spread.End (Option Reason) × List V) :
    Operation S V :=
  match batch.1 with
  | .exhausted => publish proto i batch.2
  | .abrupt _ none => .blocked "unsupported iterator observation"
  | .abrupt _ (some e) => .done e.completion

theorem finish_eq (proto i : ObjectId) (r : Receipt S) :
    effect (finish proto i (r.exit,r.items)) r.state = AggregateIter.finish proto i r := by
  rw [finish,AggregateIter.finish]
  dsimp only
  cases r.exit with
  | exhausted => exact publish_eq ..
  | abrupt _ e => cases e <;> rfl

def consume (ops : Hooks S) (self key proto fuel : Nat) : ErrorSequenceComposition.Tail S :=
  fun id => (Flow.Iteration.spread (Objects.Iteration.operations ops true self key) fuel).bind
    (finish proto id)

theorem models (ops : Hooks S) (self key proto fuel : Nat) :
    ErrorSequenceComposition.Implements (consume ops self key proto fuel)
      (AggregateIter.consume ops self key proto fuel) := by
  intro id w
  rw [consume,sequence,Flow.Iteration.spread_effect,AggregateIter.consume]
  cases Spread.expand (Objects.Iteration.operations ops true self key) w fuel with
  | none => rfl
  | some out => exact finish_eq proto id out

theorem consume_iff :
    (∃ n, Trace (consume ops self key proto n i) h c t) ↔
      AggregateIter.Consumed ops self key proto i h (c,t) := by
  rw [← AggregateIter.consume_iff]
  refine exists_congr fun n => ?_
  rw [Trace,trace_iff,models ops self key proto n i h]

theorem abrupt {phase : Spread.Access} {e : Reason}
    (ran : Flow.Iteration.Execution (Objects.Iteration.operations ops true self key) h fuel r)
    (stop : r.exit = .abrupt phase (some e)) (proto i : ObjectId) :
    Trace (consume ops self key proto fuel i) h e.completion r.state := by
  rw [Trace,trace_iff,models ops self key proto fuel i h,AggregateIter.consume,
    Flow.Iteration.execution_iff.mp ran]
  change AggregateIter.finish proto i r = _
  rw [AggregateIter.finish,stop]

theorem continues {more : Nat}
    (done : Trace (consume ops self key proto fuel i) h c t) (enough : fuel ≤ more) :
    Trace (consume ops self key proto more i) h c t := by
  rw [Trace,trace_iff,models ops self key proto fuel i h,AggregateIter.consume] at done
  obtain ⟨r,hit,last⟩ := Objects.Assign.bind_some_iff.mp done
  rw [Trace,trace_iff,models ops self key proto more i h,AggregateIter.consume]
  exact Objects.Assign.bind_some_iff.mpr ⟨r,Spread.expand_mono hit enough,last⟩

end JsProof.Test262.AggregateIterComposition
