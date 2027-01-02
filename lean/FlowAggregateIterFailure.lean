import FlowAggregateIterRunner

/-!
Every throwing check starts with its own scenario heap. The harness
label links each body to its original index. Splitting a series passes
the updated label index to the next series. Unsupported callbacks cannot
serve as observed exceptions.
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
open AggregateIter (Mode Memory Scenario initial firstId arrayRoot ctor ops dispatch
  hooks root symbol Store Actions Check Failure Reading)
open GlobalVisibility (varKey)
open ErrorSequenceComposition (invoke invoke_eq)
variable {h t : Store} {i j n fuel : Nat} {v : V} {c : Objects.Completion V}
  {act : Actions} {sc : Scenario} {f : Failure} {e : Bool} {xs ys : List Check}

def Recorded (f : Failure) (user : Bool) :=
  Trace (run (.failure f) 1) (initial (.failure f)) f.reason.completion f.heap ∧
  f.heap.extra.unsupported = false ∧ f.heap.extra.calls = f.events ∧
  f.heap.node firstId = some (ErrorRender.make AggregateIter.proto none) ∧
  if user then
    ∃ i, f.reason = .thrown (.object i) ∧ f.start.node i = none ∧
      Trace (AnnexIteration.read (dispatch (.failure f)) i (varKey "constructor") (.object i) 2)
        f.heap (.normal (.object ErrorAbrupt.testCtor)) f.heap
  else f.reason = .typeError

theorem recorded_iff : Recorded f e ↔ AggregateIter.Recorded f e := by
  refine and_congr run_iff (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_)))
  cases e with
  | false => exact Iff.rfl
  | true =>
    exact exists_congr fun _ => and_congr Iff.rfl (and_congr Iff.rfl AnnexIteration.read_iff)

theorem failure_phase (f : Failure) :
    Trace (Flow.Iteration.spread f.steps 1) f.start (.abrupt f.phase (some f.reason),[]) f.heap ∧
    Trace (consume (hooks (.failure f)) root symbol arrayRoot 1 firstId)
      f.start f.reason.completion f.heap := by
  obtain ⟨expanded,failed,empty⟩ := f.executed
  have path := Flow.Iteration.execution_iff.mpr expanded
  refine ⟨?_,abrupt path failed arrayRoot firstId⟩
  rw [← failed,← empty]
  exact path

inductive Series : List Check → Nat → Prop where
  | done {i : Nat} : Series [] i
  | next {i : Nat} {xs : List Check} {x : Check} : x.label = AggregateIter.id i → Recorded x.code x.user →
      Series xs (i+1) → Series (x::xs) i

theorem series_iff : Series xs i ↔ AggregateIter.Series xs i := by
  constructor
  · intro seq
    induction seq with
    | done => exact .done
    | next label observed _ ih => exact .next label (recorded_iff.mp observed) ih
  · intro seq
    induction seq with
    | done => exact .done
    | next label observed _ ih => exact .next label (recorded_iff.mpr observed) ih

theorem append : Series (xs ++ ys) i ↔ Series xs i ∧ Series ys (i+xs.length) := by
  induction xs generalizing i with
  | nil => exact ⟨fun seq => ⟨.done,seq⟩,And.right⟩
  | cons x xs ih =>
    rw [List.cons_append,List.length_cons,Nat.add_succ,← Nat.succ_add]
    constructor
    · intro seq
      cases seq with
      | next label check more =>
        have pair := ih.mp more
        exact ⟨.next label check pair.1,pair.2⟩
    · rintro ⟨first,second⟩
      cases first with
      | next label check more => exact .next label check (ih.mpr ⟨more,second⟩)

end JsProof.Test262.AggregateIterComposition
