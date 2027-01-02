import FlowAggregateIterRunner

/-!
For a counter yielding n elements, exactly n successful value reads
and one terminal step are required. Insufficient iterator budget blocks
every completion. Once sufficient, the full outcome and subsequent
missing-argument probe are independent of the budget.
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

open AggregateIter (counter counterOps Counted active expanded logged events)

def OutcomeAt (n : Nat) (c : Objects.Completion V) (t : Store) :=
  c = .normal (.object firstId) ∧ Counted n t

theorem counter_eq (n fuel : Nat) :
    effect (run (.counter (n+1)) fuel) (initial (.counter (n+1))) =
      (Spread.expand (counterOps (n+1)) (counter (n+1)) fuel).bind
        (AggregateIter.finish arrayRoot firstId) := by
  rw [run_eq,AggregateIter.run,ErrorSequence.allocated (AggregateIter.lookup _)]
  rfl

theorem completed {r : Receipt Memory}
    (hit : Spread.expand (counterOps (n+1)) (counter (n+1)) fuel = some r) :
    r.items.length = n ∧ n < fuel := by
  obtain ⟨u,drained,_⟩ := expanded n
  have same := (Spread.expand_sound hit).deterministic drained
  have size : r.items.length = n := by rw [same]; exact List.length_replicate
  rw [Spread.expand,(AggregateIter.acquire _).1] at hit
  have enough := (Spread.collect_iff.mp hit).2
  exact ⟨size,size ▸ enough⟩

theorem budget_iff (small : n ≤ Objects.Arrays.maxLength) :
    Trace (run (.counter (n+1)) fuel) (initial (.counter (n+1))) c t ↔
      n < fuel ∧ OutcomeAt n c t := by
  rw [Trace,trace_iff,counter_eq]
  constructor
  · intro done
    obtain ⟨r,ran,last⟩ := Objects.Assign.bind_some_iff.mp done
    obtain ⟨_,witness⟩ := AggregateIter.counted_all n small
    have actual := run_iff.mpr witness.executed
    rw [Trace,trace_iff,counter_eq] at actual
    obtain ⟨other,seen,finished⟩ := Objects.Assign.bind_some_iff.mp actual
    cases (Spread.expand_sound ran).deterministic (Spread.expand_sound seen)
    cases Option.some.inj (last.symm.trans finished)
    exact ⟨(completed ran).2,rfl,witness⟩
  · rintro ⟨enough,rfl,ok⟩
    have actual := run_iff.mpr ok.executed
    rw [Trace,trace_iff,counter_eq] at actual
    obtain ⟨r,ran,last⟩ := Objects.Assign.bind_some_iff.mp actual
    exact Objects.Assign.bind_some_iff.mpr ⟨r,Spread.expand_mono ran enough,last⟩

theorem exact_budget (small : n ≤ Objects.Arrays.maxLength) :
    (∃ exit t, Trace (run (.counter (n+1)) fuel) (initial (.counter (n+1))) exit t) ↔
      n < fuel := by
  constructor
  · rintro ⟨_,_,path⟩; exact ((budget_iff small).mp path).1
  · intro enough
    obtain ⟨t,witness⟩ := AggregateIter.counted_all n small
    exact ⟨_,t,(budget_iff small).mpr ⟨enough,rfl,witness⟩⟩

theorem counter_steps (small : n ≤ Objects.Arrays.maxLength)
    (path : Trace (run (.counter (n+1)) fuel) (initial (.counter (n+1))) c t) :
    t.extra.calls = .iterator :: events n ∧ t.extra.count = n+1 ∧
    t.extra.values = logged 0 n ∧ t.extra.unsupported = false ∧
    Absent (.counter (n+1)) t ∧
    ∃ w, Trace (Flow.Iteration.spread (counterOps (n+1)) fuel) (counter (n+1))
      (.exhausted,List.replicate n .undef) w ∧
      Trace (publish arrayRoot firstId (List.replicate n .undef)) w c t := by
  obtain ⟨_,_,witness⟩ := (budget_iff small).mp path
  refine ⟨witness.calls,witness.count,witness.entries,witness.supported,
    absent_iff.mpr witness.absent,?_⟩
  rw [Trace,trace_iff,counter_eq] at path
  obtain ⟨r,expandedRun,last⟩ := Objects.Assign.bind_some_iff.mp path
  obtain ⟨w,drained,_⟩ := expanded n
  cases (Spread.expand_sound expandedRun).deterministic drained
  exact ⟨w,Flow.Iteration.execution_iff.mpr expandedRun,trace_iff.mpr
    ((publish_eq ..).trans last)⟩

end JsProof.Test262.AggregateIterComposition
