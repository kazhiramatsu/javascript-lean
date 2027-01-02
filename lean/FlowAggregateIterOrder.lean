import FlowAggregateIterRunner

/-!
The converter appends the first entry before iterator acquisition. The next
method supplies the third entry and terminates without producing a value.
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

open AggregateIter (sender started withMessage withIterator orderedOps stream concluded)

def Ordered (act : Actions) (n : Nat) :=
  Objects.Strings.allowed act.string = true ∧
  ∃ t, Trace (run (.order act) 1) (initial (.order act)) (.normal (.object firstId)) t ∧
    t.extra.values.length = n ∧ t.extra.values = AggregateIter.logged 0 t.extra.values.length

theorem order_iff : Ordered act n ↔ AggregateIter.Ordered act n := by
  constructor
  · rintro ⟨good,t,path,len,entries⟩
    obtain ⟨_,state⟩ := AggregateIter.order act good
    cases (unique path (run_iff.mpr state.done)).2
    exact ⟨_,state,len,entries⟩
  · rintro ⟨t,state,len,entries⟩
    exact ⟨state.good,t,run_iff.mpr state.done,len,entries⟩

theorem order_steps (good : Objects.Strings.allowed act.string = true) :
    Trace (ErrorAbruptComposition.initMessage (ops (.order act)) firstId (.object sender))
      (started (.order act)) (.normal ()) (withMessage act) ∧
    Trace (Flow.Iteration.opening (orderedOps act))
      (withMessage act) (.ok stream) (withIterator act) ∧
    Trace (Flow.Iteration.nextValue (orderedOps act) stream)
      (withIterator act) (.error .exhausted) (concluded act) ∧
    (withMessage act).extra.values = [act.first] ∧
    (withIterator act).extra.values = [act.first,act.second] ∧
    (concluded act).extra.values = [act.first,act.second,act.third] := by
  obtain ⟨msg,first⟩ := AggregateIter.first_action act good
  obtain ⟨start,second,stop,last⟩ := AggregateIter.following act
  refine ⟨?_,?_,?_,first,second,last⟩
  · rw [Trace,trace_iff,ErrorAbruptComposition.init_eq]; exact msg
  · rw [Trace,trace_iff,Flow.Iteration.opening_effect,start]; rfl
  · rw [Trace,trace_iff,Flow.Iteration.next_effect,stop]; rfl

end JsProof.Test262.AggregateIterComposition
