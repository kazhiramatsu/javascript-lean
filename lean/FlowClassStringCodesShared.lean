import FlowClassStringArguments
import FlowClassStringOrderObserve
import Test262StringCodesRun

/-! Static String methods share the global and property lookup, input evaluation and constructor check for a thrown Test262Error. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCodes.CodesFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State proto getter)
open StringScripts.StringFlow (Code V get get_effect harness)
open StringCalls.ArgumentFlow (input input_effect args_effect)
open PrimitiveHome (key)
open Values (Text)

def reference (i : ObjectId) (k : Key) (j : ObjectId) : Code Unit :=
  (get i k).bind fun out => expectTrue (decide (out = .normal (.object j)))

theorem reference_iff {i k j h t} : Runs machine (reference i k j) h () t ↔
    Get getter h i k (.object i) 3 (.normal (.object j),t) := by
  rw [reference,Flow.Linear.joined]
  constructor
  · rintro ⟨out,s,look,test⟩
    obtain ⟨eq,rfl⟩ := (Confirms.test ..).run.mp test
    cases of_decide_eq_true eq
    rw [get_effect] at look
    exact StringScripts.lookup_iff.mp look
  intro read
  exact ⟨_,_,(get_effect i k h).trans (StringScripts.lookup_iff.mpr read),
    (Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩⟩

theorem inputs_iff {xs h vs u} :
    Runs machine (Flow.Events.compile input xs) h vs u ↔ StringCalls.Arguments xs h vs u := by
  constructor
  · intro result
    rw [Flow.Linear.runs_iff,args_effect] at result
    exact StringCalls.evaluated result
  intro all
  induction all with
  | nil => exact .done
  | cons first _ ih =>
    refine Flow.Events.cons.mpr ⟨_,_,_,?_,ih,rfl⟩
    rw [Flow.Linear.runs_iff,input_effect]
    exact first

def inspect : Result → Expected → Code Unit
  | .text s,.text t => expectTrue (decide (s = t))
  | .rangeError,.rangeError | .typeError,.typeError => .done ()
  | .thrown (.object i),.error => harness i
  | _,_ => .blocked "unexpected String result"

theorem inspect_iff {x want h t} :
    Runs machine (inspect x want) h () t ↔ Observed h x want ∧ t = h := by
  constructor
  · intro run
    cases x with
    | text s =>
      cases want with
      | text other =>
        obtain ⟨agree,rfl⟩ := (Confirms.test ..).run.mp run
        cases of_decide_eq_true agree
        exact ⟨.text,rfl⟩
      | _ => cases run
    | rangeError => cases want <;> cases run; exact ⟨.range,rfl⟩
    | typeError => cases want <;> cases run; exact ⟨.invalid,rfl⟩
    | thrown v =>
      cases v with
      | object i =>
        cases want with
        | error =>
          obtain ⟨⟨_,read⟩,same⟩ := StringSplitOrder.OrderFlow.harness_iff.mp run
          exact ⟨.error read,same⟩
        | _ => cases run
      | _ => cases want <;> cases run
  rintro ⟨observed,rfl⟩
  cases observed with
  | text => exact (Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩
  | error found => exact StringSplitOrder.OrderFlow.harness_iff.mpr ⟨⟨_,found⟩,rfl⟩
  | _ => exact .done

end JsProof.Test262.StringCodes.CodesFlow
