import FlowClassStringOrderCall
import FlowClassStringSplitRead
import FlowClassStringAssert

/-! On success, re-read all the fields by index after the allocation.
    A caught harness error uses the common constructor lookup. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringSplitOrder.OrderFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State proto)
open StringScripts.StringFlow (V Code OutcomeCode allocate)
open PrimitiveHome (key)
open Values (Text Datum)

open StringSplit.SplitFlow (produce produce_effect create_iff sample sampled)
open StringScripts.StringFlow (harness assert_effect observed_iff)

def inspect : Result → Expected → Code Unit
  | .normal xs,.fields ys => (produce xs).bind fun i =>
      (sample i).bind fun fields => expectTrue (decide (fields = ys))
  | .throwValue (.primitive (.text s)),.caught other => expectTrue (decide (s = other))
  | .throwValue (.object i),.error => harness i
  | _,_ => .blocked "unexpected split completion"

theorem sample_effect {h xs i u} (created : StringSplit.Created h xs i u) (ys : List Text) :
    Confirms u ((sample i).bind fun fields => expectTrue (decide (fields = ys)))
      (decide (xs = ys)) := by
  obtain ⟨o,node,dense⟩ := StringSplit.unchanged created
  rw [Confirms,sequence,sampled node dense]
  exact Confirms.test _ _

theorem harness_iff {h i t} :
    Runs machine (harness i) h () t ↔
      (∃ v, Get StringScripts.getter h i (key "constructor") (.object i) 3
        (.normal (.object 5),v)) ∧ t = h := by
  let out : Strings.Trace State := ⟨.throwValue (.object i),h,[]⟩
  rw [(show Runs machine (harness i) h () t ↔
    StringScripts.Expected.test out .harness = true ∧ t = h from
      (assert_effect out .harness).run),observed_iff]
  apply and_congr_left
  intro _
  constructor
  · intro seen
    cases seen with
    | harness same found =>
      change Objects.Completion.throwValue (A := Datum) (.object i) = _ at same
      cases same
      exact ⟨_,found⟩
  rintro ⟨v,found⟩
  exact .harness rfl found

theorem inspect_iff {h result want} :
    (∃ t, Runs machine (inspect result want) h () t) ↔ Observed h result want := by
  constructor
  · rintro ⟨t,ran⟩
    unfold inspect at ran
    split at ran
    · obtain ⟨i,u,built,rest⟩ := Runs.bind_iff.mp ran
      rw [Flow.Linear.runs_iff,produce_effect,create_iff] at built
      cases of_decide_eq_true (((sample_effect built _).run.mp rest).1)
      exact .normal built
    · cases of_decide_eq_true (((Confirms.test ..).run.mp ran).1)
      exact .caught
    · obtain ⟨⟨v,seen⟩,_⟩ := harness_iff.mp ran
      exact .error seen
    · cases ran
  intro seen
  cases seen with
  | normal built =>
    refine ⟨_,.bind ?_ ((sample_effect built _).run.mpr ⟨decide_eq_true rfl,rfl⟩)⟩
    rw [Flow.Linear.runs_iff,produce_effect,create_iff]
    exact built
  | caught => exact ⟨_,(Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩⟩
  | error found => exact ⟨_,harness_iff.mpr ⟨⟨_,found⟩,rfl⟩⟩

end JsProof.Test262.StringSplitOrder.OrderFlow
