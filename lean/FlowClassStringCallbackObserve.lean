import FlowClassStringReplaceProtocol
import FlowClassStringSplitLookup
import Test262StringCallback

/-! The post-call result determines whether the assertion reads an error
    constructor. The ordinary getter uses the thrown object as receiver. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCallback.CallFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World State)
open StringScripts.StringFlow (Code V OutcomeCode fire fires)
open Values (Text)
open PrimitiveHome (key)

def observeResult : Objects.Completion Text → Expected → Code Unit
  | .normal s,.text goal => expectTrue (decide (s = goal))
  | .typeError,.typeError => .done ()
  | .throwValue (.object i),.harness =>
    (StringScripts.StringFlow.get i (key "constructor")).bind fun value =>
      expectTrue (decide (value = .normal (.object 5)))
  | _,_ => .blocked "unexpected replacement result"

theorem observes_iff {out e} : observe out e = true ↔ Observed out e := by
  refine ⟨observed,?_⟩
  intro hit
  cases hit with
  | normal yes => unfold observe;rw [yes];exact decide_eq_true rfl
  | error yes => unfold observe;rw [yes]
  | harness yes read =>
    unfold observe;rw [yes]
    dsimp only
    rw [StringScripts.lookup_iff.mpr read]
    rfl

theorem observe_iff {out : Trace} {e t} :
    Runs machine (observeResult out.result e) out.heap () t ↔ Observed out e ∧ t = out.heap := by
  constructor
  · intro got
    cases done : out.result with
    | normal s =>
      rw [done] at got
      cases e with
      | text =>
        obtain ⟨eq,rfl⟩ := (Confirms.test ..).run.mp got
        exact ⟨.normal (done.trans (congrArg _ (of_decide_eq_true eq))),rfl⟩
      | _ => cases got
    | typeError =>
      rw [done] at got
      cases e <;> cases got
      exact ⟨.error done,rfl⟩
    | throwValue v =>
      rw [done] at got
      cases e with
      | text | typeError => cases v <;> cases got
      | harness =>
        cases v with
        | primitive | symbol => cases got
        | object =>
          obtain ⟨_,u,first,last⟩ := Runs.bind_iff.mp got
          obtain ⟨eq,close⟩ := (Confirms.test ..).run.mp last
          subst u
          rw [of_decide_eq_true eq,Flow.Linear.runs_iff,StringScripts.StringFlow.get_effect] at first
          have hit := StringScripts.lookup_iff.mp first
          have stable : t = out.heap := by
            obtain ⟨_,_,prop⟩ := hit
            generalize Option.map _ _ = d at prop
            cases prop <;> rfl
          subst t;exact ⟨.harness done hit,rfl⟩
  rintro ⟨hit,eq⟩;subst t
  cases hit with
  | normal yes =>
    rw [yes];exact (Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩
  | error yes => rw [yes];exact .done
  | harness yes read =>
    rw [yes]
    exact .bind (Flow.Linear.runs_iff.mpr ((StringScripts.StringFlow.get_effect ..).trans
      (StringScripts.lookup_iff.mpr read))) ((Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩)

end JsProof.Test262.StringCallback.CallFlow
