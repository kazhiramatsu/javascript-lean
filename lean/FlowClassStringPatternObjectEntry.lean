import FlowClassStringPatternMethods
import FlowClassStringPatternReplaceStart
import FlowClassStringPatternCall

/-! A constructed argument is ready before the subject exists. An
    ordinary object stores its methods now and defers their invocation.
    Boxing the receiver happens on the heap produced by either branch. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPatternObject.ObjectFlow
open Objects
open Flow.Linear (machine effect sequence fetch insist expectTrue Confirms)
open Flow.NormalResult (require require_iff)
open StringScripts (State World operations)
open StringScripts.StringFlow (V Code OutcomeCode basic basic_effect)
open RegExpMatch.AccessFlow (path path_effect resolves check_effect checked)
open StringPattern (Method initial)
open StringPattern.PatternFlow (convert convert_iff select selected_iff invokePlan invoked_iff)
open StringPatternBuild.BuildFlow (construct construct_iff)
open StringPatternMethods (Methods)
open Values (Text)

open StringPatternMethods.MethodFlow (setup setup_iff)
open StringPatternReplace.ReplaceFlow (build build_iff)

def init : Argument → Code Stored
  | .ordinary m => (setup m).bind fun _ => .done (.ordinary m)
  | .constructed s => (build (.constructed s)).bind fun r => .done (.constructed r)

theorem init_iff {x a h} : Flow.Runs machine (init x) initial a h ↔ Installed x a h := by
  constructor
  · intro run
    cases x with
    | ordinary =>
      obtain ⟨_,_,seen,done⟩ := Flow.Runs.bind_iff.mp run
      cases done
      rw [setup_iff.mp seen]
      exact .ordinary
    | constructed =>
      obtain ⟨_,_,seen,done⟩ := Flow.Runs.bind_iff.mp run
      cases done
      cases build_iff.mp seen with
      | constructed found made => exact .constructed found made
  intro made
  cases made with
  | ordinary => exact .bind (setup_iff.mpr rfl) .done
  | constructed found made => exact .bind (build_iff.mpr (.constructed found made)) .done

def receiver (s : Text) : Bool → Code V
  | false => .done (.primitive (.text s))
  | true => (path StringPattern.constructor).bind fun _ =>
      (convert (.primitive (.text s))).bind fun q => basic (.boxed (.datum (.text q)))

theorem receiver_iff {s h boxed v t} :
    Flow.Runs machine (receiver s boxed) h v t ↔ Received s h boxed v t := by
  constructor
  · intro run
    cases boxed with
    | false => cases run; exact .literal
    | true =>
      obtain ⟨_,_,head,rest⟩ := Flow.Runs.bind_iff.mp run
      obtain ⟨seen,rfl⟩ := (path_effect ..).run.mp head
      obtain ⟨_,_,sum,made⟩ := Flow.Runs.bind_iff.mp rest
      rw [Flow.Linear.runs_iff,basic_effect] at made
      exact .boxed (resolves.mp seen) (convert_iff.mp sum) made
  intro got
  cases got with
  | literal => exact .done
  | boxed seen sum made =>
    exact .bind ((path_effect ..).run.mpr ⟨resolves.mpr seen,rfl⟩)
      (.bind (convert_iff.mpr sum) (Flow.Linear.runs_iff.mpr ((basic_effect ..).trans made)))

end JsProof.Test262.StringPatternObject.ObjectFlow
