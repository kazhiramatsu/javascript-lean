import FlowClassStringPatternBuild
import FlowClassStringPatternPerform
import Test262StringPatternTemplateCall

/-! An existing literal is allocated directly. A constructor first
    resolves the binding and then allocates before conversion. The
    replacement method receives the original string primitive. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPatternReplace.ReplaceFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist expectTrue Confirms)
open Flow.NormalResult (require require_iff)
open StringScripts (State World operations)
open StringScripts.StringFlow (V Code OutcomeCode fire fires)
open RegExpProtocol (Instance)
open RegExpMatch.AccessFlow (check_effect checked path path_effect resolves)
open Values (Text)

open StringPattern.PatternFlow (allocate allocate_iff)
open StringPatternBuild.BuildFlow (construct construct_iff)

def build : Source → Code Instance
  | .literal pat => allocate pat
  | .constructed s => (path StringPatternObject.ctor).bind fun _ =>
    require (construct StringScripts.StringFlow.methods operations (text s))

theorem build_iff {src h r t} : Runs machine (build src) h r t ↔ Prepared h src r t := by
  constructor
  · intro ran
    cases src with
    | literal p => exact .literal (allocate_iff.mp ran)
    | constructed s =>
      obtain ⟨_,_,found,rest⟩ := Runs.bind_iff.mp ran
      obtain ⟨hit,rfl⟩ := (path_effect ..).run.mp found
      exact .constructed (resolves.mp hit)
        ((construct_iff (ops := operations) StringScripts.StringFlow.models).mp (require_iff.mp rest))
  intro made
  cases made with
  | literal step => exact allocate_iff.mpr step
  | constructed hit built =>
    exact .bind ((path_effect ..).run.mpr ⟨resolves.mpr hit,rfl⟩)
      (require_iff.mpr ((construct_iff (ops := operations) StringScripts.StringFlow.models).mpr built))

def getMethod (s : Text) : Code Unit :=
  (Flow.OrdinaryAccess.get fire StringPattern.stringProto (PrimitiveHome.key "replace")
    (text s) 3).bind fun out =>
      expectTrue (decide (out = .normal (.object StringPatternBorrow.replaceId)))

theorem getMethod_iff {s h t} : Runs machine (getMethod s) h () t ↔ Located s h t := by
  rw [getMethod,Runs.bind_iff,Located,Objects.get_iff,← Flow.OrdinaryAccess.get_iff fires]
  constructor
  · rintro ⟨v,u,read,last⟩
    obtain ⟨found,rfl⟩ := (Confirms.test ..).run.mp last
    rw [of_decide_eq_true found] at read
    exact read
  intro read
  exact ⟨_,_,read,(Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩⟩

end JsProof.Test262.StringPatternReplace.ReplaceFlow
