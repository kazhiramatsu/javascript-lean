import FlowClassRegExpAttributeInstall

/-! Statements share the same lexical frame, heap and registry. Methods
    invoked by standard statements resolve against the current frame. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpAttributes.AttributeFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect machine fetch sequence Confirms expectTrue)
open StringScripts (World proto)
open StringScripts.StringFlow (Code V allocate)
open RegExpClosures (Frame Base Body Request top localVar write read_back)
open RegExpClosures.ClosureFlow (ScriptCode heap function function_effect construct construct_iff
  value value_effect fetch_iff)
open RegExpMatch.AccessFlow (path path_effect resolves assign)
open PrimitiveHome (key)
open Values (Text)

def row : Statement → ScriptCode Unit
  | .standard s => RegExpClosures.ClosureFlow.row label RegExpNamed.NamedFlow.request s
  | .define ref k a => definePlan ref k a
  | .typeOf ref expected => presentPlan ref expected
  | .same r ref => comparePlan r ref
  | .symbol ref => symbolPlan ref
  | .cursor ref b => installPlan ref b

theorem row_iff {s x t} : Runs machine (row s) x () t ↔ Step x s t := by
  constructor
  · intro ran
    cases s with
    | standard =>
      exact .standard ((RegExpClosures.ClosureFlow.row_iff RegExpNamed.NamedFlow.implemented).mp ran)
    | define => exact .define (define_iff.mp ran)
    | typeOf =>
      obtain ⟨ok,rfl⟩ := present_plan_iff.mp ran
      exact .typeOf ok
    | same => exact .same (compared_iff.mp ran)
    | symbol =>
      obtain ⟨⟨_,found⟩,path,value,eq⟩ := symbol_iff.mp ran
      exact .symbol found path value eq
    | cursor => exact .cursor (install_iff.mp ran)
  intro step
  cases step with
  | standard ok => exact (RegExpClosures.ClosureFlow.row_iff RegExpNamed.NamedFlow.implemented).mpr ok
  | define ok => exact define_iff.mpr ok
  | typeOf ok => exact present_plan_iff.mpr ⟨ok,rfl⟩
  | same ok => exact compared_iff.mpr ok
  | symbol found path value eq => exact symbol_iff.mpr ⟨⟨_,found⟩,path,value,eq⟩
  | cursor ok => exact install_iff.mpr ok

end JsProof.Test262.RegExpAttributes.AttributeFlow
