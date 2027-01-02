import FlowClassRegExpAttributeCompare
import FlowClassRegExpResultSetup

/-! Install a fresh conversion object through ordinary Set. Its method and
    all changes to the captured environment remain available to later reads. -/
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

def installPlan (ref : String) (b : Body) : ScriptCode Unit :=
  .read fun x => fetch (Base.id top x.heap (.named ref)) fun i =>
    (construct (source b)).bind fun v => heap.embed (assign i RegExpExec.lastKey v)

theorem install_iff {ref b x y} : Runs machine (installPlan ref b) x () y ↔ Installed x ref b y := by
  rw [installPlan,Runs.read_iff,fetch_iff]
  constructor
  · rintro ⟨i,found,rest⟩
    obtain ⟨v,u,built,next⟩ := Runs.bind_iff.mp rest
    obtain ⟨t,written,rfl⟩ := heap.frame.mp next
    exact ⟨i,v,u,found,construct_iff.mp built,RegExpResult.ResultFlow.assign_iff.mp written,rfl⟩
  rintro ⟨i,v,u,found,built,written,eq⟩
  exact ⟨i,found,.bind (construct_iff.mpr built)
    (heap.frame.mpr ⟨_,RegExpResult.ResultFlow.assign_iff.mpr written,eq.symm⟩)⟩

end JsProof.Test262.RegExpAttributes.AttributeFlow
