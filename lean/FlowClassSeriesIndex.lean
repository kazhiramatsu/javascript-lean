import FlowClassRegExpResultCall
import Test262RegExpSeries

/-! The optional conversion object is built first, retaining its string-method registry. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpSeries.SeriesFlow
open Objects
open Values (Text Datum)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World State proto)
open StringScripts.StringFlow (Code V OutcomeCode fire fires allocate)
open RegExpClosures (localVar write read_back)
open RegExpResult (Frame start closure)
open RegExpResult.ResultFlow (Build boot heap env field field_effect object object_effect object_iff
  create_iff assign_iff load_effect)
open RegExpArray.ArrayFlow (create create_effect)
open RegExpIterator (functionPrototype)
open StringCast.CastFlow (loadPlan loadPlan_iff)
open RegExpMatch.AccessFlow (path_effect resolves assign assign_effect assigned)
open StringMatchIterator (builtinExec)
open RegExpExec (lastKey execKey)
variable {h t : World} {c : Context} {p : Program} {plan : Plan}
  {name : String} {pat : RegExpSyntax.Literal} {rule : Rule} {r : Frame}

def makeIndex : Option StringCast.Fields → Build (Option ObjectId)
  | none => .done none
  | some fs =>
    (env.embed (loadPlan (.object fs))).bind fun
    | .object i => .done (some i)
    | _ => .blocked "expected index object"

theorem index_effect (fs h) : effect (makeIndex fs) (start h) = index h fs := by
  cases fs with
  | none => rfl
  | some xs =>
    rw [makeIndex,sequence,Flow.Linear.Cell.embedded,index]
    dsimp only [env,start]
    rw [load_effect]
    rcases StringCast.load ⟨h,[]⟩ (.object xs) with _ | ⟨(_|_|_),u⟩ <;> rfl

theorem index_iff {fs idx} : index h fs = some (idx,r) ↔ Indexed h fs idx r := by
  refine ⟨indexed,?_⟩
  intro ready
  cases ready with
  | none => rfl
  | some known =>
    have hit := Flow.Linear.runs_iff.mp (loadPlan_iff.mpr known)
    rw [load_effect] at hit
    rw [index,hit]
    rfl

end JsProof.Test262.RegExpSeries.SeriesFlow
