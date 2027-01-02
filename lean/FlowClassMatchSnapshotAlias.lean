import FlowClassMatchSnapshotApply

/-! An intermediate boundary only. This synthetic aliased result is not asserted to be produced by a script. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpMatchSnapshot.SnapshotFlow
open Objects
open Values (Text Datum)
open Flow (Runs)
open Flow.Linear (machine effect sequence isolate expectTrue Confirms)
open RegExpContext.ContextFlow (Plan heapCell allocate_effect)
open RegExpMatch (Site Literal regular literalId)
open RegExpMatch.SpeciesFlow (Handler Handles startWith start_with register register_effect
  record record_result set_effect snapshot SetsUp Returned returned_iff)
open RegExpMatchAll (Matcher)
open StringScripts (World)
open StringScripts.StringFlow (Code V allocate tick tick_effect)
open RegExpExec (lastKey)
open RegExpMatchReject (put)
variable {p : Program} {x : Literal} {b : Body} {h t : World} {d : Datum}
  {a : Action} {q : RegExpMatchAll.Result}

def sameNode : RegExpMatchAll.Result := ⟨1,⟨literalId,some [],some []⟩,[],[],0⟩

def steady : World := ⟨List.replicate (literalId + 1) StringFlags.literal,{}⟩

theorem unchanged_alias :
    Runs machine (review false sameNode (.cached .undef (.number .posZero))) steady () steady ∧
    ¬ ∃ t, Runs machine (review true sameNode (.cached .undef (.number .posZero))) steady () t := by
  constructor
  · apply reviewed.mpr
    have c := committed (h := steady) (i := literalId) (k := lastKey)
      (v := .primitive (.number .posZero)) (t := steady) rfl
    exact .reset ⟨Objects.set_iff.mpr rfl,Objects.get_iff.mpr (c.read_back StringScripts.getter _ 2),
      rfl,rfl,fun _ _ => rfl⟩
  rintro ⟨_,seen⟩
  have eq := reviewed_exact.mp seen
  cases eq

end JsProof.Test262.RegExpMatchSnapshot.SnapshotFlow
