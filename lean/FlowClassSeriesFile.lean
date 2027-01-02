import FlowClassSeriesResult

/-! The evaluator, the relational certificate and the VM agree for arbitrary series programs. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpSeries.SeriesFlow
open Objects
open RegExpProtocol.ProtocolFlow (matcher matcher_models observe_iff)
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

theorem checked_iff : check p = true ↔ Complete p := by
  refine ⟨fun ok => complete_iff.mpr (verified ok),?_⟩
  rintro ⟨t,run⟩
  obtain ⟨c,h,ready,⟨found,out,step,observed⟩,seen⟩ := trace_iff.mp run
  delta check
  rw [setup_iff.mpr ready]
  dsimp only
  rw [resolves.mpr found,Bool.true_and,RegExpSubstitution.applied_iff.mpr step]
  dsimp only
  rw [RegExpProtocol.ProtocolFlow.inspected observed]
  exact seen_iff.mpr seen

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpSeries.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpSeries.SeriesFlow
