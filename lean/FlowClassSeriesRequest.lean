import FlowClassSeriesEngine
import FlowClassRegExpSplitApply

/-! Check protocol lookup before the symbolic replace request. Observe its actual completion and resulting heap. -/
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

def attempt (c : Context) (probe : RegExpResult.Probe) : Code Unit :=
  (RegExpMatch.AccessFlow.path (path c)).bind fun _ =>
    (replace c probe).bind (RegExpProtocol.ProtocolFlow.observe probe.expected)

def Request (c : Context) (probe : RegExpResult.Probe) (h t : World) :=
  RegExpMatch.Resolved h (path c) ∧
    ∃ out, RegExpSubstitution.Applied (ops c) h (.object c.rx)
      (RegExpResult.text probe.subject) (RegExpResult.text probe.template) out ∧
      RegExpProtocol.Observed probe.expected out t

theorem attempt_iff {probe} : Runs machine (attempt c probe) h () t ↔ Request c probe h t := by
  rw [attempt,Runs.bind_iff]
  constructor
  · rintro ⟨_,u,resolved,rest⟩
    obtain ⟨found,rfl⟩ := (path_effect _ _).run.mp resolved
    obtain ⟨_,_,replaced,seen⟩ := Runs.bind_iff.mp rest
    exact ⟨resolves.mp found,_,replace_iff.mp replaced,observe_iff.mp seen⟩
  rintro ⟨found,⟨result,u⟩,replaced,seen⟩
  exact ⟨_,_,(path_effect _ _).run.mpr ⟨resolves.mpr found,rfl⟩,
    Runs.bind_iff.mpr ⟨result,u,replace_iff.mpr replaced,observe_iff.mpr seen⟩⟩

end JsProof.Test262.RegExpSeries.SeriesFlow
