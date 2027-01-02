import FlowClassSeriesDispatch

/-! Collect all exec results before performing substitution with the same driver. -/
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

open Flow.PatternProtocol (Methods Models)

def engine (c : Context) : Methods State Empty Empty :=
  let lib := matcher (some c.source) c.methods
  {lib with
    conversion.callable := fun h v => decide (v = .object c.fn) || lib.conversion.callable h v
    conversion.call := dispatch c}

theorem models (c : Context) : Models machine (engine c) (ops c).exec := by
  have lib := matcher_models (some c.source) c.methods
  refine ⟨⟨lib.conversion.get,?_,dispatch_iff c⟩,lib.getter,lib.builtin⟩
  intro h v
  dsimp only [engine,ops,base]
  rw [lib.conversion.callable]

def replace (c : Context) (p : RegExpResult.Probe) : OutcomeCode V :=
  Flow.ReplacementSchedule.replace (engine c) fire (ops c)
    RegExpReplace.unboxed RegExpSubstitution.budget
    (.object c.rx) (RegExpResult.text p.subject) (RegExpResult.text p.template)

theorem replace_iff {probe out} : Runs machine (replace c probe) h out t ↔
    RegExpSubstitution.Applied (ops c) h (.object c.rx)
      (RegExpResult.text probe.subject) (RegExpResult.text probe.template) (out,t) :=
  Flow.ReplacementSchedule.executed (lib := ops c) (models c) fires

end JsProof.Test262.RegExpSeries.SeriesFlow
