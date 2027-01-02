import FlowClassRegExpRejectInstall

/-! Make construction unavailable in this plan. A trace ending in
    TypeError therefore applies to every choice of constructor, including
    ones that return, throw or update unrelated state. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpMatchReject.RejectFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence Confirms expectTrue)
open RegExpMatch (literalId initial operations Construct)
open RegExpMatch.AccessFlow (path path_effect resolves assign_effect)
open SpeciesConstructor (ctorKey)
open StringScripts (World proto)
open StringScripts.StringFlow (V Code fire fires basic basic_effect allocate)
open StringMatchIterator (species)
variable {g : Gate} {p : Program} {x : Probe} {h t u : World} {v : V}

open StringFlags.FlagFlow (supplied supplied_models)

def blocked (_ _ : ObjectId) (_ : Values.Text) : Code (Objects.Completion RegExpMatchAll.Matcher) :=
  .blocked "unexpected attempt to construct a matcher"

def attempt (p : Program) (v : V) :=
  Flow.MatchAllSchedule.run (supplied p.gate.scope blocked) fire p.ops
    (p.gate.target v) (.primitive (.text p.subject))

theorem models (p : Program) :
    Flow.PatternClone.Models machine (supplied p.gate.scope blocked) p.ops :=
  supplied_models (invoke := fun _ _ _ _ => none) (fun _ _ _ => Flow.Effect.Implements.blocked _)

theorem attempt_result {out} :
    Runs machine (attempt p v) h out t ↔
      RegExpMatchAll.run (RegExpMatchAll.early p.ops) h
        (p.gate.target v) (.primitive (.text p.subject)) = some (out,t) :=
  Flow.MatchAllSchedule.run_iff (models p) fires _ _

theorem any_constructor {out} :
    Runs machine (attempt p v) h out t ↔
      ∀ build : Construct, RegExpMatchAll.Applied (operations p.gate.scope none build)
        h (p.gate.target v) (.primitive (.text p.subject)) (out,t) := by
  constructor
  · intro ran build
    exact RegExpMatchAll.run_iff.mp (RegExpMatchAll.independent (attempt_result.mp ran) build)
  intro all
  exact attempt_result.mpr (RegExpMatchAll.run_iff.mpr (all (fun _ _ _ _ => none)))

theorem replace {out} {build : Construct} {ctor}
    (valid : ∀ c i f, Flow.Effect.Implements machine (ctor c i f) (fun w => build w c i f))
    (failed : Runs machine (attempt p v) h out t) :
    Runs machine (Flow.MatchAllSchedule.run (supplied p.gate.scope ctor) fire
      (operations p.gate.scope none build) (p.gate.target v) (.primitive (.text p.subject))) h out t :=
  (Flow.MatchAllSchedule.applied (supplied_models (invoke := build) valid) fires).mpr
    (any_constructor.mp failed build)

end JsProof.Test262.RegExpMatchReject.RejectFlow
