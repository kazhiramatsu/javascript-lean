import FlowClassStringMemberSeries
import FlowClassFactoryEnter
import FlowClassStringHintString
import Test262StringOverride

/-! A function value is allocated with its prototype and then linked to Function.prototype. Preserve both the allocation identity and the updated heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringOverride.OverrideFlow
open Objects
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World State getter)
open StringScripts.StringFlow (V Code OutcomeCode fire fires)
open StringCoercion (Frame)
open StringCoercion.ScopeFlow (heap)
open StringFactory (keys)

def allocate : Code (ObjectId × ObjectId) :=
  (Flow.ConstructorPair.pair keys 0).bind fun ids =>
    .read fun t => .write (t.setNode ids.1 (functionNode ids.2)) (.done ids)

theorem allocate_iff {h fn p u} :
    Flow.Runs machine allocate h (fn,p) u ↔ declare h = (fn,p,u) := by
  rw [allocate,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨id,parent⟩,t,pair,last⟩
    rw [Flow.Runs.read_iff,Flow.Runs.write_iff] at last
    cases last
    rw [declare,Flow.ConstructorPair.pair_iff.mp pair]
  intro hit
  rw [declare] at hit
  cases alloc : Strings.Factory.declare keys 0 h with
  | mk x rest =>
    obtain ⟨y,t⟩ := rest
    rw [alloc] at hit
    cases hit
    exact ⟨_,_,Flow.ConstructorPair.pair_iff.mpr alloc,.read (.write .done)⟩

theorem allocated {h fn p u} (step : Flow.Runs machine allocate h (fn,p) u) :
    Declared h fn p u := declared (allocate_iff.mp step)

theorem allocate_effect (h) :
    effect allocate h = some (((declare h).1,(declare h).2.1),(declare h).2.2) :=
  Flow.Linear.runs_iff.mp (allocate_iff.mpr rfl)

end JsProof.Test262.StringOverride.OverrideFlow
