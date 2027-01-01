import FlowClassRegExpArrayFile
import Test262RegExpLiteralObserve

/-! The same assertions apply to both ordinary literals and the context
    matcher. The array case consumes the heap returned by the matcher. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpLiteral.LiteralFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Values (Text Datum Number)
open StringScripts (World)
open StringScripts.StringFlow (Code V get get_effect fires fire)
open Flow.Linear (Confirms expectTrue effect_of_implements)
open RegExpCursor.CursorFlow (ArrayResult methods models committed)
open RegExpCursor (Method)
open RegExpSteps (ops)
open RegExpArray.ArrayFlow (sample sample_effect saw_iff validateAt validate_effect validated_iff)

def observeValue : V → Goal → Code Unit
  | .primitive d,.same want => expectTrue (Harness.same d want)
  | .primitive d,.negated => expectTrue (!d.truth)
  | .object _,.found => .done ()
  | .object i,.field k d => sample i k d
  | .object i,.array want => validateAt i want
  | _,_ => .blocked "inapplicable result assertion"

def FreshArray (h : World) (v : V) := ∀ i, v = .object i → ArrayResult h i

theorem observe_effect (h v goal) :
    effect (observeValue v goal) h = (observe h v goal).map receipt := by
  cases v <;> cases goal <;> try rfl
  · exact (Confirms.test _ _).again
  · rename_i d
    rw [observe,observeValue]
    cases d.truth <;> rfl
  · exact (sample_effect ..).again
  · exact validate_effect ..

theorem observe_iff {h v goal t} (fresh : FreshArray h v) :
    Runs machine (observeValue v goal) h () t ↔ Observed h v goal t := by
  refine ⟨fun run => observed ((Flow.Linear.Commands.exact_run (observe_effect ..)).mp run),?_⟩
  intro ok
  cases ok with
  | same hit => exact (Confirms.test _ _).run.mpr ⟨hit,rfl⟩
  | @negated d miss =>
    exact (Confirms.test _ (!d.truth)).run.mpr ⟨by rw [miss];rfl,rfl⟩
  | found => exact Flow.Runs.done_iff.mpr ⟨rfl,rfl⟩
  | field seen => exact (sample_effect ..).run.mpr ⟨saw_iff.mpr seen,rfl⟩
  | array seen => exact (validated_iff (fresh _ rfl)).mpr seen

end JsProof.Test262.RegExpLiteral.LiteralFlow
