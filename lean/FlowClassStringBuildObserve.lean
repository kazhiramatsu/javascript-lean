import FlowClassStringBuildCall

/-! Named observations read the post-conversion binding. Thrown objects
    use the same constructor probe as the position and search methods. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringBuild.BuildFlow
open Objects
open Flow.Linear (effect sequence fetch insist machine expectTrue Confirms)
open Flow.Linear.Commands (receipt)
open StringScripts (World State Argument)
open StringScripts.StringFlow (Code operand operand_effect arguments_effect bindName bind_effect
  readName harness plain plain_models)
open PrimitiveHome (key)

def assertResult (c : Strings.Build.Finish) : Expected → Code Unit
  | .same d => match c with
    | .value s => expectTrue (Harness.same (.text s) d)
    | _ => .blocked "expected a string"
  | .previous name => match c with
    | .value s => readName name (.text s)
    | _ => .blocked "expected the named string"
  | .typeError => expectTrue (decide (c = .typeError))
  | .rangeError => expectTrue (decide (c = .rangeError))
  | .harness => match c with
    | .throwValue (.object i) => harness i
    | _ => .blocked "expected Test262Error"

theorem assert_effect (out : Report) (want) :
    Confirms out.heap (assertResult out.result want) (test out want) := by
  rcases out with ⟨c,h,events⟩
  cases want with
  | same d =>
    cases c <;> try rfl
    exact Confirms.test _ _
  | previous name =>
    cases c with
    | value s =>
      dsimp only [Confirms,assertResult,readName,effect,test]
      cases h.extra.read name with
      | none => rfl
      | some v =>
        cases v <;> try rfl
        exact Confirms.test _ _
    | _ => rfl
  | typeError | rangeError => exact Confirms.test _ _
  | harness =>
    rcases c with _|_|_|(_|i|_) <;> try rfl
    exact StringScripts.StringFlow.assert_effect ⟨.throwValue (.object i),h,events⟩ .harness

theorem observed_iff {out want} : test out want = true ↔ Observed out want := by
  refine ⟨observed,?_⟩
  intro yes
  cases yes with
  | same hit =>
    rw [test,hit]
    exact (Harness.same_iff _ _).mpr rfl
  | previous hit read =>
    rw [test,hit,read]
    exact (Harness.same_iff _ _).mpr rfl
  | typeError hit | rangeError hit => exact decide_eq_true hit
  | harness hit seen =>
    rw [test,hit]
    dsimp only
    rw [StringScripts.lookup_iff.mpr seen]
    rfl

end JsProof.Test262.StringBuild.BuildFlow
