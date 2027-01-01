import FlowClassStringProbe

/-! Assertion arguments are evaluated after the call. A named result
    reads the updated binding, and a thrown Test262Error is recognized
    by ordinary constructor lookup on the object that was thrown. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringScripts.StringFlow
open Objects
open Flow.Linear (effect sequence fetch insist machine emit expectTrue Confirms)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Values (Text Datum Number)
open PrimitiveHome (key)
variable {M : Type} {lib : Library M} {m : Flow.StringPlan.Methods State}

def readName (name : String) (v : Datum) : Code Unit :=
  .read fun h =>
    match h.extra.read name with
    | some (.primitive d) => expectTrue (Harness.same v d)
    | _ => .blocked "missing primitive binding"

def harness (i : ObjectId) : Code Unit :=
  (get i (key "constructor")).bind fun
  | .normal (.object j) => expectTrue (decide (j = 5))
  | _ => .blocked "missing exception constructor"

def assertResult (out : Objects.Completion Datum) : Expected → Code Unit
  | .same want =>
    match out with
    | .normal d => expectTrue (Harness.same d want)
    | _ => .blocked "expected a normal primitive"
  | .sameName name =>
    match out with
    | .normal d => readName name d
    | _ => .blocked "expected a normal primitive"
  | .typeError => expectTrue (decide (out = .typeError))
  | .harness =>
    match out with
    | .throwValue (.object i) => harness i
    | _ => .blocked "expected Test262Error"

theorem preserves {h i k v t} (hit : lookup h i k = some (.normal v,t)) : t = h := by
  obtain ⟨_,_,read⟩ := lookup_iff.mp hit
  have same {receiver d} (r : Read getter h receiver d (.normal v,t)) : t = h := by
    cases r <;> rfl
  exact same read

theorem assert_effect (out : Strings.Trace State) (expected) :
    Confirms out.heap (assertResult out.result expected) (Expected.test out expected) := by
  rcases out with ⟨c,h,events⟩
  cases expected with
  | same v =>
    cases c <;> try rfl
    exact Confirms.test _ _
  | sameName name =>
    cases c <;> try rfl
    dsimp only [Confirms,assertResult,readName,effect,Expected.test]
    cases h.extra.read name with
    | none => rfl
    | some v =>
      cases v <;> try rfl
      exact Confirms.test _ _
  | typeError => exact Confirms.test _ _
  | harness =>
    rcases c with _|_|(_|i|_) <;> try rfl
    rw [Confirms,assertResult,harness,sequence,get_effect,Expected.test]
    change _ = if (match lookup h i (key "constructor") with
      | some (.normal (.object j),_) => decide (j = 5) | _ => false) then some ((),h) else none
    cases found : lookup h i (key "constructor") with
    | none => rfl
    | some pair =>
      rcases pair with ⟨((_|j|_)|_|_),t⟩ <;> try rfl
      cases preserves found
      exact Confirms.test _ _

theorem observed_iff {out expected} :
    Expected.test out expected = true ↔ Observed out expected := by
  refine ⟨observed,?_⟩
  intro seen
  cases seen with
  | same result =>
    rw [Expected.test,result]
    exact (Harness.same_iff _ _).mpr rfl
  | sameName result binding =>
    rw [Expected.test,result,binding]
    exact (Harness.same_iff _ _).mpr rfl
  | typeError result => exact decide_eq_true result
  | harness abrupt found =>
    rw [Expected.test,abrupt]
    dsimp only
    rw [lookup_iff.mpr found]
    rfl

end JsProof.Test262.StringScripts.StringFlow
