import FlowClassRegExpCharacterGate

/-! This synthetic Program has a descending interval. With Nat subtraction
    its semantic expansion is a singleton. A valid script certificate
    must retain the additional endpoint check used by the evaluator. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCharacterClasses.EscapeFlow
open Objects EscapedClasses
open Values (Text)
open RegExpFold (Alphabet)
open JsProof.RegExp.Property (Block text Succeeds)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World)
open StringScripts.StringFlow (V Code)
open StringPatternValues (Table)
open StringPatternValues.ValueFlow (table table_iff)

def reversed : Program := ⟨⟨[],[(48,47)]⟩,⟨.digit,false⟩,true,0,[]⟩

theorem descending_points : reversed.input.points = [48] := rfl

theorem descending :
    Complete reversed ∧ Verified reversed ∧ check reversed = false ∧ ¬ ∃ t, Trace reversed t := by
  have done : Complete reversed := Flow.Linear.trace_iff.mpr rfl
  refine ⟨done,complete_iff.mp done,rfl,?_⟩
  intro hit
  have impossible : false = true := check_iff.mp hit
  cases impossible

end JsProof.Test262.RegExpCharacterClasses.EscapeFlow
