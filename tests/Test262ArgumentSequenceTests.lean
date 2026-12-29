import Test262ArgumentSequence
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000
namespace JsProof.Test262.ArgumentScripts.Examples

def accepted (src : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll src | none
  return check .both true (← parseProgram ts)

def detached := r#";(function(v, z) {
  delete arguments[0];
  Object.defineProperty(arguments, "0", { value: 19, writable: true, enumerable: true, configurable: true });
  if (v !== 3) { throw new Test262Error("v=" + v); }
  verifyProperty(arguments, "0", { value: 19 });
}(3, 5));"#

theorem from_source {src : String} (empty : src = "" ++ src) (h : accepted src = some true) (strict : Bool) :
    Segmented true strict (script strict src) := by
  unfold accepted at h
  cases lex : SearchScripts.lexAll src with
  | error e => rw [lex] at h; cases h
  | ok ts =>
    rw [lex] at h
    cases parsed : parseProgram ts with
    | none => simp [parsed] at h
    | some p =>
      have ok : check .both true p = true := by simpa [parsed] using h
      exact Pass.segmented (pass (m := .both) (header := "") empty
        (by kernel_rfl) lex parsed ok strict rfl)

theorem all_cuts (strict : Bool) : Segmented true strict (script strict detached) :=
  from_source (by kernel_rfl) (by kernel_rfl) strict

example : accepted "unrecognized();" = none := by kernel_rfl

end JsProof.Test262.ArgumentScripts.Examples

#print axioms JsProof.Test262.ArgumentScripts.Steps.append
#print axioms JsProof.Test262.ArgumentScripts.Steps.split
#print axioms JsProof.Test262.ArgumentScripts.Steps.live_at_end
#print axioms JsProof.Test262.ArgumentScripts.Steps.retained
#print axioms JsProof.Test262.ArgumentScripts.segment_iff
#print axioms JsProof.Test262.ArgumentScripts.segment_append
#print axioms JsProof.Test262.ArgumentScripts.segment_contract
#print axioms JsProof.Test262.ArgumentScripts.segment_preserves
#print axioms JsProof.Test262.ArgumentScripts.Steps.cuts
#print axioms JsProof.Test262.ArgumentScripts.Pass.segmented
#print axioms JsProof.Test262.ArgumentScripts.segmented_iff
#print axioms JsProof.Test262.ArgumentScripts.Examples.all_cuts
