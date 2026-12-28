import Test262TryInteger
import Test262TryIntegerLookup
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.TryInteger.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false


def prefixText :=
  "var i=11;function Integer(value,exception){try{this.value=checkValue(value);" ++
  "if(exception)throw new Test262Error('a'+i+'!');}" ++
  "catch(e){this.value=e.toString();if(!exception)throw new Test262Error('b'+i+'!');}i++;}" ++
  "function checkValue(value){if(Math.floor(value)!=value||isNaN(value)){" ++
  "throw(INVALID_INTEGER_VALUE+'!'+value);}else{return value;}}"

example : accepted (prefixText ++ "new Integer(-8.75,true);new Integer(-Infinity,false);") = true :=
  by kernel_rfl
-- The caught Test262Error makes the Script exit normally but invalidates the check.
example : accepted (prefixText ++ "new Integer(4,true);") = false := by kernel_rfl

example : accepted (prefixText ++ "new Integer(3.125,false);") = false := by kernel_rfl
example : accepted (prefixText ++ "new Integer(NaN,true);new Integer(Math.LN2,true);") = true :=
  by kernel_rfl
example : accepted (prefixText ++ "new Integer(-0,false);") = true := by kernel_rfl
example : accepted ("var INVALID_INTEGER_VALUE=1;" ++ prefixText ++ "new Integer(NaN,true);") =
  false := by kernel_rfl
example : accepted (prefixText ++ "new Integer('4',false);") = false := by kernel_rfl
example : accepted (prefixText ++ "new Integer(5,false);i=2;") = false := by kernel_rfl
example : accepted prefixText = false := by kernel_rfl

example : floor .posInfinity = some .posInfinity ∧ floor .negZero = some .negZero := ⟨rfl,rfl⟩
example : (query .nan).map Guard.checkedNaN = some false := by kernel_rfl
example : (query .posInfinity).map Guard.checkedNaN = some true := by kernel_rfl

end JsProof.Test262.TryInteger.Tests

#print axioms JsProof.Test262.TryInteger.Integral
#print axioms JsProof.Test262.TryInteger.Admitted
#print axioms JsProof.Test262.TryInteger.Floor
#print axioms JsProof.Test262.TryInteger.floor
#print axioms JsProof.Test262.TryInteger.floor_sound
#print axioms JsProof.Test262.TryInteger.finite_of_integral
#print axioms JsProof.Test262.TryInteger.special_cases
#print axioms JsProof.Test262.TryInteger.strictly_integral
#print axioms JsProof.Test262.TryInteger.Floor.equal_iff
#print axioms JsProof.Test262.TryInteger.Guard
#print axioms JsProof.Test262.TryInteger.query
#print axioms JsProof.Test262.TryInteger.query_spec
#print axioms JsProof.Test262.TryInteger.Fault
#print axioms JsProof.Test262.TryInteger.Write
#print axioms JsProof.Test262.TryInteger.Write.value
#print axioms JsProof.Test262.TryInteger.Write.instance
#print axioms JsProof.Test262.TryInteger.property
#print axioms JsProof.Test262.TryInteger.Effects
#print axioms JsProof.Test262.TryInteger.fail
#print axioms JsProof.Test262.TryInteger.body
#print axioms JsProof.Test262.TryInteger.handle
#print axioms JsProof.Test262.TryInteger.executes
#print axioms JsProof.Test262.TryInteger.Execution
#print axioms JsProof.Test262.TryInteger.finalWrite
#print axioms JsProof.Test262.TryInteger.clean
#print axioms JsProof.Test262.TryInteger.enters_empty
#print axioms JsProof.Test262.TryInteger.caught_error
#print axioms JsProof.Test262.TryInteger.silent_failure
#print axioms JsProof.Test262.TryInteger.escapes
#print axioms JsProof.Test262.TryInteger.success_iff
#print axioms JsProof.Test262.TryInteger.commit
#print axioms JsProof.Test262.TryInteger.commit_iff
#print axioms JsProof.Test262.TryInteger.leftOperand
#print axioms JsProof.Test262.TryInteger.missing_stops
#print axioms JsProof.Test262.TryInteger.missing_effect
#print axioms JsProof.Test262.TryInteger.Call
#print axioms JsProof.Test262.TryInteger.Record
#print axioms JsProof.Test262.TryInteger.State
#print axioms JsProof.Test262.TryInteger.State.emit
#print axioms JsProof.Test262.TryInteger.construct
#print axioms JsProof.Test262.TryInteger.Constructed
#print axioms JsProof.Test262.TryInteger.construct_iff
#print axioms JsProof.Test262.TryInteger.Constructed.exact
#print axioms JsProof.Test262.TryInteger.Constructed.descriptor
#print axioms JsProof.Test262.TryInteger.run
#print axioms JsProof.Test262.TryInteger.Trace
#print axioms JsProof.Test262.TryInteger.run_iff
#print axioms JsProof.Test262.TryInteger.Trace.count
#print axioms JsProof.Test262.TryInteger.Program
#print axioms JsProof.Test262.TryInteger.check
#print axioms JsProof.Test262.TryInteger.Observed
#print axioms JsProof.Test262.TryInteger.check_iff
#print axioms JsProof.Test262.TryInteger.piece
#print axioms JsProof.Test262.TryInteger.scan
#print axioms JsProof.Test262.TryInteger.lex
#print axioms JsProof.Test262.TryInteger.failure
#print axioms JsProof.Test262.TryInteger.constructorBody
#print axioms JsProof.Test262.TryInteger.validator
#print axioms JsProof.Test262.TryInteger.argument
#print axioms JsProof.Test262.TryInteger.calls
#print axioms JsProof.Test262.TryInteger.parse
#print axioms JsProof.Test262.TryInteger.Pass
#print axioms JsProof.Test262.TryInteger.pass_both
#print axioms JsProof.Test262.TryInteger.replay
