import Test262UpdateAccess
import Test262Reflexivity

/-!
Synthetic ordering checks, including the difference between a missing
identifier and an explicit property reference on the global object.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UpdateAccess
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.Update.Property.index_first
#print axioms JsProof.Objects.Update.Property.null_before_conversion
#print axioms JsProof.Objects.Update.Property.same_reference

#print axioms JsProof.Test262.UpdateAccess.lexAll
#print axioms JsProof.Test262.UpdateAccess.parse
#print axioms JsProof.Test262.UpdateAccess.Program.both
#print axioms JsProof.Test262.UpdateAccess.trial_iff
#print axioms JsProof.Test262.UpdateAccess.missing_iff
#print axioms JsProof.Test262.UpdateAccess.unbound_fails
#print axioms JsProof.Test262.UpdateAccess.Missing.early
#print axioms JsProof.Test262.UpdateAccess.Args.initially_empty
#print axioms JsProof.Test262.UpdateAccess.Args.no_parameter
#print axioms JsProof.Test262.UpdateAccess.Args.check_iff
#print axioms JsProof.Test262.UpdateAccess.first
#print axioms JsProof.Test262.UpdateAccess.repeated
#print axioms JsProof.Test262.UpdateAccess.no_second_result
#print axioms JsProof.Test262.UpdateAccess.testKey_iff
#print axioms JsProof.Test262.UpdateAccess.KeyObserved.same_location
#print axioms JsProof.Test262.UpdateAccess.run_iff
#print axioms JsProof.Test262.UpdateAccess.check_iff
#print axioms JsProof.Test262.UpdateAccess.Passed.unique
#print axioms JsProof.Test262.UpdateAccess.pass
#print axioms JsProof.Test262.UpdateAccess.passBoth
def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

def keyScript (base : String) :=
  "function DummyError(){} assert.throws(DummyError,function(){var base=null;"
   ++ "var prop=function(){throw new DummyError();};--base[prop()];});"
   ++ "assert.throws(TypeError,function(){var base=" ++ base ++ ";"
   ++ "var prop={toString:function(){throw new Test262Error('no call');}};"
   ++ "base[prop]++;});"

theorem null_first : accepted (keyScript "undefined") = true := by kernel_rfl
theorem different_error : accepted (keyScript "{}") = false := by kernel_rfl

def keyOnce (marker : String) :=
  "var propKeyEvaluated=false; var base={}; var prop={toString:function(){"
    ++ "assert(!propKeyEvaluated); propKeyEvaluated=true; return 8;}};"
    ++ "base[prop]" ++ marker ++ ";"
theorem convert_once : accepted (keyOnce "--") = true := by kernel_rfl
theorem no_line : accepted (keyOnce "/*\n*/--") = false := by kernel_rfl

def absent (x : String) :=
  "try{++" ++ x ++ ";throw new Test262Error('missing');}"
    ++ "catch(e){if((e instanceof ReferenceError)!==true){throw new Test262Error('bad'+(e));}}"
theorem absent_name : accepted (absent "gone") = true := by kernel_rfl
theorem property : accepted (absent "this.gone") = false := by kernel_rfl
theorem known_name : accepted (absent "ReferenceError") = false := by kernel_rfl
def argumentsCall (expected : String) :=
  "function testcase(){ arguments[4]=1n; --arguments[4];"
    ++ "assert.sameValue(arguments[4]," ++ expected ++ "); } testcase();"
theorem arguments_data : accepted (argumentsCall "0n") = true := by kernel_rfl
theorem wrong_brand : accepted (argumentsCall "0") = false := by kernel_rfl
end JsProof.Test262.UpdateAccess
