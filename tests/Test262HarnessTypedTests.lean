import Test262HarnessTyped
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.HarnessTyped.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "var callCount=0;var bcv={values:[41,],expected:{Uint8:[41,],Uint8Clamped:[41,],Int8:[41,],Int16:[41,],Int32:[41,],Uint16:[41,],Uint32:[41,],Float64:[41,],Float32:[41,],Float16:[41,]}};testTypedArrayConversions(bcv,function(TA,value,expected,initial){var sample=new TA([initial]);sample.fill(value);assert.sameValue(initial,0);assert.sameValue(sample[0],expected);callCount++;});" = some true := by kernel_rfl
example : inspect "var callCount=0;var bcv={values:[0,],expected:{Uint8:[0,],Uint8Clamped:[0,],Int8:[0,],Int16:[0,],Int32:[0,],Uint16:[0,],Uint32:[0,],Float64:[0,],Float32:[0,],Float16:[0,]}};testTypedArrayConversions(bcv,function(TA,value,expected,initial){var sample=new TA([initial]);sample.fill(value);assert.sameValue(initial,1);assert.sameValue(sample[0],expected);callCount++;});" = some true := by kernel_rfl
example : inspect "var callCount=0;var bcv={values:[0,],expected:{Uint8:[0,],Uint8Clamped:[0,],Int8:[0,],Int16:[0,],Int32:[0,],Uint16:[0,],Uint32:[0,],Float64:[0,],Float32:[0,],Float16:[0,]}};testTypedArrayConversions(bcv,function(TA,value,expected,initial){var sample=new TA([initial]);sample.fill(value);assert.sameValue(initial,0);assert.sameValue(sample[0],expected);callCount++;});" = some false := by kernel_rfl
example : inspect "var callCount=0;var bcv={values:[41,],expected:{Uint8:[41,],Uint8Clamped:[41,],Int8:[40,],Int16:[41,],Int32:[41,],Uint16:[41,],Uint32:[41,],Float64:[41,],Float32:[41,],Float16:[41,]}};testTypedArrayConversions(bcv,function(TA,value,expected,initial){var sample=new TA([initial]);sample.fill(value);assert.sameValue(initial,0);assert.sameValue(sample[0],expected);callCount++;});" = some false := by kernel_rfl
example : inspect "var callCount=0;var bcv={values:[41,],expected:{Uint8:[41,],Uint8Clamped:[41,],Int8:[41,],Int16:[41,],Int32:[41,],Uint16:[41,],Uint32:[41,],Float64:[41,],Float32:[41,],Uint8:[41,]}};testTypedArrayConversions(bcv,function(TA,value,expected,initial){var sample=new TA([initial]);sample.fill(value);assert.sameValue(initial,0);assert.sameValue(sample[0],expected);callCount++;});" = none := by kernel_rfl
example : inspect "var callCount=0;var bcv={values:[41,],expected:{Uint8:[41,],Uint8Clamped:[41,],Int8:[41,],Int16:[41,],Int32:[41,],Uint16:[41,],Uint32:[41,],Float64:[41,],Float32:[41,]}};testTypedArrayConversions(bcv,function(TA,value,expected,initial){var sample=new TA([initial]);sample.fill(value);assert.sameValue(initial,0);assert.sameValue(sample[0],expected);callCount++;});" = some false := by kernel_rfl
example : inspect "var callCount=0;var bcv={values:[41,],expected:{Uint8:[41,],Uint8Clamped:[41,],Int8:[41,],Int16:[41,],Int32:[41,],Uint16:[41,],Uint32:[41,],Float64:[41,],Float32:[41,],Float16:[41,]}};testTypedArrayConversions(bcv,function(TA,value,expected,initial){var sample=new TA([initial]);sample.fill(value);assert.sameValue(initial,0);assert.sameValue(sample[1],expected);callCount++;});" = none := by kernel_rfl
example : inspect "var callCount=0;var bcv={values:[41,],expected:{Uint8:[41,],Uint8Clamped:[41,],Int8:[41,],Int16:[41,],Int32:[41,],Uint16:[41,],Uint32:[41,],Float64:[41,],Float32:[41,],Float16:[41,]}};testTypedArrayConversions(bcv,function(TA,value,expected,initial){var sample=new TA([initial]);sample.fill(initial);assert.sameValue(initial,0);assert.sameValue(sample[0],expected);callCount++;});" = none := by kernel_rfl
example : inspect "var callCount=0;var bcv={values:[41,],expected:{Uint8:[41,],Uint8Clamped:[41,],Int8:[41,],Int16:[41,],Int32:[41,],Uint16:[41,],Uint32:[41,],Float64:[41,],Float32:[41,],Float16:[41,]}};testTypedArrayConversions(bcv,function(TA,value,expected,initial){var sample=new TA([initial]);sample.fill(value);assert.sameValue(initial,0);assert.sameValue(sample[0],expected);callCount\n++;});" = none := by kernel_rfl
example : inspect "var callCount=0;var bcv={values:[41,],expected:{Uint8:[41,],Uint8Clamped:[41,],Int8:[41,],Int16:[41,],Int32:[41,],Uint16:[41,],Uint32:[41,],Float64:[41,],Float32:[41,],Float16:[41,]}};testTypedArrayConversions(bcv,function(TA,value,expected,initial){var sample=new TA([initial]);sample.fill(value);assert.sameValue(initial,0);assert.sameValue(sample[0],expected);callCount++;});bad()" = none := by kernel_rfl

end JsProof.Test262.HarnessTyped.Tests

#print axioms JsProof.Test262.HarnessTyped.lex
#print axioms JsProof.Test262.HarnessTyped.Store
#print axioms JsProof.Test262.HarnessTyped.Program
#print axioms JsProof.Test262.HarnessTyped.decimal
#print axioms JsProof.Test262.HarnessTyped.expected
#print axioms JsProof.Test262.HarnessTyped.callback
#print axioms JsProof.Test262.HarnessTyped.Checked
#print axioms JsProof.Test262.HarnessTyped.callback_iff
#print axioms JsProof.Test262.HarnessTyped.approved
#print axioms JsProof.Test262.HarnessTyped.all_fields
#print axioms JsProof.Test262.HarnessTyped.approved_iff
#print axioms JsProof.Test262.HarnessTyped.Filled
#print axioms JsProof.Test262.HarnessTyped.filled
#print axioms JsProof.Test262.HarnessTyped.Steps
#print axioms JsProof.Test262.HarnessTyped.execute
#print axioms JsProof.Test262.HarnessTyped.Runs
#print axioms JsProof.Test262.HarnessTyped.runs_iff
#print axioms JsProof.Test262.HarnessTyped.Decode.field
#print axioms JsProof.Test262.HarnessTyped.Decode.singleton
#print axioms JsProof.Test262.HarnessTyped.Decode.columns
#print axioms JsProof.Test262.HarnessTyped.Decode.callbackHead
#print axioms JsProof.Test262.HarnessTyped.parse
#print axioms JsProof.Test262.HarnessTyped.Pass
#print axioms JsProof.Test262.HarnessTyped.verified
#print axioms JsProof.Test262.HarnessTyped.Pass.replay
