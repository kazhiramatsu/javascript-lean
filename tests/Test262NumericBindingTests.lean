import Test262NumericBinding
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.NumericBinding.Tests

open JsProof.Values JsProof.Objects



def check (helper : Bool) (s : String) : Option Bool := ((lex s).toOption.bind parse).map (approved helper)

def newCallTest := "assert.throws(TypeError,()=>{new parseInt();throw new Test262Error();});"
def descTest := "verifyPrimordialCallableProperty(this,\"parseInt\",\"parseInt\",2);"
def descFTest := "verifyPrimordialCallableProperty(this,\"isFinite\",\"isFinite\",1);"
def protoTest := "assert.sameValue(parseInt.prototype,undefined);"
def ownTest := "assert.sameValue(Object.prototype.hasOwnProperty.call(isNaN,\"prototype\"),false);"
def propTest := "if(isFinite.prototype!==undefined){throw new Test262Error(\"proto\"+(isFinite.prototype));}"
def catchTest := "try{new isNaN();throw new Test262Error(\"construct\"+(new isNaN()));}catch(e){if((e instanceof TypeError)!==true){throw new Test262Error(\"bad\"+(e));}}"
def loopTest := "if(this.propertyIsEnumerable(\"parseInt\")!==false){throw new Test262Error(\"enumerable\"+(this.propertyIsEnumerable(\"parseInt\")));}var result=true;for(var p in this){if(p===\"parseInt\"){result=false;}}if(result!==true){throw new Test262Error(\"visible\");}"
def directTest := "assert.sameValue(this.propertyIsEnumerable(\"isNaN\"),false);var result=true;for(var p in this){if(p===\"isNaN\"){result=false;}}assert.sameValue(result,true);"
example : check false newCallTest = some true := by kernel_rfl
example : check true descTest = some true := by kernel_rfl
example : check true descFTest = some true := by kernel_rfl
example : check false protoTest = some true := by kernel_rfl
example : check false ownTest = some true := by kernel_rfl
example : check false propTest = some true := by kernel_rfl
example : check false catchTest = some true := by kernel_rfl
example : check false loopTest = some true := by kernel_rfl
example : check false directTest = some true := by kernel_rfl

example : check false descTest = some false := by kernel_rfl
example : check true protoTest = some false := by kernel_rfl
example : check true "verifyPrimordialCallableProperty(this,'parseInt','parseInt',1);" =
    some false := by kernel_rfl
#guard check false (newCallTest.replace "=>" "\n=>") != some true
#guard check false (newCallTest.replace "throw new" "throw\nnew") != some true
#guard check false (newCallTest.replace "TypeError" "Test262Error") != some true
#guard check false (newCallTest.replace "parseInt()" "parseInt(0)") != some true
#guard check false (newCallTest.replace "new parseInt" "parseInt") != some true
#guard check true (descTest.replace "parseInt\",2" "parseInt\",1") != some true
#guard check true (descTest.replace "parseInt\",2" "isNaN\",2") != some true
#guard check true (descTest.replace "this" "globalThis") != some true
#guard check true (descTest.replace "2" "0") != some true
#guard check true (descFTest.replace "isFinite" "Infinity") != some true
#guard check false (protoTest.replace "undefined" "null") != some true
#guard check false (ownTest.replace "false" "true") != some true
#guard check false (propTest.replace "!==" "!=") != some true
#guard check false (propTest.replace "!==" "! ==") != some true
#guard check false (propTest.replace "!==" "===") != some true
#guard check false (catchTest.replace "instanceof" "instanceOf") != some true
#guard check false (catchTest.replace "\"construct\"+(new isNaN" "\"construct\"+(new isFinite") != some true
#guard check false (catchTest.replace "TypeError" "Error") != some true
#guard check false (directTest.replace "result=true" "result=false") != some true
#guard check false (directTest.replace "p===" "p==") != some true
#guard check false (directTest.replace "p===\"isNaN\"" "p===\"isFinite\"") != some true
#guard check false (loopTest.replace "result=false" "result=true") != some true
#guard check false (loopTest.replace "p in this" "p in {}") != some true
#guard check false (loopTest.replace "true){throw" "false){throw") != some true
#guard check false (ownTest ++ "doSomething();") == none


end JsProof.Test262.NumericBinding.Tests

#print axioms JsProof.Test262.NumericBinding.Native
#print axioms JsProof.Test262.NumericBinding.Native.name
#print axioms JsProof.Test262.NumericBinding.Native.length
#print axioms JsProof.Test262.NumericBinding.Native.text
#print axioms JsProof.Test262.NumericBinding.binding
#print axioms JsProof.Test262.NumericBinding.initial
#print axioms JsProof.Test262.NumericBinding.Signature
#print axioms JsProof.Test262.NumericBinding.signature
#print axioms JsProof.Test262.NumericBinding.guarded
#print axioms JsProof.Test262.NumericBinding.projected
#print axioms JsProof.Test262.NumericBinding.stable
#print axioms JsProof.Test262.NumericBinding.Form
#print axioms JsProof.Test262.NumericBinding.Program
#print axioms JsProof.Test262.NumericBinding.Program.helper
#print axioms JsProof.Test262.NumericBinding.Program.kind
#print axioms JsProof.Test262.NumericBinding.probe
#print axioms JsProof.Test262.NumericBinding.Evidence
#print axioms JsProof.Test262.NumericBinding.probe_iff
#print axioms JsProof.Test262.NumericBinding.Checks
#print axioms JsProof.Test262.NumericBinding.valid
#print axioms JsProof.Test262.NumericBinding.checked
#print axioms JsProof.Test262.NumericBinding.approved
#print axioms JsProof.Test262.NumericBinding.Runs
#print axioms JsProof.Test262.NumericBinding.approved_iff
#print axioms JsProof.Test262.NumericBinding.Runs.deletes
#print axioms JsProof.Test262.NumericBinding.Read.Terms
#print axioms JsProof.Test262.NumericBinding.Read.Parser
#print axioms JsProof.Test262.NumericBinding.Read.scan
#print axioms JsProof.Test262.NumericBinding.Read.named
#print axioms JsProof.Test262.NumericBinding.Read.literal
#print axioms JsProof.Test262.NumericBinding.Read.message
#print axioms JsProof.Test262.NumericBinding.Read.fail
#print axioms JsProof.Test262.NumericBinding.Read.check
#print axioms JsProof.Test262.NumericBinding.Read.same
#print axioms JsProof.Test262.NumericBinding.Read.assertion
#print axioms JsProof.Test262.NumericBinding.Read.descriptor
#print axioms JsProof.Test262.NumericBinding.Read.own
#print axioms JsProof.Test262.NumericBinding.Read.prototype
#print axioms JsProof.Test262.NumericBinding.Read.loop
#print axioms JsProof.Test262.NumericBinding.Read.reject
#print axioms JsProof.Test262.NumericBinding.Read.caught
#print axioms JsProof.Test262.NumericBinding.lex
#print axioms JsProof.Test262.NumericBinding.parse
#print axioms JsProof.Test262.NumericBinding.Pass
#print axioms JsProof.Test262.NumericBinding.verified
#print axioms JsProof.Test262.NumericBinding.Pass.replay
#print axioms JsProof.Test262.NumericBinding.Pass.slot
