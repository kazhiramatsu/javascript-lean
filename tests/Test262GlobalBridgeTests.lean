import Test262GlobalBridge
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.GlobalBridge.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "let test262Let;const test262Const=null;class test262Class{}assert.throws(SyntaxError,function(){$262.evalScript(\"var x;let test262Let;\");},'diagnostic only');assert.throws(ReferenceError,function(){x;},'diagnostic only');assert.throws(SyntaxError,function(){$262.evalScript(\"var x;let test262Const;\");},'diagnostic only');assert.throws(ReferenceError,function(){x;},'diagnostic only');assert.throws(SyntaxError,function(){$262.evalScript(\"var x;let test262Class;\");},'diagnostic only');assert.throws(ReferenceError,function(){x;},'diagnostic only');" = some true := by kernel_rfl
example : inspect "var test262Var;let test262Let;const test262Const=null;class test262Class{}$262.evalScript(\"var test262Var;\");$262.evalScript(\"function test262Var(){}\");assert.throws(SyntaxError,function(){$262.evalScript(\"var x;var test262Let;\");},'diagnostic only');assert.throws(ReferenceError,function(){x;},'diagnostic only');assert.throws(SyntaxError,function(){$262.evalScript(\"var x;var test262Const;\");},'diagnostic only');assert.throws(ReferenceError,function(){x;},'diagnostic only');assert.throws(SyntaxError,function(){$262.evalScript(\"var x;var test262Class;\");},'diagnostic only');assert.throws(ReferenceError,function(){x;},'diagnostic only');assert.throws(SyntaxError,function(){$262.evalScript(\"var x;function test262Let(){}\");},'diagnostic only');assert.throws(ReferenceError,function(){x;},'diagnostic only');assert.throws(SyntaxError,function(){$262.evalScript(\"var x;function test262Const(){}\");},'diagnostic only');assert.throws(ReferenceError,function(){x;},'diagnostic only');assert.throws(SyntaxError,function(){$262.evalScript(\"var x;function test262Class(){}\");},'diagnostic only');assert.throws(ReferenceError,function(){x;},'diagnostic only');" = some true := by kernel_rfl
example : inspect "var test262Var;function test262Fn(){}assert.throws(SyntaxError,function(){$262.evalScript(\"var x;let test262Var;\");},'diagnostic only');assert.throws(ReferenceError,function(){x;},'diagnostic only');assert.throws(SyntaxError,function(){$262.evalScript(\"var x;let test262Fn;\");},'diagnostic only');assert.throws(ReferenceError,function(){x;},'diagnostic only');" = some true := by kernel_rfl
example : inspect "Object.defineProperty(this,\"test262Configurable\",{configurable:true});Object.defineProperty(this,\"test262NonConfigurable\",{configurable:false});$262.evalScript(\"let test262Configurable;\");assert.throws(SyntaxError,function(){$262.evalScript(\"var x;let test262NonConfigurable;\");},'diagnostic only');assert.throws(ReferenceError,function(){x;},'diagnostic only');" = some true := by kernel_rfl
example : inspect "var executed=false;Object.preventExtensions(this);assert.throws(TypeError,function(){$262.evalScript(\"executed=true;var test262;\");},'diagnostic only');assert.sameValue(executed,false);" = some true := by kernel_rfl
example : inspect "var executed=false;Object.preventExtensions(this);assert.throws(TypeError,function(){$262.evalScript(\"executed=true;function test262(){}\");},'diagnostic only');assert.sameValue(executed,false);" = some true := by kernel_rfl
example : inspect "Object.defineProperty(this,\"data1\",{configurable:false,value:0,writable:true,enumerable:false});Object.defineProperty(this,\"data2\",{configurable:false,value:0,writable:false,enumerable:true});Object.defineProperty(this,\"data3\",{configurable:false,value:0,writable:false,enumerable:false});Object.defineProperty(this,\"accessor1\",{configurable:false,get:function(){},set:function(){},enumerable:true});Object.defineProperty(this,\"accessor2\",{configurable:false,get:function(){},set:function(){},enumerable:true});assert.throws(TypeError,function(){$262.evalScript(\"var x;function data1(){}\");},'diagnostic only');assert.throws(ReferenceError,function(){x;},'diagnostic only');assert.throws(TypeError,function(){$262.evalScript(\"var x;function data2(){}\");},'diagnostic only');assert.throws(ReferenceError,function(){x;},'diagnostic only');assert.throws(TypeError,function(){$262.evalScript(\"var x;function data3(){}\");},'diagnostic only');assert.throws(ReferenceError,function(){x;},'diagnostic only');assert.throws(TypeError,function(){$262.evalScript(\"var x;function accessor1(){}\");},'diagnostic only');assert.throws(ReferenceError,function(){x;},'diagnostic only');assert.throws(TypeError,function(){$262.evalScript(\"var x;function accessor2(){}\");},'diagnostic only');assert.throws(ReferenceError,function(){x;},'diagnostic only');" = some true := by kernel_rfl
example : inspect "Object.defineProperty(this,\"data1\",{configurable:false,value:0,writable:true,enumerable:true});Object.defineProperty(this,\"data2\",{configurable:false,value:0,writable:false,enumerable:true});Object.defineProperty(this,\"data3\",{configurable:false,value:0,writable:false,enumerable:false});Object.defineProperty(this,\"accessor1\",{configurable:false,get:function(){},set:function(){},enumerable:true});Object.defineProperty(this,\"accessor2\",{configurable:false,get:function(){},set:function(){},enumerable:true});assert.throws(TypeError,function(){$262.evalScript(\"var x;function data1(){}\");},'diagnostic only');assert.throws(ReferenceError,function(){x;},'diagnostic only');assert.throws(TypeError,function(){$262.evalScript(\"var x;function data2(){}\");},'diagnostic only');assert.throws(ReferenceError,function(){x;},'diagnostic only');assert.throws(TypeError,function(){$262.evalScript(\"var x;function data3(){}\");},'diagnostic only');assert.throws(ReferenceError,function(){x;},'diagnostic only');assert.throws(TypeError,function(){$262.evalScript(\"var x;function accessor1(){}\");},'diagnostic only');assert.throws(ReferenceError,function(){x;},'diagnostic only');assert.throws(TypeError,function(){$262.evalScript(\"var x;function accessor2(){}\");},'diagnostic only');assert.throws(ReferenceError,function(){x;},'diagnostic only');" = some false := by kernel_rfl
example : inspect "Object.defineProperty(this,\"data1\",{configurable:false,value:0,writable:true,enumerable:false});Object.defineProperty(this,\"data2\",{configurable:false,value:0,writable:false,enumerable:true});Object.defineProperty(this,\"data3\",{configurable:false,value:0,writable:false,enumerable:false});Object.defineProperty(this,\"accessor1\",{configurable:false,get:function(){touch();},set:function(){},enumerable:true});Object.defineProperty(this,\"accessor2\",{configurable:false,get:function(){},set:function(){},enumerable:true});assert.throws(TypeError,function(){$262.evalScript(\"var x;function data1(){}\");},'diagnostic only');assert.throws(ReferenceError,function(){x;},'diagnostic only');assert.throws(TypeError,function(){$262.evalScript(\"var x;function data2(){}\");},'diagnostic only');assert.throws(ReferenceError,function(){x;},'diagnostic only');assert.throws(TypeError,function(){$262.evalScript(\"var x;function data3(){}\");},'diagnostic only');assert.throws(ReferenceError,function(){x;},'diagnostic only');assert.throws(TypeError,function(){$262.evalScript(\"var x;function accessor1(){}\");},'diagnostic only');assert.throws(ReferenceError,function(){x;},'diagnostic only');assert.throws(TypeError,function(){$262.evalScript(\"var x;function accessor2(){}\");},'diagnostic only');assert.throws(ReferenceError,function(){x;},'diagnostic only');" = none := by kernel_rfl
example : inspect "var test262Var;let test262Let;const test262Const=null;class test262Class{}$262.evalScript(\"var test262Var;\");$262.evalScript(\"function test262Var(){}\");assert.throws(SyntaxError,function(){$262.evalScript(\"var x;var changed;\");},'diagnostic only');assert.throws(ReferenceError,function(){x;},'diagnostic only');assert.throws(SyntaxError,function(){$262.evalScript(\"var x;var test262Const;\");},'diagnostic only');assert.throws(ReferenceError,function(){x;},'diagnostic only');assert.throws(SyntaxError,function(){$262.evalScript(\"var x;var test262Class;\");},'diagnostic only');assert.throws(ReferenceError,function(){x;},'diagnostic only');assert.throws(SyntaxError,function(){$262.evalScript(\"var x;function test262Let(){}\");},'diagnostic only');assert.throws(ReferenceError,function(){x;},'diagnostic only');assert.throws(SyntaxError,function(){$262.evalScript(\"var x;function test262Const(){}\");},'diagnostic only');assert.throws(ReferenceError,function(){x;},'diagnostic only');assert.throws(SyntaxError,function(){$262.evalScript(\"var x;function test262Class(){}\");},'diagnostic only');assert.throws(ReferenceError,function(){x;},'diagnostic only');" = none := by kernel_rfl
example : inspect "let test262Let;const test262Const=null;class test262Class{}assert.throws(TypeError,function(){$262.evalScript(\"var x;let test262Let;\");},'diagnostic only');assert.throws(ReferenceError,function(){x;},'diagnostic only');assert.throws(SyntaxError,function(){$262.evalScript(\"var x;let test262Const;\");},'diagnostic only');assert.throws(ReferenceError,function(){x;},'diagnostic only');assert.throws(SyntaxError,function(){$262.evalScript(\"var x;let test262Class;\");},'diagnostic only');assert.throws(ReferenceError,function(){x;},'diagnostic only');" = none := by kernel_rfl
example : inspect "let test262Let;const test262Const=null;class test262Class{}assert.throws(SyntaxError,function(){$262.evalScript(\"var x;let test262Let;\");},'diagnostic only');assert.throws(SyntaxError,function(){x;},'diagnostic only');assert.throws(SyntaxError,function(){$262.evalScript(\"var x;let test262Const;\");},'diagnostic only');assert.throws(ReferenceError,function(){x;},'diagnostic only');assert.throws(SyntaxError,function(){$262.evalScript(\"var x;let test262Class;\");},'diagnostic only');assert.throws(ReferenceError,function(){x;},'diagnostic only');" = none := by kernel_rfl
example : inspect "var test262Var;function test262Fn(){}assert.throws(SyntaxError,function(){$262.evalScript(\"var x;var x;let test262Var;\");},'diagnostic only');assert.throws(ReferenceError,function(){x;},'diagnostic only');assert.throws(SyntaxError,function(){$262.evalScript(\"var x;let test262Fn;\");},'diagnostic only');assert.throws(ReferenceError,function(){x;},'diagnostic only');" = none := by kernel_rfl
example : inspect "Object.defineProperty(this,\"test262Configurable\",{configurable:true});Object.defineProperty(this,\"test262NonConfigurable\",{configurable:true});$262.evalScript(\"let test262Configurable;\");assert.throws(SyntaxError,function(){$262.evalScript(\"var x;let test262NonConfigurable;\");},'diagnostic only');assert.throws(ReferenceError,function(){x;},'diagnostic only');" = none := by kernel_rfl
example : inspect "var executed=false;Object.preventExtensions(this);assert.throws(TypeError,function(){$262.evalScript(\"executed=false;var test262;\");},'diagnostic only');assert.sameValue(executed,false);" = none := by kernel_rfl
example : inspect "var executed=false;Object.preventExtensions(this);assert.throws(TypeError,function(){$262.evalScript(\"executed=true;function test262(){}\");},'diagnostic only');assert.sameValue(executed,true);" = none := by kernel_rfl
example : inspect "var executed=false;Object.preventExtensions(this);assert.throws(TypeError,function(){$262.evalScript(\"executed=true;function test262(){}\");},'diagnostic only');assert.sameValue(executed,false);var x;" = none := by kernel_rfl
example : inspect "var executed=false;Object.preventExtensions(this);assert.throws(TypeError,function(){$262.evalScript(\"executed=true;var test262;more();\");},'diagnostic only');assert.sameValue(executed,false);" = none := by kernel_rfl
example : inspect "let test262Let;const test262Const=null;class test262Class{}assert.throws(SyntaxError,function(){$262.evalScript(\"var \\u0078;let test262Let;\");},'diagnostic only');assert.throws(ReferenceError,function(){x;},'diagnostic only');assert.throws(SyntaxError,function(){$262.evalScript(\"var x;let test262Const;\");},'diagnostic only');assert.throws(ReferenceError,function(){x;},'diagnostic only');assert.throws(SyntaxError,function(){$262.evalScript(\"var x;let test262Class;\");},'diagnostic only');assert.throws(ReferenceError,function(){x;},'diagnostic only');" = some true := by kernel_rfl

end JsProof.Test262.GlobalBridge.Tests

#print axioms JsProof.Test262.GlobalBridge.Declarations
#print axioms JsProof.Test262.GlobalBridge.clear
#print axioms JsProof.Test262.GlobalBridge.NoClash
#print axioms JsProof.Test262.GlobalBridge.clear_iff
#print axioms JsProof.Test262.GlobalBridge.Failure
#print axioms JsProof.Test262.GlobalBridge.preflight
#print axioms JsProof.Test262.GlobalBridge.Decision
#print axioms JsProof.Test262.GlobalBridge.preflight_iff
#print axioms JsProof.Test262.GlobalBridge.Continue
#print axioms JsProof.Test262.GlobalBridge.execute
#print axioms JsProof.Test262.GlobalBridge.Refused
#print axioms JsProof.Test262.GlobalBridge.refused_iff
#print axioms JsProof.Test262.GlobalBridge.blocked_before_install
#print axioms JsProof.Test262.GlobalBridge.allowed_iff
#print axioms JsProof.Test262.GlobalBridge.Form
#print axioms JsProof.Test262.GlobalBridge.Trial
#print axioms JsProof.Test262.GlobalBridge.Trial.code
#print axioms JsProof.Test262.GlobalBridge.allRefused
#print axioms JsProof.Test262.GlobalBridge.allRefused_iff
#print axioms JsProof.Test262.GlobalBridge.falseV
#print axioms JsProof.Test262.GlobalBridge.counter
#print axioms JsProof.Test262.GlobalBridge.oldValue
#print axioms JsProof.Test262.GlobalBridge.unresolved
#print axioms JsProof.Test262.GlobalBridge.noX
#print axioms JsProof.Test262.GlobalBridge.After
#print axioms JsProof.Test262.GlobalBridge.Series
#print axioms JsProof.Test262.GlobalBridge.observations
#print axioms JsProof.Test262.GlobalBridge.Series.exact
#print axioms JsProof.Test262.GlobalBridge.blank
#print axioms JsProof.Test262.GlobalBridge.kLet
#print axioms JsProof.Test262.GlobalBridge.kConst
#print axioms JsProof.Test262.GlobalBridge.kClass
#print axioms JsProof.Test262.GlobalBridge.kVar
#print axioms JsProof.Test262.GlobalBridge.kFn
#print axioms JsProof.Test262.GlobalBridge.slot
#print axioms JsProof.Test262.GlobalBridge.hasVar
#print axioms JsProof.Test262.GlobalBridge.pendingNames
#print axioms JsProof.Test262.GlobalBridge.bodyStart
#print axioms JsProof.Test262.GlobalBridge.first
#print axioms JsProof.Test262.GlobalBridge.second
#print axioms JsProof.Test262.GlobalBridge.third
#print axioms JsProof.Test262.GlobalBridge.classObject
#print axioms JsProof.Test262.GlobalBridge.classHeap
#print axioms JsProof.Test262.GlobalBridge.replaced
#print axioms JsProof.Test262.GlobalBridge.prior
#print axioms JsProof.Test262.GlobalBridge.fnOnly
#print axioms JsProof.Test262.GlobalBridge.both
#print axioms JsProof.Test262.GlobalBridge.createNames
#print axioms JsProof.Test262.GlobalBridge.Prepared
#print axioms JsProof.Test262.GlobalBridge.prepare
#print axioms JsProof.Test262.GlobalBridge.one
#print axioms JsProof.Test262.GlobalBridge.Replacement
#print axioms JsProof.Test262.GlobalBridge.replaced_var
#print axioms JsProof.Test262.GlobalBridge.FunctionsFirst
#print axioms JsProof.Test262.GlobalBridge.functions_first
#print axioms JsProof.Test262.GlobalBridge.beforeLock
#print axioms JsProof.Test262.GlobalBridge.locked
#print axioms JsProof.Test262.GlobalBridge.lock
#print axioms JsProof.Test262.GlobalBridge.yes
#print axioms JsProof.Test262.GlobalBridge.no
#print axioms JsProof.Test262.GlobalBridge.emptyProperty
#print axioms JsProof.Test262.GlobalBridge.firstSlot
#print axioms JsProof.Test262.GlobalBridge.dual
#print axioms JsProof.Test262.GlobalBridge.shadowed
#print axioms JsProof.Test262.GlobalBridge.Shadow
#print axioms JsProof.Test262.GlobalBridge.shadows
#print axioms JsProof.Test262.GlobalBridge.data
#print axioms JsProof.Test262.GlobalBridge.getterPair
#print axioms JsProof.Test262.GlobalBridge.prop1
#print axioms JsProof.Test262.GlobalBridge.prop2
#print axioms JsProof.Test262.GlobalBridge.prop3
#print axioms JsProof.Test262.GlobalBridge.accessor1
#print axioms JsProof.Test262.GlobalBridge.five
#print axioms JsProof.Test262.GlobalBridge.pair
#print axioms JsProof.Test262.GlobalBridge.Defined
#print axioms JsProof.Test262.GlobalBridge.defined
#print axioms JsProof.Test262.GlobalBridge.Program
#print axioms JsProof.Test262.GlobalBridge.Program.env
#print axioms JsProof.Test262.GlobalBridge.Program.earlier
#print axioms JsProof.Test262.GlobalBridge.Program.formed
#print axioms JsProof.Test262.GlobalBridge.formed
#print axioms JsProof.Test262.GlobalBridge.conflicting
#print axioms JsProof.Test262.GlobalBridge.lexicalNames
#print axioms JsProof.Test262.GlobalBridge.globalNames
#print axioms JsProof.Test262.GlobalBridge.fields
#print axioms JsProof.Test262.GlobalBridge.methodFailure
#print axioms JsProof.Test262.GlobalBridge.Program.trials
#print axioms JsProof.Test262.GlobalBridge.initialPost
#print axioms JsProof.Test262.GlobalBridge.approved
#print axioms JsProof.Test262.GlobalBridge.Observed
#print axioms JsProof.Test262.GlobalBridge.evaluated
#print axioms JsProof.Test262.GlobalBridge.descriptor_boundary
#print axioms JsProof.Test262.GlobalBridge.lex
#print axioms JsProof.Test262.GlobalBridge.declaration
#print axioms JsProof.Test262.GlobalBridge.Trial.payload
#print axioms JsProof.Test262.GlobalBridge.Trial.expect
#print axioms JsProof.Test262.GlobalBridge.trials
#print axioms JsProof.Test262.GlobalBridge.tail
#print axioms JsProof.Test262.GlobalBridge.decls
#print axioms JsProof.Test262.GlobalBridge.names
#print axioms JsProof.Test262.GlobalBridge.denial
#print axioms JsProof.Test262.GlobalBridge.opening
#print axioms JsProof.Test262.GlobalBridge.finish
#print axioms JsProof.Test262.GlobalBridge.simple
#print axioms JsProof.Test262.GlobalBridge.property
#print axioms JsProof.Test262.GlobalBridge.enumerable
#print axioms JsProof.Test262.GlobalBridge.dataProperty
#print axioms JsProof.Test262.GlobalBridge.fnField
#print axioms JsProof.Test262.GlobalBridge.accessor
#print axioms JsProof.Test262.GlobalBridge.descriptors
#print axioms JsProof.Test262.GlobalBridge.parse
#print axioms JsProof.Test262.GlobalBridge.Pass
#print axioms JsProof.Test262.GlobalBridge.verified
#print axioms JsProof.Test262.GlobalBridge.Pass.replay
