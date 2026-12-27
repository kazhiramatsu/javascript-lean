import Test262ModuleGlobalProbe
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleGlobal.Controls

theorem hostOnce : probe [⟨"./root.js",r#"import './a.js'; import {} from './a.js'; var g=fnGlobalObject(); assert.sameValue(g.seen,3);"#⟩, ⟨"./a.js",r#"var g=Function("return this;")(); if(g.seen){throw new Error('twice');} g.seen=3; if(g.seen !== 3){throw new Error('absent');}"#⟩] = some true := by kernel_rfl

theorem hostOnceWrong : probe [⟨"./root.js",r#"import './a.js'; import {} from './a.js'; var g=fnGlobalObject(); assert.sameValue(g.seen,0);"#⟩, ⟨"./a.js",r#"var g=Function("return this;")(); if(g.seen){throw new Error('twice');} g.seen=3; if(g.seen !== 3){throw new Error('absent');}"#⟩] = some false := by kernel_rfl

theorem hostTdz : probe [⟨"./root.js",r#"var g=fnGlobalObject(); assert.throws(ReferenceError,function(){typeof foo;}); const foo=12; assert.throws(TypeError,function(){foo=null;}); assert.sameValue(foo,12);"#⟩] = some true := by kernel_rfl

theorem hostTdzWrong : probe [⟨"./root.js",r#"var g=fnGlobalObject(); assert.throws(ReferenceError,function(){typeof foo;}); const foo=12; assert.throws(TypeError,function(){foo=null;}); assert.sameValue(foo,null);"#⟩] = some false := by kernel_rfl

theorem hostFor : probe [⟨"./root.js",r#"var g=fnGlobalObject(); assert.sameValue(step,undefined); for(var step='start';false;){} assert.sameValue(g.step,undefined); assert.sameValue(step,'start');"#⟩] = some true := by kernel_rfl

theorem hostForWrong : probe [⟨"./root.js",r#"var g=fnGlobalObject(); assert.sameValue(step,undefined); for(var step='start';false;){} assert.sameValue(g.step,undefined); assert.sameValue(step,undefined);"#⟩] = some false := by kernel_rfl

theorem hostFunction : probe [⟨"./root.js",r#"var g=fnGlobalObject(); assert.sameValue(f(),2); function f(){return 2;} assert.sameValue(g.f,undefined);"#⟩] = some true := by kernel_rfl

theorem hostFunctionWrong : probe [⟨"./root.js",r#"var g=fnGlobalObject(); assert.sameValue(f(),2); function f(){return 2;} assert.sameValue(g.f,2);"#⟩] = some false := by kernel_rfl

theorem hostEarlyWrite : probe [⟨"./root.js",r#"var g=fnGlobalObject(); g.value=1; const value=2; assert.sameValue(g.value,1); assert.sameValue(value,2);"#⟩] = some true := by kernel_rfl

theorem hostEarlyWriteWrong : probe [⟨"./root.js",r#"var g=fnGlobalObject(); g.value=1; const value=2; assert.sameValue(g.value,1); assert.sameValue(value,1);"#⟩] = some false := by kernel_rfl

theorem hostGenerator : probe [⟨"./root.js",r#"var g=fnGlobalObject(); assert.sameValue(g.nextValue,undefined); function* nextValue(){return 4;} assert.sameValue(nextValue().next().value,4);"#⟩] = some true := by kernel_rfl

theorem hostGeneratorWrong : probe [⟨"./root.js",r#"var g=fnGlobalObject(); assert.sameValue(g.nextValue,undefined); function* nextValue(){return 4;} assert.sameValue(nextValue().next().value,5);"#⟩] = some false := by kernel_rfl

theorem hostShadow : probe [⟨"./root.js",r#"import {x as other} from './a.js'; var g=fnGlobalObject(); var x=7; assert.sameValue(other,2); assert.sameValue(x,7); assert.sameValue(g.x,5);"#⟩, ⟨"./a.js",r#"Function("return this;")().x=5; export var x=2;"#⟩] = some true := by kernel_rfl

theorem hostShadowWrong : probe [⟨"./root.js",r#"import {x as other} from './a.js'; var g=fnGlobalObject(); var x=7; assert.sameValue(other,2); assert.sameValue(x,7); assert.sameValue(g.x,7);"#⟩, ⟨"./a.js",r#"Function("return this;")().x=5; export var x=2;"#⟩] = some false := by kernel_rfl

theorem hostCreate : probe [⟨"./root.js",r#"var g=fnGlobalObject(); g.value=undefined; assert.sameValue(g.value,undefined); g.value='a'; g.value+='b'; assert.sameValue(g.value,'ab');"#⟩] = some true := by kernel_rfl

theorem hostCreateWrong : probe [⟨"./root.js",r#"var g=fnGlobalObject(); g.value=undefined; assert.sameValue(g.value,undefined); g.value='a'; g.value+='b'; assert.sameValue(g.value,'ba');"#⟩] = some false := by kernel_rfl

theorem hostHoistedClass : probe [⟨"./root.js",r#"var g=fnGlobalObject(); assert.throws(ReferenceError,function(){typeof A;}); class A{} assert.sameValue(Object.getOwnPropertyDescriptor(g,'A'),undefined); assert.sameValue(typeof A,'function');"#⟩] = some true := by kernel_rfl

theorem hostHoistedClassWrong : probe [⟨"./root.js",r#"var g=fnGlobalObject(); assert.throws(ReferenceError,function(){typeof A;}); class A{} assert.sameValue(Object.getOwnPropertyDescriptor(g,'A'),undefined); assert.sameValue(typeof A,'undefined');"#⟩] = some false := by kernel_rfl

theorem hostAcross : probe [⟨"./root.js",r#"import {g} from './a.js'; g.x=6; assert.sameValue(fnGlobalObject().x,6);"#⟩, ⟨"./a.js",r#"var g=Function("return this;")(); export {g};"#⟩] = some true := by kernel_rfl

theorem hostAcrossWrong : probe [⟨"./root.js",r#"import {g} from './a.js'; g.x=6; assert.sameValue(fnGlobalObject().x,0);"#⟩, ⟨"./a.js",r#"var g=Function("return this;")(); export {g};"#⟩] = some false := by kernel_rfl

end JsProof.Test262.ModuleGlobal.Controls

#print axioms JsProof.Test262.ModuleGlobal.Controls.hostOnce
#print axioms JsProof.Test262.ModuleGlobal.Controls.hostOnceWrong
#print axioms JsProof.Test262.ModuleGlobal.Controls.hostTdz
#print axioms JsProof.Test262.ModuleGlobal.Controls.hostTdzWrong
#print axioms JsProof.Test262.ModuleGlobal.Controls.hostFor
#print axioms JsProof.Test262.ModuleGlobal.Controls.hostForWrong
#print axioms JsProof.Test262.ModuleGlobal.Controls.hostFunction
#print axioms JsProof.Test262.ModuleGlobal.Controls.hostFunctionWrong
#print axioms JsProof.Test262.ModuleGlobal.Controls.hostEarlyWrite
#print axioms JsProof.Test262.ModuleGlobal.Controls.hostEarlyWriteWrong
#print axioms JsProof.Test262.ModuleGlobal.Controls.hostGenerator
#print axioms JsProof.Test262.ModuleGlobal.Controls.hostGeneratorWrong
#print axioms JsProof.Test262.ModuleGlobal.Controls.hostShadow
#print axioms JsProof.Test262.ModuleGlobal.Controls.hostShadowWrong
#print axioms JsProof.Test262.ModuleGlobal.Controls.hostCreate
#print axioms JsProof.Test262.ModuleGlobal.Controls.hostCreateWrong
#print axioms JsProof.Test262.ModuleGlobal.Controls.hostHoistedClass
#print axioms JsProof.Test262.ModuleGlobal.Controls.hostHoistedClassWrong
#print axioms JsProof.Test262.ModuleGlobal.Controls.hostAcross
#print axioms JsProof.Test262.ModuleGlobal.Controls.hostAcrossWrong
