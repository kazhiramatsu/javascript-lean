import Test262ModuleGlobalPass
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleGlobal.Boundary

theorem reject_shadowAlias : check [⟨"./root.js",r##"var g=fnGlobalObject(); var fnGlobalObject;"##⟩] = false := by kernel_rfl

theorem reject_shadowObject : check [⟨"./root.js",r##"var g=fnGlobalObject(); assert.sameValue(Object.getOwnPropertyDescriptor(g,"x"),undefined); let Object=2;"##⟩] = false := by kernel_rfl

theorem reject_shadowFunc : check [⟨"./root.js",r##"var g=fnGlobalObject(); var h=Function("return this;")(); var Function; assert.sameValue(h,g);"##⟩] = false := by kernel_rfl

theorem reject_importShadow : check [⟨"./root.js",r##"import {foo as fnGlobalObject} from "./a.js"; var g=fnGlobalObject();"##⟩, ⟨"./a.js",r##"export function foo(){return 1;}"##⟩] = false := by kernel_rfl

theorem reject_noHost : check [⟨"./root.js",r##"assert.sameValue(1,1);"##⟩] = false := by kernel_rfl

theorem reject_invalidBody : check [⟨"./root.js",r##"var g=fnGlobalObject(); var h=Function("return 1;")(); assert.sameValue(h,1);"##⟩] = false := by kernel_rfl

theorem reject_strictBody : check [⟨"./root.js",r##"var g=fnGlobalObject(); var h=Function("'use strict';return this;")();"##⟩] = false := by kernel_rfl

theorem reject_getterAsData : check [⟨"./root.js",r##"var g=fnGlobalObject(); assert.sameValue(g.__proto__,undefined);"##⟩] = false := by kernel_rfl

theorem reject_protoWrite : check [⟨"./root.js",r##"var g=fnGlobalObject(); g.__proto__=null;"##⟩] = false := by kernel_rfl

theorem reject_inheritedWrite : check [⟨"./root.js",r##"var g=fnGlobalObject(); g.toString=undefined;"##⟩] = false := by kernel_rfl

theorem reject_builtinOwn : check [⟨"./root.js",r##"var g=fnGlobalObject(); assert.sameValue(Object.getOwnPropertyDescriptor(g,"Object"),undefined);"##⟩] = false := by kernel_rfl

theorem reject_badDesc : check [⟨"./root.js",r##"var g=fnGlobalObject(); assert.sameValue(Object.getOwnPropertyDescriptor(g,"fnGlobalObject"),undefined);"##⟩] = false := by kernel_rfl

theorem reject_helperPatch : check [⟨"./root.js",r##"var g=fnGlobalObject(); g.__globalObject=1;"##⟩] = false := by kernel_rfl

theorem reject_notGlobal : check [⟨"./root.js",r##"var g=fnGlobalObject(); g=null; assert.sameValue(g.x,undefined);"##⟩] = false := by kernel_rfl

theorem reject_missingCallback : check [⟨"./root.js",r##"fnGlobalObject().change();"##⟩] = false := by kernel_rfl

theorem reject_calleeThrows : check [⟨"./root.js",r##"import "./a.js"; fnGlobalObject().write();"##⟩, ⟨"./a.js",r##"const x=1; Function("return this;")().write=function(){x=2;};"##⟩] = false := by kernel_rfl

theorem reject_noUntaken : check [⟨"./root.js",r##"var g=fnGlobalObject(); if(g.x ! == 3){throw new Error("fail");}"##⟩] = false := by kernel_rfl

theorem reject_splitBang : check [⟨"./root.js",r##"var g=fnGlobalObject(); g.x=2; if(g.x ! /* gap */ === 2){throw new Error("fail");}"##⟩] = false := by kernel_rfl

theorem reject_badThrow : check [⟨"./root.js",r##"var g=fnGlobalObject(); if(g.x){throw/*
*/new Error("fail");}"##⟩] = false := by kernel_rfl

theorem reject_skipGuard : check [⟨"./root.js",r##"var g=fnGlobalObject(); g.x=1; if(g.x){throw new Error("twice");}"##⟩] = false := by kernel_rfl

theorem reject_falseGuard : check [⟨"./root.js",r##"var g=fnGlobalObject(); g.x=1; if(g.x!==2){throw new Error("wrong");}"##⟩] = false := by kernel_rfl

theorem reject_needsString : check [⟨"./root.js",r##"var g=fnGlobalObject(); g.x+="A";"##⟩] = false := by kernel_rfl

theorem reject_differentRealm : check [⟨"./root.js",r##"var g=fnGlobalObject(); assert.sameValue(Object.getOwnPropertyDescriptor(g,"x"),undefined); export * from "./missing.js";"##⟩] = false := by kernel_rfl

theorem reject_badLoop : check [⟨"./root.js",r##"var g=fnGlobalObject(); for(var x=null;true;){} assert.sameValue(x,null);"##⟩] = false := by kernel_rfl

theorem reject_body : check [⟨"./root.js",r##"var g=fnGlobalObject(); for(var x=null;false;){g.x=4;} assert.sameValue(x,null);"##⟩] = false := by kernel_rfl

theorem reject_extra : check [⟨"./root.js",r##"var g=fnGlobalObject(); g.x=1; assert.sameValue(g.x,1); drop();"##⟩] = false := by kernel_rfl

theorem reject_capturedFailure : check [⟨"./root.js",r##"var g=fnGlobalObject(); g.set=function(){value=2;}; g.set(); let value=1;"##⟩] = false := by kernel_rfl

theorem reject_sameFile : check [⟨"./root.js",r##"import "./a.js"; var g=fnGlobalObject();"##⟩, ⟨"./a.js",r##"var fnGlobalObject=1;"##⟩] = false := by kernel_rfl

theorem reject_legacyHoist : check [⟨"./root.js",r##"var g=fnGlobalObject(); var x=1; var x=2; assert.sameValue(g.x,undefined);"##⟩] = false := by kernel_rfl

end JsProof.Test262.ModuleGlobal.Boundary

#print axioms JsProof.Test262.ModuleGlobal.Boundary.reject_shadowAlias
#print axioms JsProof.Test262.ModuleGlobal.Boundary.reject_shadowObject
#print axioms JsProof.Test262.ModuleGlobal.Boundary.reject_shadowFunc
#print axioms JsProof.Test262.ModuleGlobal.Boundary.reject_importShadow
#print axioms JsProof.Test262.ModuleGlobal.Boundary.reject_noHost
#print axioms JsProof.Test262.ModuleGlobal.Boundary.reject_invalidBody
#print axioms JsProof.Test262.ModuleGlobal.Boundary.reject_strictBody
#print axioms JsProof.Test262.ModuleGlobal.Boundary.reject_getterAsData
#print axioms JsProof.Test262.ModuleGlobal.Boundary.reject_protoWrite
#print axioms JsProof.Test262.ModuleGlobal.Boundary.reject_inheritedWrite
#print axioms JsProof.Test262.ModuleGlobal.Boundary.reject_builtinOwn
#print axioms JsProof.Test262.ModuleGlobal.Boundary.reject_badDesc
#print axioms JsProof.Test262.ModuleGlobal.Boundary.reject_helperPatch
#print axioms JsProof.Test262.ModuleGlobal.Boundary.reject_notGlobal
#print axioms JsProof.Test262.ModuleGlobal.Boundary.reject_missingCallback
#print axioms JsProof.Test262.ModuleGlobal.Boundary.reject_calleeThrows
#print axioms JsProof.Test262.ModuleGlobal.Boundary.reject_noUntaken
#print axioms JsProof.Test262.ModuleGlobal.Boundary.reject_splitBang
#print axioms JsProof.Test262.ModuleGlobal.Boundary.reject_badThrow
#print axioms JsProof.Test262.ModuleGlobal.Boundary.reject_skipGuard
#print axioms JsProof.Test262.ModuleGlobal.Boundary.reject_falseGuard
#print axioms JsProof.Test262.ModuleGlobal.Boundary.reject_needsString
#print axioms JsProof.Test262.ModuleGlobal.Boundary.reject_differentRealm
#print axioms JsProof.Test262.ModuleGlobal.Boundary.reject_badLoop
#print axioms JsProof.Test262.ModuleGlobal.Boundary.reject_body
#print axioms JsProof.Test262.ModuleGlobal.Boundary.reject_extra
#print axioms JsProof.Test262.ModuleGlobal.Boundary.reject_capturedFailure
#print axioms JsProof.Test262.ModuleGlobal.Boundary.reject_sameFile
#print axioms JsProof.Test262.ModuleGlobal.Boundary.reject_legacyHoist
