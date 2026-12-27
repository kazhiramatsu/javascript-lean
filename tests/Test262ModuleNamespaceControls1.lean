import Test262ModuleNamespaceProbe
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleNamespace.Controls

theorem exportDelete : probe [⟨"./root.js",r#"import * as ns from './root.js'; export let x=1; assert.sameValue(Reflect.deleteProperty(ns,'x'),false);"#⟩] = some true := by kernel_rfl

theorem exportDeleteWrong : probe [⟨"./root.js",r#"import * as ns from './root.js'; export let x=1; assert.sameValue(Reflect.deleteProperty(ns,'x'),true);"#⟩] = some false := by kernel_rfl

theorem deleteAbsent : probe [⟨"./root.js",r#"import * as ns from './root.js'; export let x=1; assert.sameValue(delete ns.no,true);"#⟩] = some true := by kernel_rfl

theorem deleteAbsentWrong : probe [⟨"./root.js",r#"import * as ns from './root.js'; export let x=1; assert.sameValue(delete ns.no,false);"#⟩] = some false := by kernel_rfl

theorem strictDelete : probe [⟨"./root.js",r#"import * as ns from './root.js'; export let x=1; assert.throws(TypeError,function(){delete ns.x;});"#⟩] = some true := by kernel_rfl

theorem strictDeleteWrong : probe [⟨"./root.js",r#"import * as ns from './root.js'; export let x=1; assert.throws(ReferenceError,function(){delete ns.x;});"#⟩] = some false := by kernel_rfl

theorem strictWrite : probe [⟨"./root.js",r#"import * as ns from './root.js'; export let x=1; assert.throws(TypeError,function(){ns.x=1;});"#⟩] = some true := by kernel_rfl

theorem strictWriteWrong : probe [⟨"./root.js",r#"import * as ns from './root.js'; export let x=1; assert.throws(ReferenceError,function(){ns.x=1;});"#⟩] = some false := by kernel_rfl

theorem reflectSet : probe [⟨"./root.js",r#"import * as ns from './root.js'; export let x=1; assert.sameValue(Reflect.set(ns,'x',1),false);"#⟩] = some true := by kernel_rfl

theorem reflectSetWrong : probe [⟨"./root.js",r#"import * as ns from './root.js'; export let x=1; assert.sameValue(Reflect.set(ns,'x',1),true);"#⟩] = some false := by kernel_rfl

theorem writeFlag : probe [⟨"./root.js",r#"import * as ns from './root.js'; export let x=1; var d=Object.getOwnPropertyDescriptor(ns,'x'); assert.sameValue(d.writable,true);"#⟩] = some true := by kernel_rfl

theorem writeFlagWrong : probe [⟨"./root.js",r#"import * as ns from './root.js'; export let x=1; var d=Object.getOwnPropertyDescriptor(ns,'x'); assert.sameValue(d.writable,false);"#⟩] = some false := by kernel_rfl

theorem sameDefinition : probe [⟨"./root.js",r#"import * as ns from './root.js'; export let x=1; assert.sameValue(Reflect.defineProperty(ns,'x',{value:1}),true);"#⟩] = some true := by kernel_rfl

theorem sameDefinitionWrong : probe [⟨"./root.js",r#"import * as ns from './root.js'; export let x=1; assert.sameValue(Reflect.defineProperty(ns,'x',{value:1}),false);"#⟩] = some false := by kernel_rfl

theorem otherDefinition : probe [⟨"./root.js",r#"import * as ns from './root.js'; export let x=1; assert.sameValue(Reflect.defineProperty(ns,'x',{value:2}),false);"#⟩] = some true := by kernel_rfl

theorem otherDefinitionWrong : probe [⟨"./root.js",r#"import * as ns from './root.js'; export let x=1; assert.sameValue(Reflect.defineProperty(ns,'x',{value:2}),true);"#⟩] = some false := by kernel_rfl

theorem refuseFlag : probe [⟨"./root.js",r#"import * as ns from './root.js'; export let x=1; assert.sameValue(Reflect.defineProperty(ns,'x',{writable:false}),false);"#⟩] = some true := by kernel_rfl

theorem refuseFlagWrong : probe [⟨"./root.js",r#"import * as ns from './root.js'; export let x=1; assert.sameValue(Reflect.defineProperty(ns,'x',{writable:false}),true);"#⟩] = some false := by kernel_rfl

theorem noExtension : probe [⟨"./root.js",r#"import * as ns from './root.js'; assert.sameValue(Reflect.defineProperty(ns,'missing',{}),false);"#⟩] = some true := by kernel_rfl

theorem noExtensionWrong : probe [⟨"./root.js",r#"import * as ns from './root.js'; assert.sameValue(Reflect.defineProperty(ns,'missing',{}),true);"#⟩] = some false := by kernel_rfl

end JsProof.Test262.ModuleNamespace.Controls

#print axioms JsProof.Test262.ModuleNamespace.Controls.exportDelete
#print axioms JsProof.Test262.ModuleNamespace.Controls.exportDeleteWrong
#print axioms JsProof.Test262.ModuleNamespace.Controls.deleteAbsent
#print axioms JsProof.Test262.ModuleNamespace.Controls.deleteAbsentWrong
#print axioms JsProof.Test262.ModuleNamespace.Controls.strictDelete
#print axioms JsProof.Test262.ModuleNamespace.Controls.strictDeleteWrong
#print axioms JsProof.Test262.ModuleNamespace.Controls.strictWrite
#print axioms JsProof.Test262.ModuleNamespace.Controls.strictWriteWrong
#print axioms JsProof.Test262.ModuleNamespace.Controls.reflectSet
#print axioms JsProof.Test262.ModuleNamespace.Controls.reflectSetWrong
#print axioms JsProof.Test262.ModuleNamespace.Controls.writeFlag
#print axioms JsProof.Test262.ModuleNamespace.Controls.writeFlagWrong
#print axioms JsProof.Test262.ModuleNamespace.Controls.sameDefinition
#print axioms JsProof.Test262.ModuleNamespace.Controls.sameDefinitionWrong
#print axioms JsProof.Test262.ModuleNamespace.Controls.otherDefinition
#print axioms JsProof.Test262.ModuleNamespace.Controls.otherDefinitionWrong
#print axioms JsProof.Test262.ModuleNamespace.Controls.refuseFlag
#print axioms JsProof.Test262.ModuleNamespace.Controls.refuseFlagWrong
#print axioms JsProof.Test262.ModuleNamespace.Controls.noExtension
#print axioms JsProof.Test262.ModuleNamespace.Controls.noExtensionWrong
