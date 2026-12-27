import Test262ModuleMetaPass
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleMeta.Controls

theorem metaCallFails : probe [⟨"./root.js",r#"assert.throws(TypeError,function(){import.meta();});"#⟩] = some true := by kernel_rfl

theorem metaCallFailsWrong : probe [⟨"./root.js",r#"assert.throws(SyntaxError,function(){import.meta();});"#⟩] = some false := by kernel_rfl

theorem metaConstructFails : probe [⟨"./root.js",r#"assert.throws(TypeError,function(){new import.meta();});"#⟩] = some true := by kernel_rfl

theorem metaConstructFailsWrong : probe [⟨"./root.js",r#"assert.throws(SyntaxError,function(){new import.meta();});"#⟩] = some false := by kernel_rfl

theorem metaDirectFails : probe [⟨"./root.js",r#"assert.throws(SyntaxError,function(){eval('import.meta');});"#⟩] = some true := by kernel_rfl

theorem metaDirectFailsWrong : probe [⟨"./root.js",r#"assert.throws(TypeError,function(){eval('import.meta');});"#⟩] = some false := by kernel_rfl

theorem metaIndirectFails : probe [⟨"./root.js",r#"assert.throws(SyntaxError,function(){(0,eval)('import.meta;');});"#⟩] = some true := by kernel_rfl

theorem metaIndirectFailsWrong : probe [⟨"./root.js",r#"assert.throws(TypeError,function(){(0,eval)('import.meta;');});"#⟩] = some false := by kernel_rfl

theorem metaWritable : probe [⟨"./root.js",r#"import.meta.x=3; Object.seal(import.meta); import.meta.x=5; assert.sameValue(import.meta.x,5);"#⟩] = some true := by kernel_rfl

theorem metaWritableWrong : probe [⟨"./root.js",r#"import.meta.x=3; Object.seal(import.meta); import.meta.x=5; assert.sameValue(import.meta.x,3);"#⟩] = some false := by kernel_rfl

theorem metaFreeze : probe [⟨"./root.js",r#"import.meta.x=3; Object.freeze(import.meta); assert.sameValue(Object.isFrozen(import.meta),true);"#⟩] = some true := by kernel_rfl

theorem metaFreezeWrong : probe [⟨"./root.js",r#"import.meta.x=3; Object.freeze(import.meta); assert.sameValue(Object.isFrozen(import.meta),false);"#⟩] = some false := by kernel_rfl

theorem metaDeclaring : probe [⟨"./root.js",r#"import {get as read, x} from './a.mjs'; assert.sameValue(read(),x);"#⟩, ⟨"./a.mjs",r#"export var x=import.meta; export function get(){return import.meta;}"#⟩] = some true := by kernel_rfl

theorem metaDeclaringWrong : probe [⟨"./root.js",r#"import {get as read, x} from './a.mjs'; assert.sameValue(read(),import.meta);"#⟩, ⟨"./a.mjs",r#"export var x=import.meta; export function get(){return import.meta;}"#⟩] = some false := by kernel_rfl

theorem metaSeparate : probe [⟨"./root.js",r#"import {x} from './a.js'; assert.notSameValue(x,import.meta);"#⟩, ⟨"./a.js",r#"export var x=import.meta;"#⟩] = some true := by kernel_rfl

theorem metaSeparateWrong : probe [⟨"./root.js",r#"import {x} from './a.js'; assert.sameValue(x,import.meta);"#⟩, ⟨"./a.js",r#"export var x=import.meta;"#⟩] = some false := by kernel_rfl

theorem metaShared : probe [⟨"./root.js",r#"import {x} from './a.js'; import {get} from './b.js'; assert.sameValue(get(),x);"#⟩, ⟨"./a.js",r#"export var x=import.meta; export function get(){return import.meta;}"#⟩, ⟨"./b.js",r#"export {get} from './a.js';"#⟩] = some true := by kernel_rfl

theorem metaSharedWrong : probe [⟨"./root.js",r#"import {x} from './a.js'; import {get} from './b.js'; assert.sameValue(get(),import.meta);"#⟩, ⟨"./a.js",r#"export var x=import.meta; export function get(){return import.meta;}"#⟩, ⟨"./b.js",r#"export {get} from './a.js';"#⟩] = some false := by kernel_rfl

theorem metaSkipBlock : probe [⟨"./root.js",r#"Object.preventExtensions(import.meta); if(Object.isExtensible(import.meta)){var p={};} assert.sameValue(p,undefined);"#⟩] = some true := by kernel_rfl

theorem metaSkipBlockWrong : probe [⟨"./root.js",r#"Object.preventExtensions(import.meta); if(Object.isExtensible(import.meta)){var p={};} assert.sameValue(p,null);"#⟩] = some false := by kernel_rfl

end JsProof.Test262.ModuleMeta.Controls

#print axioms JsProof.Test262.ModuleMeta.Controls.metaCallFails
#print axioms JsProof.Test262.ModuleMeta.Controls.metaCallFailsWrong
#print axioms JsProof.Test262.ModuleMeta.Controls.metaConstructFails
#print axioms JsProof.Test262.ModuleMeta.Controls.metaConstructFailsWrong
#print axioms JsProof.Test262.ModuleMeta.Controls.metaDirectFails
#print axioms JsProof.Test262.ModuleMeta.Controls.metaDirectFailsWrong
#print axioms JsProof.Test262.ModuleMeta.Controls.metaIndirectFails
#print axioms JsProof.Test262.ModuleMeta.Controls.metaIndirectFailsWrong
#print axioms JsProof.Test262.ModuleMeta.Controls.metaWritable
#print axioms JsProof.Test262.ModuleMeta.Controls.metaWritableWrong
#print axioms JsProof.Test262.ModuleMeta.Controls.metaFreeze
#print axioms JsProof.Test262.ModuleMeta.Controls.metaFreezeWrong
#print axioms JsProof.Test262.ModuleMeta.Controls.metaDeclaring
#print axioms JsProof.Test262.ModuleMeta.Controls.metaDeclaringWrong
#print axioms JsProof.Test262.ModuleMeta.Controls.metaSeparate
#print axioms JsProof.Test262.ModuleMeta.Controls.metaSeparateWrong
#print axioms JsProof.Test262.ModuleMeta.Controls.metaShared
#print axioms JsProof.Test262.ModuleMeta.Controls.metaSharedWrong
#print axioms JsProof.Test262.ModuleMeta.Controls.metaSkipBlock
#print axioms JsProof.Test262.ModuleMeta.Controls.metaSkipBlockWrong
