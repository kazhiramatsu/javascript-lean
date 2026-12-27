import Test262ModuleImportSpace
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleImportSpace.Controls0

def probe := ModuleImportSpace.probe .module

theorem spaceLocal : probe [⟨"./root.js",r#"import('./lib.js').then(s=>{assert.sameValue(s.x,7);}).then($DONE,$DONE).catch($DONE);"#⟩, ⟨"./lib.js",r#"export const x=7;"#⟩] = some true := by kernel_rfl
theorem spaceLocalWrong : probe [⟨"./root.js",r#"import('./lib.js').then(s=>{assert.sameValue(s.x,8);}).then($DONE,$DONE).catch($DONE);"#⟩, ⟨"./lib.js",r#"export const x=7;"#⟩] = some false := by kernel_rfl
theorem spaceReexport : probe [⟨"./root.js",r#"async function run(){const s=await import('./lib.js');assert.sameValue(s.other,8);} run().then($DONE,$DONE).catch($DONE);"#⟩, ⟨"./lib.js",r#"export {x as other} from './dep.js';"#⟩, ⟨"./dep.js",r#"export var x=8;"#⟩] = some true := by kernel_rfl
theorem spaceReexportWrong : probe [⟨"./root.js",r#"async function run(){const s=await import('./lib.js');assert.sameValue(s.other,7);} run().then($DONE,$DONE).catch($DONE);"#⟩, ⟨"./lib.js",r#"export {x as other} from './dep.js';"#⟩, ⟨"./dep.js",r#"export var x=8;"#⟩] = some false := by kernel_rfl
theorem spaceDescriptor : probe [⟨"./root.js",r#"import('./lib.js').then(s=>{var d=Object.getOwnPropertyDescriptor(s,'x');assert.sameValue(d.writable,true);}).then($DONE,$DONE).catch($DONE);"#⟩, ⟨"./lib.js",r#"export const x=7;"#⟩] = some true := by kernel_rfl
theorem spaceDescriptorWrong : probe [⟨"./root.js",r#"import('./lib.js').then(s=>{var d=Object.getOwnPropertyDescriptor(s,'x');assert.sameValue(d.writable,false);}).then($DONE,$DONE).catch($DONE);"#⟩, ⟨"./lib.js",r#"export const x=7;"#⟩] = some false := by kernel_rfl
theorem spaceNull : probe [⟨"./root.js",r#"async function run(){const s=await import('./lib.js');assert.sameValue(Object.getPrototypeOf(s),null);} run().then($DONE,$DONE).catch($DONE);"#⟩, ⟨"./lib.js",r#"export const x=7;"#⟩] = some true := by kernel_rfl
theorem spaceNullWrong : probe [⟨"./root.js",r#"async function run(){const s=await import('./lib.js');assert.sameValue(Object.getPrototypeOf(s),undefined);} run().then($DONE,$DONE).catch($DONE);"#⟩, ⟨"./lib.js",r#"export const x=7;"#⟩] = some false := by kernel_rfl
theorem spaceReflect : probe [⟨"./root.js",r#"import('./lib.js').then(s=>{assert.sameValue(Reflect.set(s,'x',7),false);}).then($DONE,$DONE).catch($DONE);"#⟩, ⟨"./lib.js",r#"export const x=7;"#⟩] = some true := by kernel_rfl
theorem spaceReflectWrong : probe [⟨"./root.js",r#"import('./lib.js').then(s=>{assert.sameValue(Reflect.set(s,'x',7),true);}).then($DONE,$DONE).catch($DONE);"#⟩, ⟨"./lib.js",r#"export const x=7;"#⟩] = some false := by kernel_rfl
theorem spaceStrictSet : probe [⟨"./root.js",r#"async function run(){const s=await import('./lib.js');assert.throws(TypeError,function(){s.x=7;});assert.sameValue(s.x,7);} run().then($DONE,$DONE).catch($DONE);"#⟩, ⟨"./lib.js",r#"export const x=7;"#⟩] = some true := by kernel_rfl
theorem spaceStrictSetWrong : probe [⟨"./root.js",r#"async function run(){const s=await import('./lib.js');assert.throws(TypeError,function(){s.x=7;});assert.sameValue(s.x,9);} run().then($DONE,$DONE).catch($DONE);"#⟩, ⟨"./lib.js",r#"export const x=7;"#⟩] = some false := by kernel_rfl
theorem spaceStrictDelete : probe [⟨"./root.js",r#"import('./lib.js').then(s=>{assert.throws(TypeError,function(){delete s.x;});assert.sameValue(Reflect.deleteProperty(s,'x'),false);}).then($DONE,$DONE).catch($DONE);"#⟩, ⟨"./lib.js",r#"export const x=7;"#⟩] = some true := by kernel_rfl
theorem spaceStrictDeleteWrong : probe [⟨"./root.js",r#"import('./lib.js').then(s=>{assert.throws(TypeError,function(){delete s.x;});assert.sameValue(Reflect.deleteProperty(s,'x'),true);}).then($DONE,$DONE).catch($DONE);"#⟩, ⟨"./lib.js",r#"export const x=7;"#⟩] = some false := by kernel_rfl
theorem spaceMissingDelete : probe [⟨"./root.js",r#"async function run(){const s=await import('./lib.js');assert.sameValue(delete s.bad,true);} run().then($DONE,$DONE).catch($DONE);"#⟩, ⟨"./lib.js",r#"export const x=7;"#⟩] = some true := by kernel_rfl
theorem spaceMissingDeleteWrong : probe [⟨"./root.js",r#"async function run(){const s=await import('./lib.js');assert.sameValue(delete s.bad,false);} run().then($DONE,$DONE).catch($DONE);"#⟩, ⟨"./lib.js",r#"export const x=7;"#⟩] = some false := by kernel_rfl
theorem spaceSymbol : probe [⟨"./root.js",r#"import('./lib.js').then(s=>{assert.sameValue(s[Symbol.toStringTag],'Module');}).then($DONE,$DONE).catch($DONE);"#⟩, ⟨"./lib.js",r#"export const x=7;"#⟩] = some true := by kernel_rfl
theorem spaceSymbolWrong : probe [⟨"./root.js",r#"import('./lib.js').then(s=>{assert.sameValue(s[Symbol.toStringTag],'Object');}).then($DONE,$DONE).catch($DONE);"#⟩, ⟨"./lib.js",r#"export const x=7;"#⟩] = some false := by kernel_rfl
theorem spaceNested : probe [⟨"./root.js",r#"async function run(){const s=await import('./lib.js');var d=Object.getOwnPropertyDescriptor(s.inner,'default');assert.sameValue(d.value,12);} run().then($DONE,$DONE).catch($DONE);"#⟩, ⟨"./lib.js",r#"export * as inner from './dep.js';"#⟩, ⟨"./dep.js",r#"export default 12;"#⟩] = some true := by kernel_rfl
theorem spaceNestedWrong : probe [⟨"./root.js",r#"async function run(){const s=await import('./lib.js');var d=Object.getOwnPropertyDescriptor(s.inner,'default');assert.sameValue(d.value,11);} run().then($DONE,$DONE).catch($DONE);"#⟩, ⟨"./lib.js",r#"export * as inner from './dep.js';"#⟩, ⟨"./dep.js",r#"export default 12;"#⟩] = some false := by kernel_rfl

#print axioms JsProof.Test262.ModuleImportSpace.Controls0.spaceLocal
#print axioms JsProof.Test262.ModuleImportSpace.Controls0.spaceLocalWrong
#print axioms JsProof.Test262.ModuleImportSpace.Controls0.spaceReexport
#print axioms JsProof.Test262.ModuleImportSpace.Controls0.spaceReexportWrong
#print axioms JsProof.Test262.ModuleImportSpace.Controls0.spaceDescriptor
#print axioms JsProof.Test262.ModuleImportSpace.Controls0.spaceDescriptorWrong
#print axioms JsProof.Test262.ModuleImportSpace.Controls0.spaceNull
#print axioms JsProof.Test262.ModuleImportSpace.Controls0.spaceNullWrong
#print axioms JsProof.Test262.ModuleImportSpace.Controls0.spaceReflect
#print axioms JsProof.Test262.ModuleImportSpace.Controls0.spaceReflectWrong
#print axioms JsProof.Test262.ModuleImportSpace.Controls0.spaceStrictSet
#print axioms JsProof.Test262.ModuleImportSpace.Controls0.spaceStrictSetWrong
#print axioms JsProof.Test262.ModuleImportSpace.Controls0.spaceStrictDelete
#print axioms JsProof.Test262.ModuleImportSpace.Controls0.spaceStrictDeleteWrong
#print axioms JsProof.Test262.ModuleImportSpace.Controls0.spaceMissingDelete
#print axioms JsProof.Test262.ModuleImportSpace.Controls0.spaceMissingDeleteWrong
#print axioms JsProof.Test262.ModuleImportSpace.Controls0.spaceSymbol
#print axioms JsProof.Test262.ModuleImportSpace.Controls0.spaceSymbolWrong
#print axioms JsProof.Test262.ModuleImportSpace.Controls0.spaceNested
#print axioms JsProof.Test262.ModuleImportSpace.Controls0.spaceNestedWrong

end JsProof.Test262.ModuleImportSpace.Controls0
