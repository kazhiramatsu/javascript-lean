import Test262ModuleImportSpace
import Test262Reflexivity

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleImportSpace.Boundary

theorem sloppySet : ModuleImportSpace.probe (.script false) [⟨"./root.js",r#"import('./lib.js').then(s=>{assert.sameValue(s.x=3,3);}).then($DONE,$DONE).catch($DONE);"#⟩, ⟨"./lib.js",r#"export const x=3;"#⟩] = some true := by kernel_rfl
theorem strictSet : ModuleImportSpace.probe (.script true) [⟨"./root.js",r#"import('./lib.js').then(s=>{assert.sameValue(s.x=3,3);}).then($DONE,$DONE).catch($DONE);"#⟩, ⟨"./lib.js",r#"export const x=3;"#⟩] = none := by kernel_rfl
theorem moduleSet : ModuleImportSpace.probe .module [⟨"./root.js",r#"import('./lib.js').then(s=>{assert.sameValue(s.x=3,3);}).then($DONE,$DONE).catch($DONE);"#⟩, ⟨"./lib.js",r#"export const x=3;"#⟩] = none := by kernel_rfl
theorem sloppyThrow : ModuleImportSpace.probe (.script false) [⟨"./root.js",r#"import('./lib.js').then(s=>{assert.throws(TypeError,function(){s.x=3;});}).then($DONE,$DONE).catch($DONE);"#⟩, ⟨"./lib.js",r#"export const x=3;"#⟩] = some false := by kernel_rfl
theorem strictThrow : ModuleImportSpace.probe (.script true) [⟨"./root.js",r#"import('./lib.js').then(s=>{assert.throws(TypeError,function(){s.x=3;});}).then($DONE,$DONE).catch($DONE);"#⟩, ⟨"./lib.js",r#"export const x=3;"#⟩] = some true := by kernel_rfl
theorem deleteSloppy : ModuleImportSpace.probe (.script false) [⟨"./root.js",r#"async function start(){const s=await import('./lib.js');assert.sameValue(delete s.x,false);} start().then($DONE,$DONE).catch($DONE);"#⟩, ⟨"./lib.js",r#"export const x=3;"#⟩] = some true := by kernel_rfl
theorem deleteStrict : ModuleImportSpace.probe (.script true) [⟨"./root.js",r#"async function start(){const s=await import('./lib.js');assert.sameValue(delete s.x,false);} start().then($DONE,$DONE).catch($DONE);"#⟩, ⟨"./lib.js",r#"export const x=3;"#⟩] = none := by kernel_rfl
theorem deleteModule : ModuleImportSpace.probe .module [⟨"./root.js",r#"async function start(){const s=await import('./lib.js');assert.sameValue(delete s.x,false);} start().then($DONE,$DONE).catch($DONE);"#⟩, ⟨"./lib.js",r#"export const x=3;"#⟩] = none := by kernel_rfl
theorem reflectStrict : ModuleImportSpace.probe (.script true) [⟨"./root.js",r#"import('./lib.js').then(s=>{assert.sameValue(Reflect.set(s,'x',3),false);}).then($DONE,$DONE).catch($DONE);"#⟩, ⟨"./lib.js",r#"export const x=3;"#⟩] = some true := by kernel_rfl
theorem wrongTagRhs : ModuleImportSpace.probe (.script false) [⟨"./root.js",r#"import('./lib.js').then(s=>{assert.sameValue(s[Symbol.toStringTag]=other[Symbol.toStringTag],'Module');}).then($DONE,$DONE).catch($DONE);"#⟩, ⟨"./lib.js",r#"export const x=3;"#⟩] = none := by kernel_rfl
theorem shadowParam : ModuleImportSpace.probe .module [⟨"./root.js",r#"import('./lib.js').then(s=>{var s;assert.sameValue(s.x,3);}).then($DONE,$DONE).catch($DONE);"#⟩, ⟨"./lib.js",r#"export const x=3;"#⟩] = none := by kernel_rfl
theorem shadowHelper : ModuleImportSpace.probe .module [⟨"./root.js",r#"import('./lib.js').then(s=>{var assert;assert.sameValue(s.x,3);}).then($DONE,$DONE).catch($DONE);"#⟩, ⟨"./lib.js",r#"export const x=3;"#⟩] = none := by kernel_rfl
theorem shadowDone : ModuleImportSpace.probe .module [⟨"./root.js",r#"import('./lib.js').then(s=>{var $DONE;assert.sameValue(s.x,3);}).then($DONE,$DONE).catch($DONE);"#⟩, ⟨"./lib.js",r#"export const x=3;"#⟩] = none := by kernel_rfl
theorem silent : ModuleImportSpace.probe (.script false) [⟨"./root.js",r#"async function start(){const s=await import('./lib.js');} start().then($DONE,$DONE).catch($DONE);"#⟩, ⟨"./lib.js",r#"export const x=3;"#⟩] = none := by kernel_rfl
theorem badArrow : ModuleImportSpace.probe (.script true) [⟨"./root.js",r#"import('./lib.js').then(s++{assert.sameValue(s.x,3);}).then($DONE,$DONE).catch($DONE);"#⟩, ⟨"./lib.js",r#"export const x=3;"#⟩] = none := by kernel_rfl
theorem lineArrow : ModuleImportSpace.probe (.script false) [⟨"./root.js",r#"import('./lib.js').then(s
=>{assert.sameValue(s.x,3);}).then($DONE,$DONE).catch($DONE);"#⟩, ⟨"./lib.js",r#"export const x=3;"#⟩] = none := by kernel_rfl
theorem trailing : ModuleImportSpace.probe .module [⟨"./root.js",r#"import('./lib.js').then(s=>{assert.sameValue(s.x,3);}).then($DONE,$DONE).catch($DONE);;"#⟩, ⟨"./lib.js",r#"export const x=3;"#⟩] = none := by kernel_rfl
theorem missingDone : ModuleImportSpace.probe .module [⟨"./root.js",r#"import('./lib.js').then(s=>{assert.sameValue(s.x,3);}).catch($DONE);"#⟩, ⟨"./lib.js",r#"export const x=3;"#⟩] = none := by kernel_rfl
theorem wrongThen : ModuleImportSpace.probe (.script false) [⟨"./root.js",r#"import('./lib.js').catch(s=>{assert.sameValue(s.x,3);}).then($DONE,$DONE).catch($DONE);"#⟩, ⟨"./lib.js",r#"export const x=3;"#⟩] = none := by kernel_rfl
theorem lexicalThen : ModuleImportSpace.probe (.script false) [⟨"./root.js",r#"import('./lib.js').then(s=>{assert.sameValue(s.x,3);}).then($DONE,$DONE).catch($DONE);"#⟩, ⟨"./lib.js",r#"export const x=3;export const then=1;"#⟩] = none := by kernel_rfl
theorem unboundNested : ModuleImportSpace.probe .module [⟨"./root.js",r#"import('./lib.js').then(s=>{assert.sameValue(s.x,3);}).then($DONE,$DONE).catch($DONE);"#⟩, ⟨"./lib.js",r#"export {x} from './other.js';"#⟩] = none := by kernel_rfl
theorem extraFile : ModuleImportSpace.probe .module [⟨"./root.js",r#"import('./lib.js').then(s=>{assert.sameValue(s.x,3);}).then($DONE,$DONE).catch($DONE);"#⟩, ⟨"./lib.js",r#"export const x=3;"#⟩, ⟨"./extra.js",r#""#⟩] = none := by kernel_rfl
theorem unknownField : ModuleImportSpace.probe (.script false) [⟨"./root.js",r#"import('./lib.js').then(s=>{assert.sameValue(s.nope,undefined);}).then($DONE,$DONE).catch($DONE);"#⟩, ⟨"./lib.js",r#"export const x=3;"#⟩] = some true := by kernel_rfl
theorem badMessage : ModuleImportSpace.probe .module [⟨"./root.js",r#"import('./lib.js').then(s=>{for(const key of ['x']){assert.sameValue(Reflect.defineProperty(s,key,{}),true,`prefix ${other.toString()}`);}}).then($DONE,$DONE).catch($DONE);"#⟩, ⟨"./lib.js",r#"export const x=3;"#⟩] = none := by kernel_rfl
theorem keyMessage : ModuleImportSpace.probe .module [⟨"./root.js",r#"import('./lib.js').then(s=>{for(const key of ['x']){assert.sameValue(Reflect.defineProperty(s,key,{}),true,`prefix ${key.toString()}`);}}).then($DONE,$DONE).catch($DONE);"#⟩, ⟨"./lib.js",r#"export const x=3;"#⟩] = some true := by kernel_rfl
theorem templateSuffix : ModuleImportSpace.probe .module [⟨"./root.js",r#"import('./lib.js').then(s=>{for(const key of ['x']){assert.sameValue(Reflect.defineProperty(s,key,{}),true,`prefix ${key.toString()}!`);}}).then($DONE,$DONE).catch($DONE);"#⟩, ⟨"./lib.js",r#"export const x=3;"#⟩] = none := by kernel_rfl
theorem wrongGraph : ModuleImportSpace.probe .module [⟨"./root.js",r#"import('./lib.js').then(s=>{assert.sameValue(s.x,3);}).then($DONE,$DONE).catch($DONE);"#⟩] = none := by kernel_rfl
theorem htmlScript : ModuleImportSpace.probe (.script false) [⟨"./root.js",r#"<!--comment
import('./lib.js').then(s=>{assert.sameValue(s.x,3);}).then($DONE,$DONE).catch($DONE);"#⟩, ⟨"./lib.js",r#"export const x=3;"#⟩] = some true := by kernel_rfl
theorem htmlModule : ModuleImportSpace.probe .module [⟨"./root.js",r#"<!--comment
import('./lib.js').then(s=>{assert.sameValue(s.x,3);}).then($DONE,$DONE).catch($DONE);"#⟩, ⟨"./lib.js",r#"export const x=3;"#⟩] = none := by kernel_rfl

#print axioms JsProof.Test262.ModuleImportSpace.Boundary.sloppySet
#print axioms JsProof.Test262.ModuleImportSpace.Boundary.strictSet
#print axioms JsProof.Test262.ModuleImportSpace.Boundary.moduleSet
#print axioms JsProof.Test262.ModuleImportSpace.Boundary.sloppyThrow
#print axioms JsProof.Test262.ModuleImportSpace.Boundary.strictThrow
#print axioms JsProof.Test262.ModuleImportSpace.Boundary.deleteSloppy
#print axioms JsProof.Test262.ModuleImportSpace.Boundary.deleteStrict
#print axioms JsProof.Test262.ModuleImportSpace.Boundary.deleteModule
#print axioms JsProof.Test262.ModuleImportSpace.Boundary.reflectStrict
#print axioms JsProof.Test262.ModuleImportSpace.Boundary.wrongTagRhs
#print axioms JsProof.Test262.ModuleImportSpace.Boundary.shadowParam
#print axioms JsProof.Test262.ModuleImportSpace.Boundary.shadowHelper
#print axioms JsProof.Test262.ModuleImportSpace.Boundary.shadowDone
#print axioms JsProof.Test262.ModuleImportSpace.Boundary.silent
#print axioms JsProof.Test262.ModuleImportSpace.Boundary.badArrow
#print axioms JsProof.Test262.ModuleImportSpace.Boundary.lineArrow
#print axioms JsProof.Test262.ModuleImportSpace.Boundary.trailing
#print axioms JsProof.Test262.ModuleImportSpace.Boundary.missingDone
#print axioms JsProof.Test262.ModuleImportSpace.Boundary.wrongThen
#print axioms JsProof.Test262.ModuleImportSpace.Boundary.lexicalThen
#print axioms JsProof.Test262.ModuleImportSpace.Boundary.unboundNested
#print axioms JsProof.Test262.ModuleImportSpace.Boundary.extraFile
#print axioms JsProof.Test262.ModuleImportSpace.Boundary.unknownField
#print axioms JsProof.Test262.ModuleImportSpace.Boundary.badMessage
#print axioms JsProof.Test262.ModuleImportSpace.Boundary.keyMessage
#print axioms JsProof.Test262.ModuleImportSpace.Boundary.templateSuffix
#print axioms JsProof.Test262.ModuleImportSpace.Boundary.wrongGraph
#print axioms JsProof.Test262.ModuleImportSpace.Boundary.htmlScript
#print axioms JsProof.Test262.ModuleImportSpace.Boundary.htmlModule

end JsProof.Test262.ModuleImportSpace.Boundary
