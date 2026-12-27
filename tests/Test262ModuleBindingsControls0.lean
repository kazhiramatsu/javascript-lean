import Test262ModuleBindingsProbe
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleBindings.Controls0

theorem classAtLink : probe [⟨"./root.js",r#"assert.throws(ReferenceError,function(){typeof B;});import { B,results } from './lib.js';export class A{} assert.sameValue(results[0],'ReferenceError');"#⟩, ⟨"./lib.js",r#"export { A as B } from './root.js'; export const results=[]; try{A;}catch(e){results.push(e.name,typeof A);}try{B;}catch(e){results.push(e.name,typeof B);}"#⟩] = some true := by kernel_rfl
theorem classAtLinkWrong : probe [⟨"./root.js",r#"assert.throws(ReferenceError,function(){typeof B;});import { B,results } from './lib.js';export class A{} assert.sameValue(results[0],'TypeError');"#⟩, ⟨"./lib.js",r#"export { A as B } from './root.js'; export const results=[]; try{A;}catch(e){results.push(e.name,typeof A);}try{B;}catch(e){results.push(e.name,typeof B);}"#⟩] = some false := by kernel_rfl
theorem lexical : probe [⟨"./root.js",r#"assert.throws(ReferenceError,function(){typeof B;});import { B,results } from './lib.js';export const A=null;assert.sameValue(results[1],'undefined');"#⟩, ⟨"./lib.js",r#"export { A as B } from './root.js'; export const results=[]; try{A;}catch(e){results.push(e.name,typeof A);}try{B;}catch(e){results.push(e.name,typeof B);}"#⟩] = some true := by kernel_rfl
theorem lexicalWrong : probe [⟨"./root.js",r#"assert.throws(ReferenceError,function(){typeof B;});import { B,results } from './lib.js';export const A=null;assert.sameValue(results[1],'object');"#⟩, ⟨"./lib.js",r#"export { A as B } from './root.js'; export const results=[]; try{A;}catch(e){results.push(e.name,typeof A);}try{B;}catch(e){results.push(e.name,typeof B);}"#⟩] = some false := by kernel_rfl
theorem noLocal : probe [⟨"./root.js",r#"assert.throws(ReferenceError,function(){typeof B;});import { B,results } from './lib.js';export let A;assert.sameValue(results.length,4);"#⟩, ⟨"./lib.js",r#"export { A as B } from './root.js'; export const results=[]; try{A;}catch(e){results.push(e.name,typeof A);}try{B;}catch(e){results.push(e.name,typeof B);}"#⟩] = some true := by kernel_rfl
theorem noLocalWrong : probe [⟨"./root.js",r#"assert.throws(ReferenceError,function(){typeof B;});import { B,results } from './lib.js';export let A;assert.sameValue(results.length,2);"#⟩, ⟨"./lib.js",r#"export { A as B } from './root.js'; export const results=[]; try{A;}catch(e){results.push(e.name,typeof A);}try{B;}catch(e){results.push(e.name,typeof B);}"#⟩] = some false := by kernel_rfl
theorem hoistedCall : probe [⟨"./root.js",r#"assert.sameValue(B(),77);import { B,results } from './lib.js';export function A(){return 77;}assert.throws(TypeError,function(){B=null;});"#⟩, ⟨"./lib.js",r#"export { A as B } from './root.js'; export const results=[]; try{A;}catch(e){results.push(e.name,typeof A);}try{B;}catch(e){results.push(e.name,typeof B);}"#⟩] = some true := by kernel_rfl
theorem hoistedCallWrong : probe [⟨"./root.js",r#"assert.sameValue(B(),77);import { B,results } from './lib.js';export function A(){return 77;}assert.throws(ReferenceError,function(){B=null;});"#⟩, ⟨"./lib.js",r#"export { A as B } from './root.js'; export const results=[]; try{A;}catch(e){results.push(e.name,typeof A);}try{B;}catch(e){results.push(e.name,typeof B);}"#⟩] = some false := by kernel_rfl
theorem genCall : probe [⟨"./root.js",r#"assert.throws(TypeError,function(){B=null;});import { B,results } from './lib.js';export function* A(){return 455;}assert.sameValue(B().next().value,455);"#⟩, ⟨"./lib.js",r#"export { A as B } from './root.js'; export const results=[]; try{A;}catch(e){results.push(e.name,typeof A);}try{B;}catch(e){results.push(e.name,typeof B);}"#⟩] = some true := by kernel_rfl
theorem genCallWrong : probe [⟨"./root.js",r#"assert.throws(TypeError,function(){B=null;});import { B,results } from './lib.js';export function* A(){return 455;}assert.sameValue(B().next().value,454);"#⟩, ⟨"./lib.js",r#"export { A as B } from './root.js'; export const results=[]; try{A;}catch(e){results.push(e.name,typeof A);}try{B;}catch(e){results.push(e.name,typeof B);}"#⟩] = some false := by kernel_rfl
theorem earlyVar : probe [⟨"./root.js",r#"assert.sameValue(B,undefined);import { B,results } from './lib.js';export var A=99;assert.sameValue(B,99);"#⟩, ⟨"./lib.js",r#"export { A as B } from './root.js'; export const results=[]; try{A;}catch(e){results.push(e.name,typeof A);}try{B;}catch(e){results.push(e.name,typeof B);}"#⟩] = some true := by kernel_rfl
theorem earlyVarWrong : probe [⟨"./root.js",r#"assert.sameValue(B,undefined);import { B,results } from './lib.js';export var A=99;assert.sameValue(B,undefined);"#⟩, ⟨"./lib.js",r#"export { A as B } from './root.js'; export const results=[]; try{A;}catch(e){results.push(e.name,typeof A);}try{B;}catch(e){results.push(e.name,typeof B);}"#⟩] = some false := by kernel_rfl
theorem sharedLog : probe [⟨"./root.js",r#"assert.throws(ReferenceError,function(){typeof B;});import { B,results } from './lib.js';export class A{} assert.sameValue(results[3],'undefined');"#⟩, ⟨"./lib.js",r#"export { A as B } from './root.js'; export const results=[]; try{A;}catch(e){results.push(e.name,typeof A);}try{B;}catch(e){results.push(e.name,typeof B);}"#⟩] = some true := by kernel_rfl
theorem sharedLogWrong : probe [⟨"./root.js",r#"assert.throws(ReferenceError,function(){typeof B;});import { B,results } from './lib.js';export class A{} assert.sameValue(results[3],'function');"#⟩, ⟨"./lib.js",r#"export { A as B } from './root.js'; export const results=[]; try{A;}catch(e){results.push(e.name,typeof A);}try{B;}catch(e){results.push(e.name,typeof B);}"#⟩] = some false := by kernel_rfl
theorem scope : probe [⟨"./root.js",r#"import './lib.js'; var first=1;assert.sameValue(first,1);"#⟩, ⟨"./lib.js",r#"var first=4;"#⟩] = some true := by kernel_rfl
theorem scopeWrong : probe [⟨"./root.js",r#"import './lib.js'; var first=1;assert.sameValue(first,4);"#⟩, ⟨"./lib.js",r#"var first=4;"#⟩] = some false := by kernel_rfl
theorem isolated : probe [⟨"./root.js",r#"import './lib.js'; typeof seventh;assert.throws(ReferenceError,function(){seventh;});"#⟩, ⟨"./lib.js",r#"let seventh=5;"#⟩] = some true := by kernel_rfl
theorem isolatedWrong : probe [⟨"./root.js",r#"import './lib.js'; typeof seventh;assert.throws(TypeError,function(){seventh;});"#⟩, ⟨"./lib.js",r#"let seventh=5;"#⟩] = some false := by kernel_rfl
theorem membership : probe [⟨"./root.js",r#"var value={x:true};export default 'x' in value;import result from './root.js';assert.sameValue(result,true);"#⟩] = some true := by kernel_rfl
theorem membershipWrong : probe [⟨"./root.js",r#"var value={x:true};export default 'x' in value;import result from './root.js';assert.sameValue(result,false);"#⟩] = some false := by kernel_rfl

#print axioms JsProof.Test262.ModuleBindings.Controls0.classAtLink
#print axioms JsProof.Test262.ModuleBindings.Controls0.classAtLinkWrong
#print axioms JsProof.Test262.ModuleBindings.Controls0.lexical
#print axioms JsProof.Test262.ModuleBindings.Controls0.lexicalWrong
#print axioms JsProof.Test262.ModuleBindings.Controls0.noLocal
#print axioms JsProof.Test262.ModuleBindings.Controls0.noLocalWrong
#print axioms JsProof.Test262.ModuleBindings.Controls0.hoistedCall
#print axioms JsProof.Test262.ModuleBindings.Controls0.hoistedCallWrong
#print axioms JsProof.Test262.ModuleBindings.Controls0.genCall
#print axioms JsProof.Test262.ModuleBindings.Controls0.genCallWrong
#print axioms JsProof.Test262.ModuleBindings.Controls0.earlyVar
#print axioms JsProof.Test262.ModuleBindings.Controls0.earlyVarWrong
#print axioms JsProof.Test262.ModuleBindings.Controls0.sharedLog
#print axioms JsProof.Test262.ModuleBindings.Controls0.sharedLogWrong
#print axioms JsProof.Test262.ModuleBindings.Controls0.scope
#print axioms JsProof.Test262.ModuleBindings.Controls0.scopeWrong
#print axioms JsProof.Test262.ModuleBindings.Controls0.isolated
#print axioms JsProof.Test262.ModuleBindings.Controls0.isolatedWrong
#print axioms JsProof.Test262.ModuleBindings.Controls0.membership
#print axioms JsProof.Test262.ModuleBindings.Controls0.membershipWrong

end JsProof.Test262.ModuleBindings.Controls0
