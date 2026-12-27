import Test262ModuleDynamic
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleDynamic.Controls0

def probe := ModuleDynamic.probe .module none

theorem parseAsModule : probe [⟨"./root.js",r#"import('./a.js').catch(reason=>{assert.sameValue(reason.name,'SyntaxError');}).then($DONE,$DONE);"#⟩, ⟨"./a.js",r#"var a;function a(){}"#⟩] = some true := by kernel_rfl
theorem parseAsModuleWrong : probe [⟨"./root.js",r#"import('./a.js').catch(reason=>{assert.sameValue(reason.name,'TypeError');}).then($DONE,$DONE);"#⟩, ⟨"./a.js",r#"var a;function a(){}"#⟩] = some false := by kernel_rfl
theorem computedFailure : probe [⟨"./root.js",r#"const x={toString(){throw 'lost';}}; import(x).catch(reason=>{assert.sameValue(reason,'lost');}).then($DONE,$DONE);"#⟩] = some true := by kernel_rfl
theorem computedFailureWrong : probe [⟨"./root.js",r#"const x={toString(){throw 'lost';}}; import(x).catch(reason=>{assert.sameValue(reason,'wrong');}).then($DONE,$DONE);"#⟩] = some false := by kernel_rfl
theorem wellLinkedURI : probe [⟨"./root.js",r#"label:{import('./a.js').catch(reason=>{assert.sameValue(reason.name,'URIError');}).then($DONE,$DONE);}"#⟩, ⟨"./a.js",r#"throw new URIError();"#⟩] = some true := by kernel_rfl
theorem wellLinkedURIWrong : probe [⟨"./root.js",r#"label:{import('./a.js').catch(reason=>{assert.sameValue(reason.name,'TypeError');}).then($DONE,$DONE);}"#⟩, ⟨"./a.js",r#"throw new URIError();"#⟩] = some false := by kernel_rfl
theorem ambiguousName : probe [⟨"./root.js",r#"if(false){}else{import('./a.js').catch(reason=>{assert.sameValue(reason.name,'SyntaxError');}).then($DONE,$DONE);}"#⟩, ⟨"./a.js",r#"export {x} from './b.js';"#⟩, ⟨"./b.js",r#"export * from './d.js';export * from './c.js';"#⟩, ⟨"./c.js",r#"export var x;"#⟩, ⟨"./d.js",r#"export var x;"#⟩] = some true := by kernel_rfl
theorem ambiguousNameWrong : probe [⟨"./root.js",r#"if(false){}else{import('./a.js').catch(reason=>{assert.sameValue(reason.name,'URIError');}).then($DONE,$DONE);}"#⟩, ⟨"./a.js",r#"export {x} from './b.js';"#⟩, ⟨"./b.js",r#"export * from './d.js';export * from './c.js';"#⟩, ⟨"./c.js",r#"export var x;"#⟩, ⟨"./d.js",r#"export var x;"#⟩] = some false := by kernel_rfl
theorem circularName : probe [⟨"./root.js",r#"let i=0;while(!i){i++;import('./a.js').catch(reason=>{assert.sameValue(reason.name,'SyntaxError');}).then($DONE,$DONE);};"#⟩, ⟨"./a.js",r#"export {x} from './b.js';"#⟩, ⟨"./b.js",r#"export {x} from './a.js';"#⟩] = some true := by kernel_rfl
theorem circularNameWrong : probe [⟨"./root.js",r#"let i=0;while(!i){i++;import('./a.js').catch(reason=>{assert.sameValue(reason.name,'TypeError');}).then($DONE,$DONE);};"#⟩, ⟨"./a.js",r#"export {x} from './b.js';"#⟩, ⟨"./b.js",r#"export {x} from './a.js';"#⟩] = some false := by kernel_rfl
theorem resumeAfterCatch : probe [⟨"./root.js",r#"async function run(){return await import('./a.js').catch(reason=>{assert.sameValue(reason.name,'TypeError');}).then($DONE,$DONE);}run();"#⟩, ⟨"./a.js",r#"throw new TypeError();"#⟩] = some true := by kernel_rfl
theorem resumeAfterCatchWrong : probe [⟨"./root.js",r#"async function run(){return await import('./a.js').catch(reason=>{assert.sameValue(reason.name,'URIError');}).then($DONE,$DONE);}run();"#⟩, ⟨"./a.js",r#"throw new TypeError();"#⟩] = some false := by kernel_rfl
theorem catchAfterResume : probe [⟨"./root.js",r#"const run=async()=>await import('./a.js');run().catch(reason=>{assert.sameValue(reason.name,'SyntaxError');}).then($DONE,$DONE);"#⟩, ⟨"./a.js",r#"var a;function a(){}"#⟩] = some true := by kernel_rfl
theorem catchAfterResumeWrong : probe [⟨"./root.js",r#"const run=async()=>await import('./a.js');run().catch(reason=>{assert.sameValue(reason.name,'URIError');}).then($DONE,$DONE);"#⟩, ⟨"./a.js",r#"var a;function a(){}"#⟩] = some false := by kernel_rfl
theorem firstRequest : probe [⟨"./root.js",r#"async function* run(){await import('./a.js');} run().next().catch(reason=>{assert.sameValue(reason.name,'URIError');}).then($DONE,$DONE);"#⟩, ⟨"./a.js",r#"throw new URIError();"#⟩] = some true := by kernel_rfl
theorem firstRequestWrong : probe [⟨"./root.js",r#"async function* run(){await import('./a.js');} run().next().catch(reason=>{assert.sameValue(reason.name,'SyntaxError');}).then($DONE,$DONE);"#⟩, ⟨"./a.js",r#"throw new URIError();"#⟩] = some false := by kernel_rfl
theorem innerHandler : probe [⟨"./root.js",r#"async function run(){import('./a.js').catch(reason=>{assert.sameValue(reason.name,'TypeError');}).then($DONE,$DONE);}run();"#⟩, ⟨"./a.js",r#"throw new TypeError();"#⟩] = some true := by kernel_rfl
theorem innerHandlerWrong : probe [⟨"./root.js",r#"async function run(){import('./a.js').catch(reason=>{assert.sameValue(reason.name,'URIError');}).then($DONE,$DONE);}run();"#⟩, ⟨"./a.js",r#"throw new TypeError();"#⟩] = some false := by kernel_rfl
theorem objectResume : probe [⟨"./root.js",r#"const x={toString(){throw 'lost';}}; async function* start(){return await import(x);} start().next().catch(reason=>{assert.sameValue(reason,'lost');}).then($DONE,$DONE);"#⟩] = some true := by kernel_rfl
theorem objectResumeWrong : probe [⟨"./root.js",r#"const x={toString(){throw 'lost';}}; async function* start(){return await import(x);} start().next().catch(reason=>{assert.sameValue(reason,'other');}).then($DONE,$DONE);"#⟩] = some false := by kernel_rfl

#print axioms JsProof.Test262.ModuleDynamic.Controls0.parseAsModule
#print axioms JsProof.Test262.ModuleDynamic.Controls0.parseAsModuleWrong
#print axioms JsProof.Test262.ModuleDynamic.Controls0.computedFailure
#print axioms JsProof.Test262.ModuleDynamic.Controls0.computedFailureWrong
#print axioms JsProof.Test262.ModuleDynamic.Controls0.wellLinkedURI
#print axioms JsProof.Test262.ModuleDynamic.Controls0.wellLinkedURIWrong
#print axioms JsProof.Test262.ModuleDynamic.Controls0.ambiguousName
#print axioms JsProof.Test262.ModuleDynamic.Controls0.ambiguousNameWrong
#print axioms JsProof.Test262.ModuleDynamic.Controls0.circularName
#print axioms JsProof.Test262.ModuleDynamic.Controls0.circularNameWrong
#print axioms JsProof.Test262.ModuleDynamic.Controls0.resumeAfterCatch
#print axioms JsProof.Test262.ModuleDynamic.Controls0.resumeAfterCatchWrong
#print axioms JsProof.Test262.ModuleDynamic.Controls0.catchAfterResume
#print axioms JsProof.Test262.ModuleDynamic.Controls0.catchAfterResumeWrong
#print axioms JsProof.Test262.ModuleDynamic.Controls0.firstRequest
#print axioms JsProof.Test262.ModuleDynamic.Controls0.firstRequestWrong
#print axioms JsProof.Test262.ModuleDynamic.Controls0.innerHandler
#print axioms JsProof.Test262.ModuleDynamic.Controls0.innerHandlerWrong
#print axioms JsProof.Test262.ModuleDynamic.Controls0.objectResume
#print axioms JsProof.Test262.ModuleDynamic.Controls0.objectResumeWrong

end JsProof.Test262.ModuleDynamic.Controls0
