import Test262ModuleDynamic
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleDynamic.Boundary

theorem missing : probe (.module) (none) [⟨"./root.js",r#"import('./a.js').catch(reason=>{assert.sameValue(reason.name,'TypeError');}).then($DONE,$DONE);"#⟩] = none := by kernel_rfl
theorem self : probe (.module) (none) [⟨"./root.js",r#"import('./root.js').catch(reason=>{assert.sameValue(reason.name,'TypeError');}).then($DONE,$DONE);"#⟩] = none := by kernel_rfl
theorem unsupported : probe (.module) (none) [⟨"./root.js",r#"import('./a.js').catch(reason=>{assert.sameValue(reason.name,'TypeError');}).then($DONE,$DONE);"#⟩, ⟨"./a.js",r#"foo(1);"#⟩] = none := by kernel_rfl
theorem successfulModule : probe (.module) (none) [⟨"./root.js",r#"import('./a.js').catch(reason=>{assert.sameValue(reason.name,'TypeError');}).then($DONE,$DONE);"#⟩, ⟨"./a.js",r#"export var x;"#⟩] = none := by kernel_rfl
theorem malformed : probe (.module) (none) [⟨"./root.js",r#"import('./a.js').catch(reason=>{assert.sameValue(reason.name,'TypeError');}).then($DONE,$DONE);"#⟩, ⟨"./a.js",r#"throw new ;"#⟩] = none := by kernel_rfl
theorem otherPath : probe (.module) (none) [⟨"./root.js",r#"import('./a.js').catch(reason=>{assert.sameValue(reason.name,'TypeError');}).then($DONE,$DONE);"#⟩, ⟨"./b.js",r#"throw new TypeError();"#⟩] = none := by kernel_rfl
theorem missingStar : probe (.module) (none) [⟨"./root.js",r#"import('./a.js').catch(reason=>{assert.sameValue(reason.name,'TypeError');}).then($DONE,$DONE);"#⟩, ⟨"./a.js",r#"export {x} from './b.js';"#⟩, ⟨"./b.js",r#"export * from './d.js';export * from './c.js';"#⟩, ⟨"./c.js",r#"export var x;"#⟩] = none := by kernel_rfl
theorem unambiguous : probe (.module) (none) [⟨"./root.js",r#"import('./a.js').catch(reason=>{assert.sameValue(reason.name,'TypeError');}).then($DONE,$DONE);"#⟩, ⟨"./a.js",r#"export {x} from './b.js';"#⟩, ⟨"./b.js",r#"export * from './d.js';export * from './d.js';"#⟩, ⟨"./c.js",r#"export var x;"#⟩, ⟨"./d.js",r#"export var x;"#⟩] = none := by kernel_rfl
theorem wrongArgument : probe (.module) (none) [⟨"./root.js",r#"const x={toString(){throw 'lost';}}; import(obj).catch(reason=>{assert.sameValue(reason,'lost');}).then($DONE,$DONE);"#⟩] = none := by kernel_rfl
theorem unused : probe (.module) (none) [⟨"./root.js",r#"const x={toString(){throw 'lost';}}; import(x).catch(reason=>{assert.sameValue(reason,'lost');}).then($DONE,$DONE);"#⟩, ⟨"./a.js",r#"throw new TypeError();"#⟩] = none := by kernel_rfl
theorem returnString : probe (.module) (none) [⟨"./root.js",r#"const x={toString(){return 'lost';}}; import(x).catch(reason=>{assert.sameValue(reason,'lost');}).then($DONE,$DONE);"#⟩] = none := by kernel_rfl
theorem newLineThrow : probe (.module) (none) [⟨"./root.js",r#"const x={toString(){throw/*
*/ 'lost';}}; import(x).catch(reason=>{assert.sameValue(reason,'lost');}).then($DONE,$DONE);"#⟩] = none := by kernel_rfl
theorem unreached : probe (.module) (none) [⟨"./root.js",r#"if(false){import('./a.js').catch(reason=>{assert.sameValue(reason.name,'TypeError');}).then($DONE,$DONE);}"#⟩, ⟨"./a.js",r#"throw new TypeError();"#⟩] = none := by kernel_rfl
theorem deadCounter : probe (.module) (none) [⟨"./root.js",r#"let x=2;while(!x){x++;import('./a.js').catch(reason=>{assert.sameValue(reason.name,'TypeError');}).then($DONE,$DONE);}"#⟩, ⟨"./a.js",r#"throw new TypeError();"#⟩] = none := by kernel_rfl
theorem infinite : probe (.module) (none) [⟨"./root.js",r#"do {import('./a.js').catch(reason=>{assert.sameValue(reason.name,'TypeError');}).then($DONE,$DONE);} while(true);"#⟩, ⟨"./a.js",r#"throw new TypeError();"#⟩] = none := by kernel_rfl
theorem abruptASI : probe (.module) (none) [⟨"./root.js",r#"async function f(){ return/*
*/await import('./a.js').catch(reason=>{assert.sameValue(reason.name,'TypeError');}).then($DONE,$DONE); } f();"#⟩, ⟨"./a.js",r#"throw new TypeError();"#⟩] = none := by kernel_rfl
theorem arrowASI : probe (.module) (none) [⟨"./root.js",r#"import('./a.js').catch(reason
=>{assert.sameValue(reason.name,'TypeError');}).then($DONE,$DONE);"#⟩, ⟨"./a.js",r#"throw new TypeError();"#⟩] = none := by kernel_rfl
theorem asyncASI : probe (.module) (none) [⟨"./root.js",r#"async
 function f(){ await import('./a.js').catch(reason=>{assert.sameValue(reason.name,'TypeError');}).then($DONE,$DONE); } f();"#⟩, ⟨"./a.js",r#"throw new TypeError();"#⟩] = none := by kernel_rfl
theorem shadow : probe (.module) (none) [⟨"./root.js",r#"import('./a.js').catch(assert=>{assert.sameValue(assert.name,'TypeError');}).then($DONE,$DONE);"#⟩, ⟨"./a.js",r#"throw new TypeError();"#⟩] = none := by kernel_rfl
theorem wrongRead : probe (.module) (none) [⟨"./root.js",r#"import('./a.js').catch(reason=>{assert.sameValue(x.name,'TypeError');}).then($DONE,$DONE);"#⟩, ⟨"./a.js",r#"throw new TypeError();"#⟩] = none := by kernel_rfl
theorem unusedFunction : probe (.module) (none) [⟨"./root.js",r#"async function f(){ await import('./a.js').catch(reason=>{assert.sameValue(reason.name,'TypeError');}).then($DONE,$DONE); } "#⟩, ⟨"./a.js",r#"throw new TypeError();"#⟩] = none := by kernel_rfl
theorem wrongCall : probe (.module) (none) [⟨"./root.js",r#"async function f(){ await import('./a.js').catch(reason=>{assert.sameValue(reason.name,'TypeError');}).then($DONE,$DONE); } g();"#⟩, ⟨"./a.js",r#"throw new TypeError();"#⟩] = none := by kernel_rfl
theorem missingNext : probe (.module) (none) [⟨"./root.js",r#"async function* f(){ await import('./a.js'); } f().catch(reason=>{assert.sameValue(reason.name,'TypeError');}).then($DONE,$DONE);"#⟩, ⟨"./a.js",r#"throw new TypeError();"#⟩] = none := by kernel_rfl
theorem extraCall : probe (.module) (none) [⟨"./root.js",r#"import('./a.js').catch(reason=>{assert.sameValue(reason.name,'TypeError');}).then($DONE,$DONE);import('./a.js').catch(reason=>{assert.sameValue(reason.name,'TypeError');}).then($DONE,$DONE);"#⟩, ⟨"./a.js",r#"throw new TypeError();"#⟩] = none := by kernel_rfl
theorem unsupportedPhase : probe (.module) (none) [⟨"./root.js",r#"import.source('./a.js').catch(reason=>{assert.sameValue(reason.name,'TypeError');}).then($DONE,$DONE);"#⟩, ⟨"./a.js",r#"throw new TypeError();"#⟩] = none := by kernel_rfl
theorem reportedTwice : probe (.module) (none) [⟨"./root.js",r#"import('./a.js').catch(reason=>{assert.sameValue(reason.name,'TypeError');$DONE();}).then($DONE,$DONE);"#⟩, ⟨"./a.js",r#"throw new TypeError();"#⟩] = none := by kernel_rfl
theorem ignoredError : probe (.module) (none) [⟨"./root.js",r#"import('./a.js').catch(reason=>{assert.sameValue(reason.name,'TypeError');}).then($DONE);"#⟩, ⟨"./a.js",r#"throw new TypeError();"#⟩] = none := by kernel_rfl
theorem differentHandler : probe (.module) (none) [⟨"./root.js",r#"import('./a.js').then(reason=>{assert.sameValue(reason.name,'TypeError');}).then($DONE,$DONE);"#⟩, ⟨"./a.js",r#"throw new TypeError();"#⟩] = none := by kernel_rfl
theorem nestedCapture : probe (.module) (none) [⟨"./root.js",r#"const x={toString(){throw 'lost';}}; const x=async()=>await import(x);x().catch(reason=>{assert.sameValue(reason.name,'TypeError');}).then($DONE,$DONE);"#⟩] = none := by kernel_rfl
theorem wrongMissing : probe (.module) (some "./missing.js") [⟨"./root.js",r#"import('./a.js').catch(reason=>{assert.sameValue(reason.name,'TypeError');}).then($DONE,$DONE);"#⟩] = none := by kernel_rfl
theorem hostConflict : probe (.module) (some "./a.js") [⟨"./root.js",r#"import('./a.js').catch(reason=>{assert.sameValue(reason.name,'TypeError');}).then($DONE,$DONE);"#⟩, ⟨"./a.js",r#"throw new TypeError();"#⟩] = none := by kernel_rfl
theorem missingBound : probe (.module) (some "./a.js") [⟨"./root.js",r#"import('./a.js').catch(reason=>{assert.sameValue(reason.name,'TypeError');}).then($DONE,$DONE);"#⟩] = some false := by kernel_rfl
theorem annexOnly : probe (.module) (none) [⟨"./root.js",r#"<!-- caller
import('./a.js').catch(reason=>{assert.sameValue(reason.name,'TypeError');}).then($DONE,$DONE);"#⟩, ⟨"./a.js",r#"throw new TypeError();"#⟩] = none := by kernel_rfl
theorem sloppyHtml : probe (.script false) (none) [⟨"./root.js",r#"<!-- caller
import('./a.js').catch(reason=>{assert.sameValue(reason.name,'TypeError');}).then($DONE,$DONE);"#⟩, ⟨"./a.js",r#"throw new TypeError();"#⟩] = some true := by kernel_rfl
theorem strictHtml : probe (.script true) (none) [⟨"./root.js",r#"<!-- caller
import('./a.js').catch(reason=>{assert.sameValue(reason.name,'TypeError');}).then($DONE,$DONE);"#⟩, ⟨"./a.js",r#"throw new TypeError();"#⟩] = some true := by kernel_rfl
theorem strictCollision : probe (.script true) (none) [⟨"./root.js",r#"import('./a.js').catch(reason=>{assert.sameValue(reason.name,'SyntaxError');}).then($DONE,$DONE);"#⟩, ⟨"./a.js",r#"var a;function a(){}"#⟩] = some true := by kernel_rfl

#print axioms JsProof.Test262.ModuleDynamic.Boundary.missing
#print axioms JsProof.Test262.ModuleDynamic.Boundary.self
#print axioms JsProof.Test262.ModuleDynamic.Boundary.unsupported
#print axioms JsProof.Test262.ModuleDynamic.Boundary.successfulModule
#print axioms JsProof.Test262.ModuleDynamic.Boundary.malformed
#print axioms JsProof.Test262.ModuleDynamic.Boundary.otherPath
#print axioms JsProof.Test262.ModuleDynamic.Boundary.missingStar
#print axioms JsProof.Test262.ModuleDynamic.Boundary.unambiguous
#print axioms JsProof.Test262.ModuleDynamic.Boundary.wrongArgument
#print axioms JsProof.Test262.ModuleDynamic.Boundary.unused
#print axioms JsProof.Test262.ModuleDynamic.Boundary.returnString
#print axioms JsProof.Test262.ModuleDynamic.Boundary.newLineThrow
#print axioms JsProof.Test262.ModuleDynamic.Boundary.unreached
#print axioms JsProof.Test262.ModuleDynamic.Boundary.deadCounter
#print axioms JsProof.Test262.ModuleDynamic.Boundary.infinite
#print axioms JsProof.Test262.ModuleDynamic.Boundary.abruptASI
#print axioms JsProof.Test262.ModuleDynamic.Boundary.arrowASI
#print axioms JsProof.Test262.ModuleDynamic.Boundary.asyncASI
#print axioms JsProof.Test262.ModuleDynamic.Boundary.shadow
#print axioms JsProof.Test262.ModuleDynamic.Boundary.wrongRead
#print axioms JsProof.Test262.ModuleDynamic.Boundary.unusedFunction
#print axioms JsProof.Test262.ModuleDynamic.Boundary.wrongCall
#print axioms JsProof.Test262.ModuleDynamic.Boundary.missingNext
#print axioms JsProof.Test262.ModuleDynamic.Boundary.extraCall
#print axioms JsProof.Test262.ModuleDynamic.Boundary.unsupportedPhase
#print axioms JsProof.Test262.ModuleDynamic.Boundary.reportedTwice
#print axioms JsProof.Test262.ModuleDynamic.Boundary.ignoredError
#print axioms JsProof.Test262.ModuleDynamic.Boundary.differentHandler
#print axioms JsProof.Test262.ModuleDynamic.Boundary.nestedCapture
#print axioms JsProof.Test262.ModuleDynamic.Boundary.wrongMissing
#print axioms JsProof.Test262.ModuleDynamic.Boundary.hostConflict
#print axioms JsProof.Test262.ModuleDynamic.Boundary.missingBound
#print axioms JsProof.Test262.ModuleDynamic.Boundary.annexOnly
#print axioms JsProof.Test262.ModuleDynamic.Boundary.sloppyHtml
#print axioms JsProof.Test262.ModuleDynamic.Boundary.strictHtml
#print axioms JsProof.Test262.ModuleDynamic.Boundary.strictCollision

end JsProof.Test262.ModuleDynamic.Boundary
