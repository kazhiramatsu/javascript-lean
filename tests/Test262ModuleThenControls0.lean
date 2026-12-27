import Test262ModuleThen
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleThen.Controls0

def probe := ModuleThen.probe ⟨.module,false⟩

theorem inferFunction : probe [⟨"./root.js",r#"export default (function(){return 4;}); import('./root.js').then(m=>{assert.sameValue(m.default.name,'default');}).then($DONE,$DONE).catch($DONE);"#⟩] = some true := by kernel_rfl
theorem inferFunctionWrong : probe [⟨"./root.js",r#"export default (function(){return 4;}); import('./root.js').then(m=>{assert.sameValue(m.default.name,'');}).then($DONE,$DONE).catch($DONE);"#⟩] = some false := by kernel_rfl
theorem namedFunction : probe [⟨"./root.js",r#"export default (function value(){return 4;}); import('./root.js').then(m=>{assert.sameValue(m.default(),4);}).then($DONE,$DONE).catch($DONE);"#⟩] = some true := by kernel_rfl
theorem namedFunctionWrong : probe [⟨"./root.js",r#"export default (function value(){return 4;}); import('./root.js').then(m=>{assert.sameValue(m.default(),44);}).then($DONE,$DONE).catch($DONE);"#⟩] = some false := by kernel_rfl
theorem generatorStep : probe [⟨"./root.js",r#"export default (function* count(){return 6;}); import('./root.js').then(m=>{assert.sameValue(m.default().next().value,6);}).then($DONE,$DONE).catch($DONE);"#⟩] = some true := by kernel_rfl
theorem generatorStepWrong : probe [⟨"./root.js",r#"export default (function* count(){return 6;}); import('./root.js').then(m=>{assert.sameValue(m.default().next().value,undefined);}).then($DONE,$DONE).catch($DONE);"#⟩] = some false := by kernel_rfl
theorem inferClass : probe [⟨"./root.js",r#"export default class {} import('./root.js').then(m=>{assert.sameValue(m.default.name,'default');}).then($DONE,$DONE).catch($DONE);"#⟩] = some true := by kernel_rfl
theorem inferClassWrong : probe [⟨"./root.js",r#"export default class {} import('./root.js').then(m=>{assert.sameValue(m.default.name,'class');}).then($DONE,$DONE).catch($DONE);"#⟩] = some false := by kernel_rfl
theorem className : probe [⟨"./root.js",r#"export default (class local{}); import('./root.js').then(m=>{assert.sameValue(m.default.name,'local');}).then($DONE,$DONE).catch($DONE);"#⟩] = some true := by kernel_rfl
theorem classNameWrong : probe [⟨"./root.js",r#"export default (class local{}); import('./root.js').then(m=>{assert.sameValue(m.default.name,'default');}).then($DONE,$DONE).catch($DONE);"#⟩] = some false := by kernel_rfl
theorem classMethod : probe [⟨"./root.js",r#"export default class thing {valueOf(){return 9;}} import('./root.js').then(m=>{assert.sameValue(new m.default().valueOf(),9);}).then($DONE,$DONE).catch($DONE);"#⟩] = some true := by kernel_rfl
theorem classMethodWrong : probe [⟨"./root.js",r#"export default class thing {valueOf(){return 9;}} import('./root.js').then(m=>{assert.sameValue(new m.default().valueOf(),0);}).then($DONE,$DONE).catch($DONE);"#⟩] = some false := by kernel_rfl
theorem staticName : probe [⟨"./root.js",r#"export default class {static name(){return 'original';}} import('./root.js').then(m=>{assert.sameValue(m.default.name(),'original');}).then($DONE,$DONE).catch($DONE);"#⟩] = some true := by kernel_rfl
theorem staticNameWrong : probe [⟨"./root.js",r#"export default class {static name(){return 'original';}} import('./root.js').then(m=>{assert.sameValue(m.default.name(),'default');}).then($DONE,$DONE).catch($DONE);"#⟩] = some false := by kernel_rfl
theorem membership : probe [⟨"./root.js",r#"var obj={item:false};export default 'item' in obj; import('./root.js').then(m=>{assert.sameValue(m.default,true);}).then($DONE,$DONE).catch($DONE);"#⟩] = some true := by kernel_rfl
theorem membershipWrong : probe [⟨"./root.js",r#"var obj={item:false};export default 'item' in obj; import('./root.js').then(m=>{assert.sameValue(m.default,false);}).then($DONE,$DONE).catch($DONE);"#⟩] = some false := by kernel_rfl
theorem selfReplacement : probe [⟨"./root.js",r#"export default function current(){current=8;return 5;} import('./root.js').then(m=>{assert.sameValue(m.default(),5);assert.sameValue(m.default,8);}).then($DONE,$DONE).catch($DONE);"#⟩] = some true := by kernel_rfl
theorem selfReplacementWrong : probe [⟨"./root.js",r#"export default function current(){current=8;return 5;} import('./root.js').then(m=>{assert.sameValue(m.default(),5);assert.sameValue(m.default,5);}).then($DONE,$DONE).catch($DONE);"#⟩] = some false := by kernel_rfl
theorem sameCell : probe [⟨"./root.js",r#"let n=3; export {n,n as alias}; async function f(){var ns=await import('./root.js'); assert.sameValue(ns.alias,3); n=7; assert.sameValue(ns.n,7); assert.sameValue(ns.alias,7);}f().then($DONE,$DONE);"#⟩] = some true := by kernel_rfl
theorem sameCellWrong : probe [⟨"./root.js",r#"let n=3; export {n,n as alias}; async function f(){var ns=await import('./root.js'); assert.sameValue(ns.alias,3); n=7; assert.sameValue(ns.n,7); assert.sameValue(ns.alias,3);}f().then($DONE,$DONE);"#⟩] = some false := by kernel_rfl

#print axioms JsProof.Test262.ModuleThen.Controls0.inferFunction
#print axioms JsProof.Test262.ModuleThen.Controls0.inferFunctionWrong
#print axioms JsProof.Test262.ModuleThen.Controls0.namedFunction
#print axioms JsProof.Test262.ModuleThen.Controls0.namedFunctionWrong
#print axioms JsProof.Test262.ModuleThen.Controls0.generatorStep
#print axioms JsProof.Test262.ModuleThen.Controls0.generatorStepWrong
#print axioms JsProof.Test262.ModuleThen.Controls0.inferClass
#print axioms JsProof.Test262.ModuleThen.Controls0.inferClassWrong
#print axioms JsProof.Test262.ModuleThen.Controls0.className
#print axioms JsProof.Test262.ModuleThen.Controls0.classNameWrong
#print axioms JsProof.Test262.ModuleThen.Controls0.classMethod
#print axioms JsProof.Test262.ModuleThen.Controls0.classMethodWrong
#print axioms JsProof.Test262.ModuleThen.Controls0.staticName
#print axioms JsProof.Test262.ModuleThen.Controls0.staticNameWrong
#print axioms JsProof.Test262.ModuleThen.Controls0.membership
#print axioms JsProof.Test262.ModuleThen.Controls0.membershipWrong
#print axioms JsProof.Test262.ModuleThen.Controls0.selfReplacement
#print axioms JsProof.Test262.ModuleThen.Controls0.selfReplacementWrong
#print axioms JsProof.Test262.ModuleThen.Controls0.sameCell
#print axioms JsProof.Test262.ModuleThen.Controls0.sameCellWrong

end JsProof.Test262.ModuleThen.Controls0
