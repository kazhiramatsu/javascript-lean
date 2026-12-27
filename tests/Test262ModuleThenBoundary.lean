import Test262ModuleThen
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleThen.Boundary

theorem wrongSelf : probe ⟨.module,false⟩ [⟨"./root.js",r#"export default (function(){return 4;}); import('./entry.js').then(m=>{assert.sameValue(m.default.name,'default');}).then($DONE,$DONE).catch($DONE);"#⟩] = none := by kernel_rfl
theorem noSelf : probe ⟨.module,false⟩ [⟨"./root.js",r#"export default (function(){return 4;}); import('../root.js').then(m=>{assert.sameValue(m.default.name,'default');}).then($DONE,$DONE).catch($DONE);"#⟩] = none := by kernel_rfl
theorem wrongReceiver : probe ⟨.module,false⟩ [⟨"./root.js",r#"export default (function(){return 4;}); import('./root.js').then(m=>{assert.sameValue(n.default.name,'default');}).then($DONE,$DONE).catch($DONE);"#⟩] = none := by kernel_rfl
theorem extra : probe ⟨.module,false⟩ [⟨"./root.js",r#"export default (function value(){return 4;}); import('./root.js').then(m=>{assert.sameValue(m.default(),4);}).then($DONE,$DONE).catch($DONE);"#⟩, ⟨"./another.js",r#"export var v;"#⟩] = none := by kernel_rfl
theorem generatorCall : probe ⟨.module,false⟩ [⟨"./root.js",r#"export default (function* count(){return 6;}); import('./root.js').then(m=>{assert.sameValue(m.default().value,6);}).then($DONE,$DONE).catch($DONE);"#⟩] = none := by kernel_rfl
theorem missingNew : probe ⟨.module,false⟩ [⟨"./root.js",r#"export default class thing {valueOf(){return 9;}} import('./root.js').then(m=>{assert.sameValue(m.default().valueOf(),9);}).then($DONE,$DONE).catch($DONE);"#⟩] = none := by kernel_rfl
theorem inherited : probe ⟨.module,false⟩ [⟨"./root.js",r#"var obj={item:false};export default 'toString' in obj; import('./root.js').then(m=>{assert.sameValue(m.default,true);}).then($DONE,$DONE).catch($DONE);"#⟩] = none := by kernel_rfl
theorem proto : probe ⟨.module,false⟩ [⟨"./root.js",r#"var obj={__proto__:false};export default 'item' in obj; import('./root.js').then(m=>{assert.sameValue(m.default,true);}).then($DONE,$DONE).catch($DONE);"#⟩] = none := by kernel_rfl
theorem shadow : probe ⟨.module,false⟩ [⟨"./root.js",r#"var obj={item:false};export default 'item' in x; import('./root.js').then(m=>{assert.sameValue(m.default,true);}).then($DONE,$DONE).catch($DONE);"#⟩] = none := by kernel_rfl
theorem lostCall : probe ⟨.module,false⟩ [⟨"./root.js",r#"export default function current(){current=8;return 5;} import('./root.js').then(m=>{assert.sameValue(m.default.call(),5);assert.sameValue(m.default,8);}).then($DONE,$DONE).catch($DONE);"#⟩] = none := by kernel_rfl
theorem wrongCaller : probe ⟨.module,false⟩ [⟨"./root.js",r#"let n=3; export {n,n as alias}; async function f(){var ns=await import('./root.js'); assert.sameValue(ns.alias,3); n=7; assert.sameValue(ns.n,7); assert.sameValue(ns.alias,7);}g().then($DONE,$DONE);"#⟩] = none := by kernel_rfl
theorem wrongBinding : probe ⟨.module,false⟩ [⟨"./root.js",r#"let n=3; export {n,n as alias}; async function f(){var ns=await import('./root.js'); assert.sameValue(ns.alias,3); alias=7; assert.sameValue(ns.n,7); assert.sameValue(ns.alias,7);}f().then($DONE,$DONE);"#⟩] = none := by kernel_rfl
theorem shadowLocal : probe ⟨.module,false⟩ [⟨"./root.js",r#"let n=3; export {n,n as alias}; async function f(){var n=await import('./root.js'); assert.sameValue(ns.alias,3); n=7; assert.sameValue(ns.n,7); assert.sameValue(ns.alias,7);}f().then($DONE,$DONE);"#⟩] = none := by kernel_rfl
theorem unknownCall : probe ⟨.module,false⟩ [⟨"./root.js",r#"let n=3; export {n,n as alias}; async function f(){var ns=await import('./root.js'); assert.sameValue(other.alias,3); n=7; assert.sameValue(ns.n,7); assert.sameValue(ns.alias,7);}f().then($DONE,$DONE);"#⟩] = none := by kernel_rfl
theorem omitted : probe ⟨.module,false⟩ [⟨"./root.js",r#"let n=3; export {n,n as alias}; async function f(){var ns=await import('./root.js'); assert.sameValue(ns.alias,3); n=7; assert.sameValue(ns.n,7); assert.sameValue(ns.alias,7);}"#⟩] = none := by kernel_rfl
theorem thenable : probe ⟨.module,false⟩ [⟨"./root.js",r#"let n=3; export {n,n as then}; async function f(){var ns=await import('./root.js'); assert.sameValue(ns.alias,3); n=7; assert.sameValue(ns.n,7); assert.sameValue(ns.alias,7);}f().then($DONE,$DONE);"#⟩] = none := by kernel_rfl
theorem duplicate : probe ⟨.module,false⟩ [⟨"./root.js",r#"let n=3; export {n,n as n}; async function f(){var ns=await import('./root.js'); assert.sameValue(ns.alias,3); n=7; assert.sameValue(ns.n,7); assert.sameValue(ns.alias,7);}f().then($DONE,$DONE);"#⟩] = none := by kernel_rfl
theorem parseExtra : probe ⟨.module,false⟩ [⟨"./root.js",r#"export default (function value(){return 4;}); import('./root.js').then(m=>{assert.sameValue(m.default(),4);}).then($DONE,$DONE).catch($DONE);$DONE();"#⟩] = none := by kernel_rfl
theorem quotedWrong : probe ⟨.module,false⟩ [⟨"./root.js",r#"export default (function $DONE(){return 4;}); import('./root.js').then(m=>{assert.sameValue(m.default.name,'default');}).then($DONE,$DONE).catch($DONE);"#⟩] = some false := by kernel_rfl
theorem privateName : probe ⟨.module,false⟩ [⟨"./root.js",r#"export default (function $DONE(){return 4;}); import('./root.js').then(m=>{assert.sameValue(m.default.name,'$DONE');}).then($DONE,$DONE).catch($DONE);"#⟩] = some true := by kernel_rfl
theorem shadowsHarness : probe ⟨.module,false⟩ [⟨"./root.js",r#"export default function $DONE(){return 4;} import('./root.js').then(m=>{assert.sameValue(m.default.name,'default');}).then($DONE,$DONE).catch($DONE);"#⟩] = none := by kernel_rfl
theorem lineBreak : probe ⟨.module,false⟩ [⟨"./root.js",r#"export default (function(){return 4;}); import('./root.js').then(m/*
*/=>{assert.sameValue(m.default.name,'default');}).then($DONE,$DONE).catch($DONE);"#⟩] = none := by kernel_rfl

#print axioms JsProof.Test262.ModuleThen.Boundary.wrongSelf
#print axioms JsProof.Test262.ModuleThen.Boundary.noSelf
#print axioms JsProof.Test262.ModuleThen.Boundary.wrongReceiver
#print axioms JsProof.Test262.ModuleThen.Boundary.extra
#print axioms JsProof.Test262.ModuleThen.Boundary.generatorCall
#print axioms JsProof.Test262.ModuleThen.Boundary.missingNew
#print axioms JsProof.Test262.ModuleThen.Boundary.inherited
#print axioms JsProof.Test262.ModuleThen.Boundary.proto
#print axioms JsProof.Test262.ModuleThen.Boundary.shadow
#print axioms JsProof.Test262.ModuleThen.Boundary.lostCall
#print axioms JsProof.Test262.ModuleThen.Boundary.wrongCaller
#print axioms JsProof.Test262.ModuleThen.Boundary.wrongBinding
#print axioms JsProof.Test262.ModuleThen.Boundary.shadowLocal
#print axioms JsProof.Test262.ModuleThen.Boundary.unknownCall
#print axioms JsProof.Test262.ModuleThen.Boundary.omitted
#print axioms JsProof.Test262.ModuleThen.Boundary.thenable
#print axioms JsProof.Test262.ModuleThen.Boundary.duplicate
#print axioms JsProof.Test262.ModuleThen.Boundary.parseExtra
#print axioms JsProof.Test262.ModuleThen.Boundary.quotedWrong
#print axioms JsProof.Test262.ModuleThen.Boundary.privateName
#print axioms JsProof.Test262.ModuleThen.Boundary.shadowsHarness
#print axioms JsProof.Test262.ModuleThen.Boundary.lineBreak

end JsProof.Test262.ModuleThen.Boundary
