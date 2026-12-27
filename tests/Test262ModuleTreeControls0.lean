import Test262ModuleTree
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleTree.Controls0

theorem captureMidway : probe [⟨"./root.js",r#"import './a.js'; import {v} from './b.js'; assert.sameValue(v,1); $DONE();"#⟩, ⟨"./a.js",r#"globalThis.v=1; await 0; globalThis.v=2;"#⟩, ⟨"./b.js",r#"export const {v}=globalThis;"#⟩] = some true := by kernel_rfl
theorem captureMidwayWrong : probe [⟨"./root.js",r#"import './a.js'; import {v} from './b.js'; assert.sameValue(v,2); $DONE();"#⟩, ⟨"./a.js",r#"globalThis.v=1; await 0; globalThis.v=2;"#⟩, ⟨"./b.js",r#"export const {v}=globalThis;"#⟩] = some false := by kernel_rfl
theorem readBeforeBirth : probe [⟨"./root.js",r#"import {v} from './b.js'; import './a.js'; assert.sameValue(v,undefined); $DONE();"#⟩, ⟨"./a.js",r#"globalThis.v=1; await 0; globalThis.v=2;"#⟩, ⟨"./b.js",r#"export const {v}=globalThis;"#⟩] = some true := by kernel_rfl
theorem readBeforeBirthWrong : probe [⟨"./root.js",r#"import {v} from './b.js'; import './a.js'; assert.sameValue(v,1); $DONE();"#⟩, ⟨"./a.js",r#"globalThis.v=1; await 0; globalThis.v=2;"#⟩, ⟨"./b.js",r#"export const {v}=globalThis;"#⟩] = some false := by kernel_rfl
theorem publishOnce : probe [⟨"./root.js",r#"import a from './a.js'; assert.sameValue(a,17); import {x as b} from './a.js'; assert.sameValue(b,'abc'); $DONE();"#⟩, ⟨"./a.js",r#"await 1; export default await Promise.resolve(17); export const x=await 'abc';"#⟩] = some true := by kernel_rfl
theorem publishOnceWrong : probe [⟨"./root.js",r#"import a from './a.js'; assert.sameValue(a,18); import {x as b} from './a.js'; assert.sameValue(b,'abc'); $DONE();"#⟩, ⟨"./a.js",r#"await 1; export default await Promise.resolve(17); export const x=await 'abc';"#⟩] = some false := by kernel_rfl
theorem selfEarly : probe [⟨"./root.js",r#"import myself from './root.js'; assert.throws(ReferenceError,function(){myself;}); export default await 7; assert.sameValue(myself,7); $DONE();"#⟩] = some true := by kernel_rfl
theorem selfEarlyWrong : probe [⟨"./root.js",r#"import myself from './root.js'; assert.throws(ReferenceError,function(){myself;}); export default await 7; assert.sameValue(myself,8); $DONE();"#⟩] = some false := by kernel_rfl
theorem catchLate : probe [⟨"./root.js",r#"import {bad} from './a.js'; var err; try {await bad;} catch(reason){err=reason;} assert.sameValue(err,'caught'); $DONE();"#⟩, ⟨"./a.js",r#"await 1; export const bad=Promise.reject('caught');"#⟩] = some true := by kernel_rfl
theorem catchLateWrong : probe [⟨"./root.js",r#"import {bad} from './a.js'; var err; try {await bad;} catch(reason){err=reason;} assert.sameValue(err,'other'); $DONE();"#⟩, ⟨"./a.js",r#"await 1; export const bad=Promise.reject('caught');"#⟩] = some false := by kernel_rfl
theorem nativeShape : probe [⟨"./root.js",r#"import obj from './a.js'; assert(obj instanceof Promise); assert.sameValue(Object.getPrototypeOf(obj),Promise.prototype); assert.sameValue(await obj,9); $DONE();"#⟩, ⟨"./a.js",r#"export default Promise.resolve(9);"#⟩] = some true := by kernel_rfl
theorem nativeShapeWrong : probe [⟨"./root.js",r#"import obj from './a.js'; assert(obj instanceof Promise); assert.sameValue(Object.getPrototypeOf(obj),Promise.prototype); assert.sameValue(await obj,10); $DONE();"#⟩, ⟨"./a.js",r#"export default Promise.resolve(9);"#⟩] = some false := by kernel_rfl
theorem deferredSuffix : probe [⟨"./root.js",r#"import {x} from './a.js'; assert.sameValue(x,2); $DONE();"#⟩, ⟨"./a.js",r#"globalThis.x=1; await null; globalThis.x=2; export const {x}=globalThis;"#⟩] = some true := by kernel_rfl
theorem deferredSuffixWrong : probe [⟨"./root.js",r#"import {x} from './a.js'; assert.sameValue(x,1); $DONE();"#⟩, ⟨"./a.js",r#"globalThis.x=1; await null; globalThis.x=2; export const {x}=globalThis;"#⟩] = some false := by kernel_rfl
theorem callbackTick : probe [⟨"./root.js",r#"import './a.js'; var stamp=0; Promise.resolve().then(()=>stamp=1); assert.sameValue(stamp,0); await 1; assert.sameValue(stamp,1); $DONE();"#⟩, ⟨"./a.js",r#"await null;"#⟩] = some true := by kernel_rfl
theorem callbackTickWrong : probe [⟨"./root.js",r#"import './a.js'; var stamp=0; Promise.resolve().then(()=>stamp=1); assert.sameValue(stamp,0); await 1; assert.sameValue(stamp,0); $DONE();"#⟩, ⟨"./a.js",r#"await null;"#⟩] = some false := by kernel_rfl
theorem delayedObservation : probe [⟨"./root.js",r#"import foo from './a.js'; var stamp=1; Promise.resolve().then(()=>stamp=2); assert.sameValue(foo,5); Promise.resolve().then(()=>{assert.sameValue(stamp,2);}).then($DONE,$DONE);"#⟩, ⟨"./a.js",r#"if(false){await Promise.reject(1);} export default 5;"#⟩] = some true := by kernel_rfl
theorem delayedObservationWrong : probe [⟨"./root.js",r#"import foo from './a.js'; var stamp=1; Promise.resolve().then(()=>stamp=2); assert.sameValue(foo,6); Promise.resolve().then(()=>{assert.sameValue(stamp,2);}).then($DONE,$DONE);"#⟩, ⟨"./a.js",r#"if(false){await Promise.reject(1);} export default 5;"#⟩] = some false := by kernel_rfl
theorem independentQueues : probe [⟨"./root.js",r#"import {x} from './a.js'; import {x as y} from './b.js'; assert.sameValue(x,2); assert.sameValue(y,2); $DONE();"#⟩, ⟨"./a.js",r#"globalThis.x=1; await 0; export const {x}=globalThis;"#⟩, ⟨"./b.js",r#"globalThis.x=2; await 0; export const {x}=globalThis;"#⟩] = some true := by kernel_rfl
theorem independentQueuesWrong : probe [⟨"./root.js",r#"import {x} from './a.js'; import {x as y} from './b.js'; assert.sameValue(x,1); assert.sameValue(y,2); $DONE();"#⟩, ⟨"./a.js",r#"globalThis.x=1; await 0; export const {x}=globalThis;"#⟩, ⟨"./b.js",r#"globalThis.x=2; await 0; export const {x}=globalThis;"#⟩] = some false := by kernel_rfl

#print axioms JsProof.Test262.ModuleTree.Controls0.captureMidway
#print axioms JsProof.Test262.ModuleTree.Controls0.captureMidwayWrong
#print axioms JsProof.Test262.ModuleTree.Controls0.readBeforeBirth
#print axioms JsProof.Test262.ModuleTree.Controls0.readBeforeBirthWrong
#print axioms JsProof.Test262.ModuleTree.Controls0.publishOnce
#print axioms JsProof.Test262.ModuleTree.Controls0.publishOnceWrong
#print axioms JsProof.Test262.ModuleTree.Controls0.selfEarly
#print axioms JsProof.Test262.ModuleTree.Controls0.selfEarlyWrong
#print axioms JsProof.Test262.ModuleTree.Controls0.catchLate
#print axioms JsProof.Test262.ModuleTree.Controls0.catchLateWrong
#print axioms JsProof.Test262.ModuleTree.Controls0.nativeShape
#print axioms JsProof.Test262.ModuleTree.Controls0.nativeShapeWrong
#print axioms JsProof.Test262.ModuleTree.Controls0.deferredSuffix
#print axioms JsProof.Test262.ModuleTree.Controls0.deferredSuffixWrong
#print axioms JsProof.Test262.ModuleTree.Controls0.callbackTick
#print axioms JsProof.Test262.ModuleTree.Controls0.callbackTickWrong
#print axioms JsProof.Test262.ModuleTree.Controls0.delayedObservation
#print axioms JsProof.Test262.ModuleTree.Controls0.delayedObservationWrong
#print axioms JsProof.Test262.ModuleTree.Controls0.independentQueues
#print axioms JsProof.Test262.ModuleTree.Controls0.independentQueuesWrong

end JsProof.Test262.ModuleTree.Controls0
