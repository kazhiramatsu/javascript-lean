import Test262ModuleJSON
import Test262Reflexivity

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleJSON.Controls0

theorem negativeZero : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(x,-0);"#⟩, ⟨"./lib.json",r#"-0.0"#⟩] = some true := by kernel_rfl
theorem negativeZeroWrong : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(x,0);"#⟩, ⟨"./lib.json",r#"-0.0"#⟩] = some false := by kernel_rfl
theorem decimal : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(x,-1.2345);"#⟩, ⟨"./lib.json",r#" -1234.500e-003 "#⟩] = some true := by kernel_rfl
theorem decimalWrong : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(x,-1.2344);"#⟩, ⟨"./lib.json",r#" -1234.500e-003 "#⟩] = some false := by kernel_rfl
theorem nested : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(Object.getPrototypeOf(x[0].b),Array.prototype);"#⟩, ⟨"./lib.json",r#"[{"b":[]}]"#⟩] = some true := by kernel_rfl
theorem nestedWrong : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(Object.getPrototypeOf(x[0].b),Object.prototype);"#⟩, ⟨"./lib.json",r#"[{"b":[]}]"#⟩] = some false := by kernel_rfl
theorem protoKey : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(Object.getPrototypeOf(x),Object.prototype);assert.sameValue(x.__proto__.p,1);"#⟩, ⟨"./lib.json",r#"{"__proto__":{"p":1}}"#⟩] = some true := by kernel_rfl
theorem protoKeyWrong : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(Object.getPrototypeOf(x),Object.prototype);assert.sameValue(x.__proto__.p,0);"#⟩, ⟨"./lib.json",r#"{"__proto__":{"p":1}}"#⟩] = some false := by kernel_rfl
theorem spaceCount : probe .plain [⟨"./root.js",r#"import * as ns from './lib.json' with {type:'json'};assert.sameValue(ns.default,262);assert.sameValue(Object.getOwnPropertyNames(ns).length,1);"#⟩, ⟨"./lib.json",r#"262"#⟩] = some true := by kernel_rfl
theorem spaceCountWrong : probe .plain [⟨"./root.js",r#"import * as ns from './lib.json' with {type:'json'};assert.sameValue(ns.default,262);assert.sameValue(Object.getOwnPropertyNames(ns).length,2);"#⟩, ⟨"./lib.json",r#"262"#⟩] = some false := by kernel_rfl
theorem readAliases : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};import * as ns from './lib.json' with {type:'json'};x.k=true;assert.sameValue(ns.default.k,true);"#⟩, ⟨"./lib.json",r#"{}"#⟩] = some true := by kernel_rfl
theorem readAliasesWrong : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};import * as ns from './lib.json' with {type:'json'};x.k=true;assert.sameValue(ns.default.k,false);"#⟩, ⟨"./lib.json",r#"{}"#⟩] = some false := by kernel_rfl
theorem arrayWrite : probe .property [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};x.p='v';verifyProperty(x,'p',{value:'v',writable:true,enumerable:true,configurable:true});"#⟩, ⟨"./lib.json",r#"[]"#⟩] = some true := by kernel_rfl
theorem arrayWriteWrong : probe .property [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};x.p='v';verifyProperty(x,'p',{value:'v',writable:true,enumerable:true,configurable:false});"#⟩, ⟨"./lib.json",r#"[]"#⟩] = some false := by kernel_rfl
theorem removed : probe .property [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};verifyProperty(x,'p',{value:'v',writable:true,enumerable:true,configurable:true});assert.sameValue(Object.getOwnPropertyNames(x).length,0);"#⟩, ⟨"./lib.json",r#"{"p":"v"}"#⟩] = some true := by kernel_rfl
theorem removedWrong : probe .property [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};verifyProperty(x,'p',{value:'v',writable:true,enumerable:true,configurable:true});assert.sameValue(Object.getOwnPropertyNames(x).length,1);"#⟩, ⟨"./lib.json",r#"{"p":"v"}"#⟩] = some false := by kernel_rfl
theorem byReferrer : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};import './dep.js';assert.sameValue(globalThis.viaSecondModule,x);"#⟩, ⟨"./dep.js",r#"import y from './lib.json' with {type:'json'};globalThis.viaSecondModule=y;"#⟩, ⟨"./lib.json",r#"{"p":"v"}"#⟩] = some true := by kernel_rfl
theorem byReferrerWrong : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};import './dep.js';assert.sameValue(globalThis.viaSecondModule,null);"#⟩, ⟨"./dep.js",r#"import y from './lib.json' with {type:'json'};globalThis.viaSecondModule=y;"#⟩, ⟨"./lib.json",r#"{"p":"v"}"#⟩] = some false := by kernel_rfl
theorem byCallback : probe .asynchronous [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};import './dep.js';assert.sameValue(x,globalThis.viaSecondModule);import('./lib.json',{with:{type:'json'}}).then(function(m){assert.sameValue(m.default,x);}).then($DONE,$DONE);"#⟩, ⟨"./dep.js",r#"import y from './lib.json' with {type:'json'};globalThis.viaSecondModule=y;"#⟩, ⟨"./lib.json",r#"{"p":"v"}"#⟩] = some true := by kernel_rfl
theorem byCallbackWrong : probe .asynchronous [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};import './dep.js';assert.sameValue(x,globalThis.viaSecondModule);import('./lib.json',{with:{type:'json'}}).then(function(m){assert.sameValue(m.default,null);}).then($DONE,$DONE);"#⟩, ⟨"./dep.js",r#"import y from './lib.json' with {type:'json'};globalThis.viaSecondModule=y;"#⟩, ⟨"./lib.json",r#"{"p":"v"}"#⟩] = some false := by kernel_rfl

#print axioms JsProof.Test262.ModuleJSON.Controls0.negativeZero
#print axioms JsProof.Test262.ModuleJSON.Controls0.negativeZeroWrong
#print axioms JsProof.Test262.ModuleJSON.Controls0.decimal
#print axioms JsProof.Test262.ModuleJSON.Controls0.decimalWrong
#print axioms JsProof.Test262.ModuleJSON.Controls0.nested
#print axioms JsProof.Test262.ModuleJSON.Controls0.nestedWrong
#print axioms JsProof.Test262.ModuleJSON.Controls0.protoKey
#print axioms JsProof.Test262.ModuleJSON.Controls0.protoKeyWrong
#print axioms JsProof.Test262.ModuleJSON.Controls0.spaceCount
#print axioms JsProof.Test262.ModuleJSON.Controls0.spaceCountWrong
#print axioms JsProof.Test262.ModuleJSON.Controls0.readAliases
#print axioms JsProof.Test262.ModuleJSON.Controls0.readAliasesWrong
#print axioms JsProof.Test262.ModuleJSON.Controls0.arrayWrite
#print axioms JsProof.Test262.ModuleJSON.Controls0.arrayWriteWrong
#print axioms JsProof.Test262.ModuleJSON.Controls0.removed
#print axioms JsProof.Test262.ModuleJSON.Controls0.removedWrong
#print axioms JsProof.Test262.ModuleJSON.Controls0.byReferrer
#print axioms JsProof.Test262.ModuleJSON.Controls0.byReferrerWrong
#print axioms JsProof.Test262.ModuleJSON.Controls0.byCallback
#print axioms JsProof.Test262.ModuleJSON.Controls0.byCallbackWrong

end JsProof.Test262.ModuleJSON.Controls0
