import Test262ModuleGlobalProbe
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleGlobal.Controls

theorem hostInherited : probe [⟨"./root.js",r#"var g=fnGlobalObject(); assert.sameValue(__proto__,undefined); var __proto__=8; assert.sameValue(Object.getOwnPropertyDescriptor(g,'__proto__'),undefined); assert.sameValue(__proto__,8);"#⟩] = some true := by kernel_rfl

theorem hostInheritedWrong : probe [⟨"./root.js",r#"var g=fnGlobalObject(); assert.sameValue(__proto__,undefined); var __proto__=8; assert.sameValue(Object.getOwnPropertyDescriptor(g,'__proto__'),undefined); assert.sameValue(__proto__,0);"#⟩] = some false := by kernel_rfl

theorem hostVar : probe [⟨"./root.js",r#"var g=fnGlobalObject(); var x=3; x=5; assert.sameValue(x,5); assert.sameValue(g.x,undefined);"#⟩] = some true := by kernel_rfl

theorem hostVarWrong : probe [⟨"./root.js",r#"var g=fnGlobalObject(); var x=3; x=5; assert.sameValue(x,5); assert.sameValue(g.x,5);"#⟩] = some false := by kernel_rfl

theorem hostGlobal : probe [⟨"./root.js",r#"var g=fnGlobalObject(); var x=9; g.x=7; assert.sameValue(x,9); assert.sameValue(g.x,7);"#⟩] = some true := by kernel_rfl

theorem hostGlobalWrong : probe [⟨"./root.js",r#"var g=fnGlobalObject(); var x=9; g.x=7; assert.sameValue(x,9); assert.sameValue(g.x,9);"#⟩] = some false := by kernel_rfl

theorem hostLocalOnly : probe [⟨"./root.js",r#"var g=fnGlobalObject(); let value=9; value=2; assert.sameValue(Object.getOwnPropertyDescriptor(g,'value'),undefined);"#⟩] = some true := by kernel_rfl

theorem hostLocalOnlyWrong : probe [⟨"./root.js",r#"var g=fnGlobalObject(); let value=9; value=2; g.value=undefined; assert.sameValue(Object.getOwnPropertyDescriptor(g,'value'),undefined);"#⟩] = some false := by kernel_rfl

theorem hostAlias : probe [⟨"./root.js",r#"var g=fnGlobalObject(); var also=g; also.score=6; assert.sameValue(fnGlobalObject().score,6);"#⟩] = some true := by kernel_rfl

theorem hostAliasWrong : probe [⟨"./root.js",r#"var g=fnGlobalObject(); var also=g; also.score=6; assert.sameValue(fnGlobalObject().score,undefined);"#⟩] = some false := by kernel_rfl

theorem hostRealm : probe [⟨"./root.js",r#"var g=fnGlobalObject(); var dyn=new Function("return this;")(); assert.sameValue(dyn,g);"#⟩] = some true := by kernel_rfl

theorem hostRealmWrong : probe [⟨"./root.js",r#"var g=fnGlobalObject(); var dyn=new Function("return this;")(); assert.sameValue(dyn,undefined);"#⟩] = some false := by kernel_rfl

theorem hostUpdate : probe [⟨"./root.js",r#"import {n as x,n as y} from './store.mjs'; assert.sameValue(x,1); fnGlobalObject().change(); assert.sameValue(y,3); assert.sameValue(x,3);"#⟩, ⟨"./store.mjs",r#"export let n=1; Function("return this;")().change=function(){n=3;};"#⟩] = some true := by kernel_rfl

theorem hostUpdateWrong : probe [⟨"./root.js",r#"import {n as x,n as y} from './store.mjs'; assert.sameValue(x,1); fnGlobalObject().change(); assert.sameValue(y,3); assert.sameValue(x,1);"#⟩, ⟨"./store.mjs",r#"export let n=1; Function("return this;")().change=function(){n=3;};"#⟩] = some false := by kernel_rfl

theorem hostShared : probe [⟨"./root.js",r#"import './a.js'; import './b.js'; import './a.js'; assert.sameValue(fnGlobalObject().log,'AB');"#⟩, ⟨"./a.js",r#"Function("return this;")().log='A';"#⟩, ⟨"./b.js",r#"Function("return this;")().log+='B';"#⟩] = some true := by kernel_rfl

theorem hostSharedWrong : probe [⟨"./root.js",r#"import './a.js'; import './b.js'; import './a.js'; assert.sameValue(fnGlobalObject().log,'ABA');"#⟩, ⟨"./a.js",r#"Function("return this;")().log='A';"#⟩, ⟨"./b.js",r#"Function("return this;")().log+='B';"#⟩] = some false := by kernel_rfl

theorem hostOrder : probe [⟨"./root.js",r#"import './b.js'; import './a.js'; assert.sameValue(fnGlobalObject().log,'BA');"#⟩, ⟨"./a.js",r#"Function("return this;")().log+='A';"#⟩, ⟨"./b.js",r#"Function("return this;")().log='B';"#⟩] = some true := by kernel_rfl

theorem hostOrderWrong : probe [⟨"./root.js",r#"import './b.js'; import './a.js'; assert.sameValue(fnGlobalObject().log,'AB');"#⟩, ⟨"./a.js",r#"Function("return this;")().log+='A';"#⟩, ⟨"./b.js",r#"Function("return this;")().log='B';"#⟩] = some false := by kernel_rfl

theorem hostCycle : probe [⟨"./root.js",r#"import './a.js'; var g=fnGlobalObject(); g.seq+='Y'; assert.sameValue(g.seq,'XY');"#⟩, ⟨"./a.js",r#"import './root.js'; Function("return this;")().seq='X';"#⟩] = some true := by kernel_rfl

theorem hostCycleWrong : probe [⟨"./root.js",r#"import './a.js'; var g=fnGlobalObject(); g.seq+='Y'; assert.sameValue(g.seq,'YX');"#⟩, ⟨"./a.js",r#"import './root.js'; Function("return this;")().seq='X';"#⟩] = some false := by kernel_rfl

end JsProof.Test262.ModuleGlobal.Controls

#print axioms JsProof.Test262.ModuleGlobal.Controls.hostInherited
#print axioms JsProof.Test262.ModuleGlobal.Controls.hostInheritedWrong
#print axioms JsProof.Test262.ModuleGlobal.Controls.hostVar
#print axioms JsProof.Test262.ModuleGlobal.Controls.hostVarWrong
#print axioms JsProof.Test262.ModuleGlobal.Controls.hostGlobal
#print axioms JsProof.Test262.ModuleGlobal.Controls.hostGlobalWrong
#print axioms JsProof.Test262.ModuleGlobal.Controls.hostLocalOnly
#print axioms JsProof.Test262.ModuleGlobal.Controls.hostLocalOnlyWrong
#print axioms JsProof.Test262.ModuleGlobal.Controls.hostAlias
#print axioms JsProof.Test262.ModuleGlobal.Controls.hostAliasWrong
#print axioms JsProof.Test262.ModuleGlobal.Controls.hostRealm
#print axioms JsProof.Test262.ModuleGlobal.Controls.hostRealmWrong
#print axioms JsProof.Test262.ModuleGlobal.Controls.hostUpdate
#print axioms JsProof.Test262.ModuleGlobal.Controls.hostUpdateWrong
#print axioms JsProof.Test262.ModuleGlobal.Controls.hostShared
#print axioms JsProof.Test262.ModuleGlobal.Controls.hostSharedWrong
#print axioms JsProof.Test262.ModuleGlobal.Controls.hostOrder
#print axioms JsProof.Test262.ModuleGlobal.Controls.hostOrderWrong
#print axioms JsProof.Test262.ModuleGlobal.Controls.hostCycle
#print axioms JsProof.Test262.ModuleGlobal.Controls.hostCycleWrong
