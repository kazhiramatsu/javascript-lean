import Test262ModuleNamespaceProbe
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleNamespace.Controls

theorem frozenEmpty : probe [⟨"./root.js",r#"import * as ns from './root.js'; assert.sameValue(Object.isFrozen(ns),true);"#⟩] = some true := by kernel_rfl

theorem frozenEmptyWrong : probe [⟨"./root.js",r#"import * as ns from './root.js'; assert.sameValue(Object.isFrozen(ns),false);"#⟩] = some false := by kernel_rfl

theorem unfrozenExport : probe [⟨"./root.js",r#"import * as ns from './root.js'; export let x=1; assert.sameValue(Object.isFrozen(ns),false);"#⟩] = some true := by kernel_rfl

theorem unfrozenExportWrong : probe [⟨"./root.js",r#"import * as ns from './root.js'; export let x=1; assert.sameValue(Object.isFrozen(ns),true);"#⟩] = some false := by kernel_rfl

theorem freezeThrow : probe [⟨"./root.js",r#"import * as ns from './root.js'; export let x=1; assert.throws(TypeError,function(){Object.freeze(ns);});"#⟩] = some true := by kernel_rfl

theorem freezeThrowWrong : probe [⟨"./root.js",r#"import * as ns from './root.js'; export let x=1; assert.throws(ReferenceError,function(){Object.freeze(ns);});"#⟩] = some false := by kernel_rfl

theorem repeatFreeze : probe [⟨"./root.js",r#"import * as ns from './root.js'; export let x=1; const xs=['x']; for(let i=1;i<xs.length+3;i++){assert.throws(TypeError,function(){Object.freeze(ns);});} assert.sameValue(Object.isFrozen(ns),false);"#⟩] = some true := by kernel_rfl

theorem repeatFreezeWrong : probe [⟨"./root.js",r#"import * as ns from './root.js'; export let x=1; const xs=['x']; for(let i=1;i<xs.length+3;i++){assert.throws(TypeError,function(){Object.freeze(ns);});} assert.sameValue(Object.isFrozen(ns),true);"#⟩] = some false := by kernel_rfl

theorem iterDefinition : probe [⟨"./root.js",r#"import * as ns from './root.js'; export let x=1; for(const key of ['x']){assert.sameValue(Object.defineProperty(ns,key,{}),ns);} assert.sameValue(ns.x,1);"#⟩] = some true := by kernel_rfl

theorem iterDefinitionWrong : probe [⟨"./root.js",r#"import * as ns from './root.js'; export let x=1; for(const key of ['x']){assert.sameValue(Object.defineProperty(ns,key,{}),ns);} assert.sameValue(ns.x,4);"#⟩] = some false := by kernel_rfl

theorem superSetter : probe [⟨"./root.js",r#"import * as ns from './root.js'; var got; class A {constructor(){return ns;} set x(v){got=v;}} class B extends A {constructor(){super();super.x=16;}} new B(); export let x=3; assert.sameValue(got,16);"#⟩] = some true := by kernel_rfl

theorem superSetterWrong : probe [⟨"./root.js",r#"import * as ns from './root.js'; var got; class A {constructor(){return ns;} set x(v){got=v;}} class B extends A {constructor(){super();super.x=16;}} new B(); export let x=3; assert.sameValue(got,3);"#⟩] = some false := by kernel_rfl

theorem superThis : probe [⟨"./root.js",r#"import * as ns from './root.js'; var got; class A {constructor(){return ns;} set x(v){got=this;}} class B extends A {constructor(){super();super.x=16;}} new B(); export let x=3; assert.sameValue(got,ns);"#⟩] = some true := by kernel_rfl

theorem superThisWrong : probe [⟨"./root.js",r#"import * as ns from './root.js'; var got; class A {constructor(){return ns;} set x(v){got=this;}} class B extends A {constructor(){super();super.x=16;}} new B(); export let x=3; assert.sameValue(got,undefined);"#⟩] = some false := by kernel_rfl

theorem greekOrder : probe [⟨"./root.js",r#"import * as ns from './root.js'; var t; export { t as π, t as λ, t as zz }; var keys=Object.getOwnPropertyNames(ns); assert.sameValue(keys[1],'λ');"#⟩] = some true := by kernel_rfl

theorem greekOrderWrong : probe [⟨"./root.js",r#"import * as ns from './root.js'; var t; export { t as π, t as λ, t as zz }; var keys=Object.getOwnPropertyNames(ns); assert.sameValue(keys[1],'π');"#⟩] = some false := by kernel_rfl

theorem viaStar : probe [⟨"./root.js",r#"import * as ns from './a.mjs'; assert.sameValue(Reflect.has(ns,'default'),false);"#⟩, ⟨"./a.mjs",r#"export * from './b.js';"#⟩, ⟨"./b.js",r#"export default 1;"#⟩] = some true := by kernel_rfl

theorem viaStarWrong : probe [⟨"./root.js",r#"import * as ns from './a.mjs'; assert.sameValue(Reflect.has(ns,'default'),true);"#⟩, ⟨"./a.mjs",r#"export * from './b.js';"#⟩, ⟨"./b.js",r#"export default 1;"#⟩] = some false := by kernel_rfl

theorem nestedSpace : probe [⟨"./root.js",r#"import * as ns from './a.mjs'; assert.sameValue('f' in ns.inner,true);"#⟩, ⟨"./a.mjs",r#"export * as inner from './b.js';"#⟩, ⟨"./b.js",r#"export let f;"#⟩] = some true := by kernel_rfl

theorem nestedSpaceWrong : probe [⟨"./root.js",r#"import * as ns from './a.mjs'; assert.sameValue('f' in ns.inner,false);"#⟩, ⟨"./a.mjs",r#"export * as inner from './b.js';"#⟩, ⟨"./b.js",r#"export let f;"#⟩] = some false := by kernel_rfl

end JsProof.Test262.ModuleNamespace.Controls

#print axioms JsProof.Test262.ModuleNamespace.Controls.frozenEmpty
#print axioms JsProof.Test262.ModuleNamespace.Controls.frozenEmptyWrong
#print axioms JsProof.Test262.ModuleNamespace.Controls.unfrozenExport
#print axioms JsProof.Test262.ModuleNamespace.Controls.unfrozenExportWrong
#print axioms JsProof.Test262.ModuleNamespace.Controls.freezeThrow
#print axioms JsProof.Test262.ModuleNamespace.Controls.freezeThrowWrong
#print axioms JsProof.Test262.ModuleNamespace.Controls.repeatFreeze
#print axioms JsProof.Test262.ModuleNamespace.Controls.repeatFreezeWrong
#print axioms JsProof.Test262.ModuleNamespace.Controls.iterDefinition
#print axioms JsProof.Test262.ModuleNamespace.Controls.iterDefinitionWrong
#print axioms JsProof.Test262.ModuleNamespace.Controls.superSetter
#print axioms JsProof.Test262.ModuleNamespace.Controls.superSetterWrong
#print axioms JsProof.Test262.ModuleNamespace.Controls.superThis
#print axioms JsProof.Test262.ModuleNamespace.Controls.superThisWrong
#print axioms JsProof.Test262.ModuleNamespace.Controls.greekOrder
#print axioms JsProof.Test262.ModuleNamespace.Controls.greekOrderWrong
#print axioms JsProof.Test262.ModuleNamespace.Controls.viaStar
#print axioms JsProof.Test262.ModuleNamespace.Controls.viaStarWrong
#print axioms JsProof.Test262.ModuleNamespace.Controls.nestedSpace
#print axioms JsProof.Test262.ModuleNamespace.Controls.nestedSpaceWrong
