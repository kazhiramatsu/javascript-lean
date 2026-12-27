import Test262ModuleNamespacePass
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleNamespace.Boundary

theorem reject_shadowObject : check [⟨"./root.js",r##"import * as ns from './root.js'; var Object=1; assert.sameValue(Object.isExtensible(ns),false);"##⟩] = false := by kernel_rfl

theorem reject_shadowReflect : check [⟨"./root.js",r##"import * as ns from './root.js'; let Reflect=1; assert.sameValue(Reflect.has(ns,'x'),false);"##⟩] = false := by kernel_rfl

theorem reject_shadowSymbol : check [⟨"./root.js",r##"import * as ns from './root.js'; let Symbol; assert.sameValue(ns[Symbol.toStringTag],'Module');"##⟩] = false := by kernel_rfl

theorem reject_shadowString : check [⟨"./root.js",r##"import * as ns from './root.js'; const String=0; assert.sameValue(ns.z,undefined);"##⟩] = false := by kernel_rfl

theorem reject_noBinding : check [⟨"./root.js",r##"import * as ns from './root.js'; assert.sameValue(Reflect.has(absent,'foo'),false);"##⟩] = false := by kernel_rfl

theorem reject_noResult : check [⟨"./root.js",r##"import * as ns from './root.js'; Object.preventExtensions(ns);"##⟩] = false := by kernel_rfl

theorem reject_alienReceiver : check [⟨"./root.js",r##"import * as ns from './root.js'; var x={}; assert.sameValue(Object.getPrototypeOf(x),null);"##⟩] = false := by kernel_rfl

theorem reject_absentObject : check [⟨"./root.js",r##"import * as ns from './root.js'; var x=0; assert.throws(TypeError,function(){Object.setPrototypeOf(ns,x);});"##⟩] = false := by kernel_rfl

theorem reject_unknownSymbol : check [⟨"./root.js",r##"import * as ns from './root.js'; assert.sameValue(ns[Symbol.missing],undefined);"##⟩] = false := by kernel_rfl

theorem reject_freshIdentity : check [⟨"./root.js",r##"import * as ns from './root.js'; var s=Symbol('a'); assert.sameValue(s,s);"##⟩] = false := by kernel_rfl

theorem reject_exportedSnapshot : check [⟨"./root.js",r##"import * as ns from './root.js'; var d=Object.getOwnPropertyDescriptor(ns,'x');export {d};assert.sameValue(d,undefined);"##⟩] = false := by kernel_rfl

theorem reject_aliasedDescriptor : check [⟨"./root.js",r##"import * as ns from './root.js'; var d=Object.getOwnPropertyDescriptor(ns,'x');var d2=d;assert.sameValue(d2,undefined);"##⟩] = false := by kernel_rfl

theorem reject_mutateSnapshot : check [⟨"./root.js",r##"import * as ns from './root.js'; export var x=9;var d=Object.getOwnPropertyDescriptor(ns,'x');d.value=3;assert.sameValue(ns.x,9);"##⟩] = false := by kernel_rfl

theorem reject_missingMember : check [⟨"./root.js",r##"import * as ns from './root.js'; assert.throws(ReferenceError,function(){ns.missing;});"##⟩] = false := by kernel_rfl

theorem reject_uninitOrdinaryRead : check [⟨"./root.js",r##"import * as ns from './root.js'; assert.sameValue(ns.x,undefined);export let x;"##⟩] = false := by kernel_rfl

theorem reject_unknownThrow : check [⟨"./root.js",r##"import * as ns from './root.js'; assert.throws(TypeError,function(){unknown(ns);});"##⟩] = false := by kernel_rfl

theorem reject_writeNoSemicolon : check [⟨"./root.js",r##"import * as ns from './root.js'; assert.throws(TypeError,function(){ns.z=1 ns.y=1;});"##⟩] = false := by kernel_rfl

theorem reject_unsupportedOperator : check [⟨"./root.js",r##"import * as ns from './root.js'; assert.assert(ns.x==1);"##⟩] = false := by kernel_rfl

theorem reject_callback : check [⟨"./root.js",r##"import * as ns from './root.js'; assert.sameValue(Reflect.defineProperty(ns,'x',{value:f()}),false);"##⟩] = false := by kernel_rfl

theorem reject_duplicateField : check [⟨"./root.js",r##"import * as ns from './root.js'; assert.sameValue(Reflect.defineProperty(ns,'x',{value:1,value:2}),false);"##⟩] = false := by kernel_rfl

theorem reject_badEllipsis : check [⟨"./root.js",r##"import * as ns from './root.js'; const xs=['x'];for(const k of ([. . .xs,Symbol.toStringTag])){assert.sameValue(Reflect.defineProperty(ns,k,{}),true);}"##⟩] = false := by kernel_rfl

theorem reject_helperShadowInLoop : check [⟨"./root.js",r##"import * as ns from './root.js'; for(const Object of ['a']){assert.sameValue(Object.defineProperty(ns,Object,{}),ns);}"##⟩] = false := by kernel_rfl

theorem reject_loopTdz : check [⟨"./root.js",r##"import * as ns from './root.js'; const xs=['x'];for(const xs of xs){assert.sameValue(Reflect.defineProperty(ns,xs,{}),false);}"##⟩] = false := by kernel_rfl

theorem reject_indexCapture : check [⟨"./root.js",r##"import * as ns from './root.js'; const a=['a'];for(let i=1;i<a.length+2;j++){assert.throws(TypeError,function(){Object.freeze(ns);});}"##⟩] = false := by kernel_rfl

theorem reject_breakInGetter : check [⟨"./root.js",r##"import * as ns from './root.js'; class A{constructor(){return ns;}get x(){throw 1;}}assert.sameValue(ns.x,undefined);"##⟩] = false := by kernel_rfl

theorem reject_noSuper : check [⟨"./root.js",r##"import * as ns from './root.js'; class A{constructor(){return ns;}}class B extends A{constructor(){super.x=1;}}assert.throws(ReferenceError,function(){new B();});"##⟩] = false := by kernel_rfl

theorem reject_returnLineBreak : check [⟨"./root.js",r##"import * as ns from './root.js'; class A{constructor(){return
 ns;}}class B extends A{constructor(){super();super.x=1;}}assert.throws(TypeError,function(){new B();});"##⟩] = false := by kernel_rfl

theorem reject_setterShadow : check [⟨"./root.js",r##"import * as ns from './root.js'; class A{constructor(){return ns;}set x(v){v=v;}}assert.sameValue(ns.x,undefined);"##⟩] = false := by kernel_rfl

theorem reject_inheritedLegacy : check [⟨"./root.js",r##"import * as ns from './root.js'; class A{constructor(){return ns;}}class B extends A{constructor(){super(); super.__proto__=1;}}assert.throws(TypeError,function(){new B();});"##⟩] = false := by kernel_rfl

theorem reject_trailingUnsupported : check [⟨"./root.js",r##"import * as ns from './root.js'; assert.sameValue(ns.no,undefined); f();"##⟩] = false := by kernel_rfl

end JsProof.Test262.ModuleNamespace.Boundary

#print axioms JsProof.Test262.ModuleNamespace.Boundary.reject_shadowObject
#print axioms JsProof.Test262.ModuleNamespace.Boundary.reject_shadowReflect
#print axioms JsProof.Test262.ModuleNamespace.Boundary.reject_shadowSymbol
#print axioms JsProof.Test262.ModuleNamespace.Boundary.reject_shadowString
#print axioms JsProof.Test262.ModuleNamespace.Boundary.reject_noBinding
#print axioms JsProof.Test262.ModuleNamespace.Boundary.reject_noResult
#print axioms JsProof.Test262.ModuleNamespace.Boundary.reject_alienReceiver
#print axioms JsProof.Test262.ModuleNamespace.Boundary.reject_absentObject
#print axioms JsProof.Test262.ModuleNamespace.Boundary.reject_unknownSymbol
#print axioms JsProof.Test262.ModuleNamespace.Boundary.reject_freshIdentity
#print axioms JsProof.Test262.ModuleNamespace.Boundary.reject_exportedSnapshot
#print axioms JsProof.Test262.ModuleNamespace.Boundary.reject_aliasedDescriptor
#print axioms JsProof.Test262.ModuleNamespace.Boundary.reject_mutateSnapshot
#print axioms JsProof.Test262.ModuleNamespace.Boundary.reject_missingMember
#print axioms JsProof.Test262.ModuleNamespace.Boundary.reject_uninitOrdinaryRead
#print axioms JsProof.Test262.ModuleNamespace.Boundary.reject_unknownThrow
#print axioms JsProof.Test262.ModuleNamespace.Boundary.reject_writeNoSemicolon
#print axioms JsProof.Test262.ModuleNamespace.Boundary.reject_unsupportedOperator
#print axioms JsProof.Test262.ModuleNamespace.Boundary.reject_callback
#print axioms JsProof.Test262.ModuleNamespace.Boundary.reject_duplicateField
#print axioms JsProof.Test262.ModuleNamespace.Boundary.reject_badEllipsis
#print axioms JsProof.Test262.ModuleNamespace.Boundary.reject_helperShadowInLoop
#print axioms JsProof.Test262.ModuleNamespace.Boundary.reject_loopTdz
#print axioms JsProof.Test262.ModuleNamespace.Boundary.reject_indexCapture
#print axioms JsProof.Test262.ModuleNamespace.Boundary.reject_breakInGetter
#print axioms JsProof.Test262.ModuleNamespace.Boundary.reject_noSuper
#print axioms JsProof.Test262.ModuleNamespace.Boundary.reject_returnLineBreak
#print axioms JsProof.Test262.ModuleNamespace.Boundary.reject_setterShadow
#print axioms JsProof.Test262.ModuleNamespace.Boundary.reject_inheritedLegacy
#print axioms JsProof.Test262.ModuleNamespace.Boundary.reject_trailingUnsupported
