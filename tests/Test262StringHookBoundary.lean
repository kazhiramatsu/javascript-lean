import Test262StringHook
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringHook.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem descriptor : accepted "var p={}; Object.defineProperty(p, Symbol.split, {set:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){ 'x'.split(p); });" = false := by kernel_rfl

theorem constructor : accepted "var p={}; Object.defineProperty(p, Symbol.search, {get:function(){throw new Error();}});assert.throws(Test262Error,function(){ 'x'.search(p); });" = false := by kernel_rfl

theorem wrong_exception : accepted "var p={}; p[Symbol.replace]=function(){throw new Test262Error();};assert.throws(RangeError,function(){ 'x'.replace(p); });" = false := by kernel_rfl

theorem another : accepted "var p={}; Object.defineProperty(p, Symbol.search, {get:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){ 'x'.match(p); });" = false := by kernel_rfl

theorem duplicate : accepted "var p={};var token={};var t=0;var p,a; p[Symbol.split]=function(){t += 1; v=this; a=arguments; return token; }; assert.sameValue('query'.split(p,'other'),token); assert.sameValue(t,1,'count'); assert.sameValue(v,p); assert.notSameValue(a,undefined); assert.sameValue(a.length,2); assert.sameValue(a[0],'query'); assert.sameValue(a[1],'other');" = false := by kernel_rfl

theorem arrow : accepted "var p={};var token={};var t=0;var v,a; p[Symbol.split]=()=>{t += 1; v=this; a=arguments; return token; }; assert.sameValue('query'.split(p,'other'),token); assert.sameValue(t,1,'count'); assert.sameValue(v,p); assert.notSameValue(a,undefined); assert.sameValue(a.length,2); assert.sameValue(a[0],'query'); assert.sameValue(a[1],'other');" = false := by kernel_rfl

theorem reserved : accepted "var p={};var arguments={};var t=0;var v,a; p[Symbol.split]=function(){t += 1; v=this; a=arguments; return arguments; }; assert.sameValue('query'.split(p,'other'),arguments); assert.sameValue(t,1,'count'); assert.sameValue(v,p); assert.notSameValue(a,undefined); assert.sameValue(a.length,2); assert.sameValue(a[0],'query'); assert.sameValue(a[1],'other');" = false := by kernel_rfl

theorem extra_body : accepted "var p={};var token={};var t=0;var v,a; p[Symbol.split]=function(){t += 1; v=this; a=arguments;t++; return token; }; assert.sameValue('query'.split(p,'other'),token); assert.sameValue(t,1,'count'); assert.sameValue(v,p); assert.notSameValue(a,undefined); assert.sameValue(a.length,2); assert.sameValue(a[0],'query'); assert.sameValue(a[1],'other');" = false := by kernel_rfl

theorem callee_alias : accepted "var p={};var token={};var t=0;var v,a; p[Symbol.match]=function(){t += 1; v=this; a=arguments; return token; }; assert.sameValue('query'.split(p,'other'),token); assert.sameValue(t,1,'count'); assert.sameValue(v,p); assert.notSameValue(a,undefined); assert.sameValue(a.length,2); assert.sameValue(a[0],'query'); assert.sameValue(a[1],'other');" = false := by kernel_rfl

theorem indices : accepted "var p={};var token={};var t=0;var v,a; p[Symbol.split]=function(){t += 1; v=this; a=arguments; return token; }; assert.sameValue('query'.split(p,'other'),token); assert.sameValue(t,1,'count'); assert.sameValue(v,p); assert.notSameValue(a,undefined); assert.sameValue(a.length,2); assert.sameValue(a[0],'query'); assert.sameValue(a[0],'other');" = false := by kernel_rfl

theorem wrong_argument : accepted "var p={};var token={};var t=0;var v,a; p[Symbol.split]=function(){t += 1; v=this; a=this; return token; }; assert.sameValue('query'.split(p,'other'),token); assert.sameValue(t,1,'count'); assert.sameValue(v,p); assert.notSameValue(a,undefined); assert.sameValue(a.length,2); assert.sameValue(a[0],'query'); assert.sameValue(a[1],'other');" = false := by kernel_rfl

theorem postfix_line : accepted "var p={};var token={};var t=0;var v,a; p[Symbol.search]=function(){t\n++; v=this; a=arguments; return token; }; assert.sameValue('query'.search(p),token); assert.sameValue(t,1,'count'); assert.sameValue(v,p); assert.notSameValue(a,undefined); assert.sameValue(a.length,1); assert.sameValue(a[0],'query'); " = false := by kernel_rfl

theorem case : accepted "var p={};var token={};var t=0;var v,a; p[symbol.split]=function(){t += 1; v=this; a=arguments; return token; }; assert.sameValue('query'.split(p,'other'),token); assert.sameValue(t,1,'count'); assert.sameValue(v,p); assert.notSameValue(a,undefined); assert.sameValue(a.length,2); assert.sameValue(a[0],'query'); assert.sameValue(a[1],'other');" = false := by kernel_rfl

theorem shadow : accepted "var Array={};var token={};var t=0;var v,a; p[Symbol.split]=function(){t += 1; v=this; a=arguments; return token; }; assert.sameValue('query'.split(p,'other'),token); assert.sameValue(t,1,'count'); assert.sameValue(v,p); assert.notSameValue(a,undefined); assert.sameValue(a.length,2); assert.sameValue(a[0],'query'); assert.sameValue(a[1],'other');" = false := by kernel_rfl

theorem extra : accepted "var p={};var token={};var t=0;var v,a; p[Symbol.split]=function(){t += 1; v=this; a=arguments; return token; }; assert.sameValue('query'.split(p,'other'),token); assert.sameValue(t,1,'count'); assert.sameValue(v,p); assert.notSameValue(a,undefined); assert.sameValue(a.length,2); assert.sameValue(a[0],'query'); assert.sameValue(a[1],'other');p[Symbol.split]();" = false := by kernel_rfl

end JsProof.Test262.StringHook.Boundary

#print axioms JsProof.Test262.StringHook.Boundary.descriptor
#print axioms JsProof.Test262.StringHook.Boundary.constructor
#print axioms JsProof.Test262.StringHook.Boundary.wrong_exception
#print axioms JsProof.Test262.StringHook.Boundary.another
#print axioms JsProof.Test262.StringHook.Boundary.duplicate
#print axioms JsProof.Test262.StringHook.Boundary.arrow
#print axioms JsProof.Test262.StringHook.Boundary.reserved
#print axioms JsProof.Test262.StringHook.Boundary.extra_body
#print axioms JsProof.Test262.StringHook.Boundary.callee_alias
#print axioms JsProof.Test262.StringHook.Boundary.indices
#print axioms JsProof.Test262.StringHook.Boundary.wrong_argument
#print axioms JsProof.Test262.StringHook.Boundary.postfix_line
#print axioms JsProof.Test262.StringHook.Boundary.case
#print axioms JsProof.Test262.StringHook.Boundary.shadow
#print axioms JsProof.Test262.StringHook.Boundary.extra
