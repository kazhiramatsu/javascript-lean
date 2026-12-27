import Test262StringHook
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringHook.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem record_one : checked r#"var p={};var token={};var t=0;var v,a; p[Symbol.match]=function(){t += 1; v=this; a=arguments; return token; }; assert.sameValue('query'.match(p),token); assert.sameValue(t,1,'count'); assert.sameValue(v,p); assert.notSameValue(a,undefined); assert.sameValue(a.length,1); assert.sameValue(a[0],'query'); "# = some true := by kernel_rfl

theorem record_alias : checked r#"var p={};var token={};var t=0;var v,a; p[Symbol.matchAll]=function(){t++; v=this; a=arguments; return token; }; var s='query'; assert.sameValue(s.matchAll(p),token); assert.sameValue(t,1,'count'); assert.sameValue(v,p); assert.notSameValue(a,undefined); assert.sameValue(a.length,1); assert.sameValue(a[0],s); "# = some true := by kernel_rfl

theorem record_return : checked r#"var p={};var token={};var t=0;var v,a; p[Symbol.search]=function(){t++; v=this; a=arguments; return token; }; assert.sameValue('query'.search(p),token); assert.sameValue(t,1,'count'); assert.sameValue(v,p); assert.notSameValue(a,undefined); assert.sameValue(a.length,1); assert.sameValue(a[0],'query'); "# = some true := by kernel_rfl

theorem record_pair : checked r#"var p={};var token={};var t=0;var v,a; p[Symbol.split]=function(){t += 1; v=this; a=arguments; return token; }; assert.sameValue('query'.split(p,'other'),token);  assert.sameValue(v,p); assert.notSameValue(a,undefined); assert.sameValue(a.length,2); assert.sameValue(a[0],'query'); assert.sameValue(a[1],'other');"# = some true := by kernel_rfl

theorem record_all : checked r#"var p={};var token={};var t=0;var v,a; p[Symbol.replace]=function(){t += 1; v=this; a=arguments; return token; }; assert.sameValue('query'.replaceAll(p,'other'),token); assert.sameValue(t,1,'count'); assert.sameValue(v,p); assert.notSameValue(a,undefined); assert.sameValue(a.length,2); assert.sameValue(a[0],'query'); assert.sameValue(a[1],'other');"# = some true := by kernel_rfl

theorem record_default : checked r#"var p={};var token={};var t=0;var v,a; p[Symbol.replace]=function(){t += 1; v=this; a=arguments; return token; }; assert.sameValue('query'.replace(p),token); assert.sameValue(t,1,'count'); assert.sameValue(v,p); assert.notSameValue(a,undefined); assert.sameValue(a.length,2); assert.sameValue(a[0],'query'); assert.sameValue(a[1],undefined);"# = some true := by kernel_rfl

theorem record_offset : checked r#"var p={};var token={};var t=0;var v,a; p[Symbol.split]=function(){t += 1; v=this; a=arguments; return token; }; assert.sameValue('query'.split(p,'other'),token); assert.sameValue(t,1,'count'); assert.sameValue(v,p); assert.notSameValue(a,undefined); assert.sameValue(a.length,2); assert.sameValue(a[0],'query'); assert.sameValue(a[1],'query');"# = some false := by kernel_rfl

theorem record_receiver : checked r#"var p={};var token={};var t=0;var v,a; p[Symbol.split]=function(){t += 1; v=this; a=arguments; return token; }; assert.sameValue('query'.split(p,'other'),token); assert.sameValue(t,1,'count'); assert.sameValue(v,p); assert.notSameValue(a,undefined); assert.sameValue(a.length,2); assert.sameValue(a[0],'other'); assert.sameValue(a[1],'other');"# = some false := by kernel_rfl

theorem record_count : checked r#"var p={};var token={};var t=0;var v,a; p[Symbol.split]=function(){t += 1; v=this; a=arguments; return token; }; assert.sameValue('query'.split(p,'other'),token); assert.sameValue(t,2,'count'); assert.sameValue(v,p); assert.notSameValue(a,undefined); assert.sameValue(a.length,2); assert.sameValue(a[0],'query'); assert.sameValue(a[1],'other');"# = some false := by kernel_rfl

theorem record_undefined : checked r#"var p={};var token={};var t=0;var v,a; p[Symbol.replace]=function(){t += 1; v=this; a=arguments; return token; }; assert.sameValue('query'.replace(p),token); assert.sameValue(t,1,'count'); assert.sameValue(v,p); assert.notSameValue(a,undefined); assert.sameValue(a.length,2); assert.sameValue(a[0],'query'); assert.sameValue(a[1],'undefined');"# = some false := by kernel_rfl

end JsProof.Test262.StringHook.Controls

#print axioms JsProof.Test262.StringHook.Controls.record_one
#print axioms JsProof.Test262.StringHook.Controls.record_alias
#print axioms JsProof.Test262.StringHook.Controls.record_return
#print axioms JsProof.Test262.StringHook.Controls.record_pair
#print axioms JsProof.Test262.StringHook.Controls.record_all
#print axioms JsProof.Test262.StringHook.Controls.record_default
#print axioms JsProof.Test262.StringHook.Controls.record_offset
#print axioms JsProof.Test262.StringHook.Controls.record_receiver
#print axioms JsProof.Test262.StringHook.Controls.record_count
#print axioms JsProof.Test262.StringHook.Controls.record_undefined
