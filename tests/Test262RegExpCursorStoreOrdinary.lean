import Test262RegExpCursorStore
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpCursorStore.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpCursorStore.lexAll s | none
  let c ← RegExpCursorStore.parse ts
  return RegExpCursorStore.check c

theorem hook : checked r#"var hit=false;var cell={valueOf:function(){hit=true;return 2;}};var exp=/q/g;var prop,result;exp.lastIndex=cell;assert.sameValue(exp.exec("qzqq").length,1);assert.sameValue(hit,true);assert.sameValue(exp.lastIndex,3);"# = some true := by kernel_rfl
theorem uncoerced : checked r#"var hit=false;var cell={valueOf:function(){hit=true;return 2;}};var exp=/q/g;var prop,result;prop=Object.getOwnPropertyDescriptor(exp,"lastIndex");assert.sameValue(prop.enumerable,false);assert.sameValue(prop.configurable,false);assert.sameValue(prop.value,0);assert.sameValue(prop.writable,true);exp.lastIndex=cell;assert.sameValue(exp.lastIndex,cell);prop=Object.getOwnPropertyDescriptor(exp,"lastIndex");assert.sameValue(prop.enumerable,false);assert.sameValue(prop.configurable,false);assert.sameValue(prop.value,cell);assert.sameValue(prop.writable,true);assert.sameValue(hit,false);"# = some true := by kernel_rfl
theorem fraction : checked r#"var hit=false;var cell={valueOf:function(){hit=true;return 2;}};var exp=/q/g;var prop,result;exp.lastIndex=-0.6;assert.sameValue(exp.lastIndex,-0.6);result=exp.exec("qqq");assert.sameValue(Array.isArray(result),true);assert.sameValue(result.length,1);assert.sameValue(result[0],"q");assert.sameValue(exp.lastIndex,1);result=exp.exec("qqq");assert.sameValue(Array.isArray(result),true);assert.sameValue(result.length,1);assert.sameValue(result[0],"q");assert.sameValue(exp.lastIndex,2);"# = some true := by kernel_rfl
theorem sticky : checked r#"var hit=false;var cell={valueOf:function(){hit=true;return 2;}};var exp=/q/y;var prop,result;exp.lastIndex=cell;assert.sameValue(exp.exec("qzqq").length,1);assert.sameValue(hit,true);assert.sameValue(exp.lastIndex,3);prop=Object.getOwnPropertyDescriptor(exp,"lastIndex");assert.sameValue(prop.enumerable,false);assert.sameValue(prop.configurable,false);assert.sameValue(prop.value,3);assert.sameValue(prop.writable,true);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpCursorStore.Ordinary.hook
#print axioms JsProof.Test262.RegExpCursorStore.Ordinary.uncoerced
#print axioms JsProof.Test262.RegExpCursorStore.Ordinary.fraction
#print axioms JsProof.Test262.RegExpCursorStore.Ordinary.sticky

end JsProof.Test262.RegExpCursorStore.Ordinary
