import Test262RegExpCursorStore
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpCursorStore.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpCursorStore.lexAll s | none
  let c ← RegExpCursorStore.parse ts
  return RegExpCursorStore.check c

theorem eager : checked r#"var hit=false;var cell={valueOf:function(){hit=true;return 2;}};var exp=/q/g;var prop,result;exp.lastIndex=cell;assert.sameValue(hit,true);"# = some false := by kernel_rfl
theorem coerced_slot : checked r#"var hit=false;var cell={valueOf:function(){hit=true;return 2;}};var exp=/q/g;var prop,result;exp.lastIndex=cell;prop=Object.getOwnPropertyDescriptor(exp,"lastIndex");assert.sameValue(prop.enumerable,false);assert.sameValue(prop.configurable,false);assert.sameValue(prop.value,2);assert.sameValue(prop.writable,true);"# = some false := by kernel_rfl
theorem rounding : checked r#"var hit=false;var cell={valueOf:function(){hit=true;return 2;}};var exp=/q/g;var prop,result;exp.lastIndex=-0.6;assert.sameValue(exp.lastIndex,-0.6);result=exp.exec("qqq");assert.sameValue(Array.isArray(result),true);assert.sameValue(result.length,1);assert.sameValue(result[0],"q");assert.sameValue(exp.lastIndex,2);"# = some false := by kernel_rfl
theorem stale : checked r#"var hit=false;var cell={valueOf:function(){hit=true;return 2;}};var exp=/q/g;var prop,result;exp.lastIndex=cell;assert.sameValue(exp.exec("qzqq").length,1);assert.sameValue(hit,true);assert.sameValue(exp.lastIndex,3);prop=Object.getOwnPropertyDescriptor(exp,"lastIndex");assert.sameValue(prop.enumerable,false);assert.sameValue(prop.configurable,false);assert.sameValue(prop.value,cell);assert.sameValue(prop.writable,true);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpCursorStore.Wrong.eager
#print axioms JsProof.Test262.RegExpCursorStore.Wrong.coerced_slot
#print axioms JsProof.Test262.RegExpCursorStore.Wrong.rounding
#print axioms JsProof.Test262.RegExpCursorStore.Wrong.stale

end JsProof.Test262.RegExpCursorStore.Wrong
