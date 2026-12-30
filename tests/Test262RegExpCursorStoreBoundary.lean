import Test262RegExpCursorStore
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpCursorStore.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpCursorStore.lexAll s | return false
  return (RegExpCursorStore.parse ts).isSome

theorem excluded_shadow : admitted r#"var hit=false;var cell={valueOf:function(){hit=true;return 2;}};var exp=/q/g;var Array,result;exp.lastIndex=-0.6;assert.sameValue(exp.lastIndex,-0.6);result=exp.exec("qqq");assert.sameValue(Array.isArray(result),true);assert.sameValue(result.length,1);assert.sameValue(result[0],"q");assert.sameValue(exp.lastIndex,1);"# = false := by kernel_rfl
theorem excluded_duplicate : admitted r#"var hit=false;var cell={valueOf:function(){hit=true;return 2;}};var exp=/q/g;var result,result;exp.lastIndex=-0.6;assert.sameValue(exp.lastIndex,-0.6);result=exp.exec("qqq");assert.sameValue(Array.isArray(result),true);assert.sameValue(result.length,1);assert.sameValue(result[0],"q");assert.sameValue(exp.lastIndex,1);"# = false := by kernel_rfl
theorem excluded_arguments : admitted r#"var hit=false;var cell={valueOf:function(x){hit=true;return 2;}};var exp=/q/g;var prop,result;exp.lastIndex=-0.6;assert.sameValue(exp.lastIndex,-0.6);result=exp.exec("qqq");assert.sameValue(Array.isArray(result),true);assert.sameValue(result.length,1);assert.sameValue(result[0],"q");assert.sameValue(exp.lastIndex,1);"# = false := by kernel_rfl
theorem excluded_capture : admitted r#"var hit=false;var cell={valueOf:function(){exp=true;return 2;}};var exp=/q/g;var prop,result;exp.lastIndex=-0.6;assert.sameValue(exp.lastIndex,-0.6);result=exp.exec("qqq");assert.sameValue(Array.isArray(result),true);assert.sameValue(result.length,1);assert.sameValue(result[0],"q");assert.sameValue(exp.lastIndex,1);"# = false := by kernel_rfl
theorem excluded_newline : admitted r#"var hit=false;var cell={valueOf:function(){hit=true;return
2;}};var exp=/q/g;var prop,result;exp.lastIndex=-0.6;assert.sameValue(exp.lastIndex,-0.6);result=exp.exec("qqq");assert.sameValue(Array.isArray(result),true);assert.sameValue(result.length,1);assert.sameValue(result[0],"q");assert.sameValue(exp.lastIndex,1);"# = false := by kernel_rfl
theorem excluded_foreign : admitted r#"var hit=false;var cell={valueOf:function(){hit=true;return 2;}};var exp=/q/g;var prop,result;exp.lastIndex=-0.6;assert.sameValue(exp.lastIndex,-0.6);result=cell.exec("qqq");assert.sameValue(Array.isArray(result),true);assert.sameValue(result.length,1);assert.sameValue(result[0],"q");assert.sameValue(exp.lastIndex,1);"# = false := by kernel_rfl
theorem excluded_wrong_index : admitted r#"var hit=false;var cell={valueOf:function(){hit=true;return 2;}};var exp=/q/g;var prop,result;exp.lastIndex=-0.6;assert.sameValue(exp.lastIndex,-0.6);result=exp.exec("qqq");assert.sameValue(Array.isArray(result),true);assert.sameValue(result.length,1);assert.sameValue(result[1],"q");assert.sameValue(exp.lastIndex,1);"# = false := by kernel_rfl
theorem excluded_missing : admitted r#"var hit=false;var cell={valueOf:function(){hit=true;return 2;}};var exp=/q/g;var prop,result;exp.lastIndex=other;assert.sameValue(exp.lastIndex,-0.6);result=exp.exec("qqq");assert.sameValue(Array.isArray(result),true);assert.sameValue(result.length,1);assert.sameValue(result[0],"q");assert.sameValue(exp.lastIndex,1);"# = false := by kernel_rfl
theorem excluded_no_global : admitted r#"var hit=false;var cell={valueOf:function(){hit=true;return 2;}};var exp=/q/;var prop,result;exp.lastIndex=-0.6;assert.sameValue(exp.lastIndex,-0.6);result=exp.exec("qqq");assert.sameValue(Array.isArray(result),true);assert.sameValue(result.length,1);assert.sameValue(result[0],"q");assert.sameValue(exp.lastIndex,1);"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"var hit=false;var cell={valueOf:function(){hit=true;return 2;}};var exp=/q/g;var prop,result;exp.lastIndex=-0.6;assert.sameValue(exp.lastIndex,-0.6);result=exp.exec("qqq");assert.sameValue(Array.isArray(result),true);assert.sameValue(result.length,1);assert.sameValue(result[0],"q");assert.sameValue(exp.lastIndex,1);z();"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpCursorStore.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpCursorStore.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpCursorStore.Boundary.excluded_arguments
#print axioms JsProof.Test262.RegExpCursorStore.Boundary.excluded_capture
#print axioms JsProof.Test262.RegExpCursorStore.Boundary.excluded_newline
#print axioms JsProof.Test262.RegExpCursorStore.Boundary.excluded_foreign
#print axioms JsProof.Test262.RegExpCursorStore.Boundary.excluded_wrong_index
#print axioms JsProof.Test262.RegExpCursorStore.Boundary.excluded_missing
#print axioms JsProof.Test262.RegExpCursorStore.Boundary.excluded_no_global
#print axioms JsProof.Test262.RegExpCursorStore.Boundary.excluded_trailing

end JsProof.Test262.RegExpCursorStore.Boundary
