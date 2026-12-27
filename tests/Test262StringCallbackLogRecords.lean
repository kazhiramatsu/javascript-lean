import Test262StringCallbackLog
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringCallbackLog.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem records_one : checked r#"var ref=(function(){return this;})();var ledger=[];var action=function(...items){ledger.push([this,...items]);return '!';};var needle=new String('q');var whole=new String('kq');var out=whole.replaceAll(needle,action);assert.sameValue(ledger.length,1);assert.sameValue(out,'k!');var input=whole.toString();assert.compareArray(ledger[0],[ref,'q',1,input]);"# = some true := by kernel_rfl

theorem records_both : checked r#"var ref=(function(){return this;})();var ledger=[];var action=function(...items){ledger.push([this,...items]);return '$&';};var needle=new String('q');var whole=new String('qq');var out=whole.replaceAll(needle,action);assert.sameValue(ledger.length,2);assert.sameValue(out,'$&$&');var input=whole.toString();assert.compareArray(ledger[0],[ref,'q',0,input]);assert.compareArray(ledger[1],[ref,'q',1,input]);"# = some true := by kernel_rfl

theorem records_wrong : checked r#"var ref=(function(){return this;})();var ledger=[];var action=function(...items){ledger.push([this,...items]);return '!';};var needle=new String('q');var whole=new String('kq');var out=whole.replaceAll(needle,action);assert.sameValue(ledger.length,1);assert.sameValue(out,'k!');var input=whole.toString();assert.compareArray(ledger[0],[ref,'q',0,input]);"# = some false := by kernel_rfl

theorem records_absent : checked r#"var ref=(function(){return this;})();var ledger=[];var action=function(...items){ledger.push([this,...items]);return 'c';};var needle=new String('b');var whole=new String('a');var out=whole.replaceAll(needle,action);assert.sameValue(ledger.length,0);assert.sameValue(out,'a');var input=whole.toString();"# = some true := by kernel_rfl

end JsProof.Test262.StringCallbackLog.Controls

#print axioms JsProof.Test262.StringCallbackLog.Controls.records_one
#print axioms JsProof.Test262.StringCallbackLog.Controls.records_both
#print axioms JsProof.Test262.StringCallbackLog.Controls.records_wrong
#print axioms JsProof.Test262.StringCallbackLog.Controls.records_absent
