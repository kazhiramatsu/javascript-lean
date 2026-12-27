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

theorem gaps_skip : checked r#"var ref=(function(){return this;})();var ledger=[];var action=function(...items){ledger.push([this,...items]);return '!';};var needle=new String('');var whole=new String('x');var out=whole.replaceAll(needle,action);assert.sameValue(ledger.length,2);assert.sameValue(out,'!x!');var input=whole.toString();assert.compareArray(ledger[0],[ref,'',0,input]);assert.compareArray(ledger[1],[ref,'',1,input]);"# = some true := by kernel_rfl

theorem gaps_once : checked r#"var ref=(function(){return this;})();var ledger=[];var action=function(...items){ledger.push([this,...items]);return '*';};var needle=new String('x');var whole=new String('xx');var out=whole.replace(needle,action);assert.sameValue(ledger.length,1);assert.sameValue(out,'*x');var input=whole.toString();assert.compareArray(ledger[0],[ref,'x',0,input]);"# = some true := by kernel_rfl

theorem gaps_query : checked r#"var ref=(function(){return this;})();var ledger=[];var action=function(...items){ledger.push([this,...items]);return '!';};var needle=new String('q');var whole=new String('kq');var out=whole.replaceAll(needle,action);assert.sameValue(ledger.length,1);assert.sameValue(out,'k!');var input=whole.toString();assert.compareArray(ledger[0],[ref,'a',1,input]);"# = some false := by kernel_rfl

theorem gaps_size : checked r#"var ref=(function(){return this;})();var ledger=[];var action=function(...items){ledger.push([this,...items]);return '!';};var needle=new String('q');var whole=new String('kq');var out=whole.replaceAll(needle,action);assert.sameValue(ledger.length,2);assert.sameValue(out,'k!');var input=whole.toString();assert.compareArray(ledger[0],[ref,'q',1,input]);"# = some false := by kernel_rfl

end JsProof.Test262.StringCallbackLog.Controls

#print axioms JsProof.Test262.StringCallbackLog.Controls.gaps_skip
#print axioms JsProof.Test262.StringCallbackLog.Controls.gaps_once
#print axioms JsProof.Test262.StringCallbackLog.Controls.gaps_query
#print axioms JsProof.Test262.StringCallbackLog.Controls.gaps_size
