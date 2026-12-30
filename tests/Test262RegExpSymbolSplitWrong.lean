import Test262RegExpSymbolSplit
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpSymbolSplit.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpSymbolSplit.lexAll s | none
  let c ← RegExpSymbolSplit.parse ts
  return RegExpSymbolSplit.check c

theorem wrong_case : checked r#"assert.sameValue(RegExp.prototype[Symbol.split].name,"[Symbol.split]");assert.sameValue(RegExp.prototype[Symbol.split].length,2);var info=Object.getOwnPropertyDescriptor(RegExp.prototype,Symbol.split);assert.sameValue(info.configurable,true);assert.sameValue(info.enumerable,false);assert.sameValue(info.writable,true);var p=/q/ig;var ans=p[Symbol.split]("aQbqc");assert.sameValue(JSON.stringify(ans),`["aQb","c"]`);"# = some false := by kernel_rfl
theorem wrong_limit : checked r#"assert.sameValue(RegExp.prototype[Symbol.split].name,"[Symbol.split]");assert.sameValue(RegExp.prototype[Symbol.split].length,2);var info=Object.getOwnPropertyDescriptor(RegExp.prototype,Symbol.split);assert.sameValue(info.configurable,true);assert.sameValue(info.enumerable,false);assert.sameValue(info.writable,true);var p=/q/ig;var ans=p[Symbol.split]("aQbqc",2);assert.sameValue(JSON.stringify(ans),`["a","b","c"]`);"# = some false := by kernel_rfl
theorem arity : checked r#"assert.sameValue(RegExp.prototype[Symbol.split].name,"[Symbol.split]");assert.sameValue(RegExp.prototype[Symbol.split].length,1);var info=Object.getOwnPropertyDescriptor(RegExp.prototype,Symbol.split);assert.sameValue(info.configurable,true);assert.sameValue(info.enumerable,false);assert.sameValue(info.writable,true);var p=/q/ig;var ans=p[Symbol.split]("aQbqc");assert.sameValue(JSON.stringify(ans),`["a","b","c"]`);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpSymbolSplit.Wrong.wrong_case
#print axioms JsProof.Test262.RegExpSymbolSplit.Wrong.wrong_limit
#print axioms JsProof.Test262.RegExpSymbolSplit.Wrong.arity

end JsProof.Test262.RegExpSymbolSplit.Wrong
