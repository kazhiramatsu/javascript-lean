import Test262RegExpSymbolSplit
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpSymbolSplit.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpSymbolSplit.lexAll s | return false
  return (RegExpSymbolSplit.parse ts).isSome

theorem excluded_substitution : admitted r#"assert.sameValue(RegExp.prototype[Symbol.split].name,"[Symbol.split]");assert.sameValue(RegExp.prototype[Symbol.split].length,2);var info=Object.getOwnPropertyDescriptor(RegExp.prototype,Symbol.split);assert.sameValue(info.configurable,true);assert.sameValue(info.enumerable,false);assert.sameValue(info.writable,true);var p=/q/ig;var ans=p[Symbol.split]("aQbqc");assert.sameValue(JSON.stringify(ans),`${ans}`);"# = false := by kernel_rfl
theorem excluded_line : admitted r#"assert.sameValue(RegExp.prototype[Symbol.split].name,"[Symbol.split]");assert.sameValue(RegExp.prototype[Symbol.split].length,2);var info=Object.getOwnPropertyDescriptor(RegExp.prototype,Symbol.split);assert.sameValue(info.configurable,true);assert.sameValue(info.enumerable,false);assert.sameValue(info.writable,true);var p=/q/ig;var ans=p[Symbol.split]("aQbqc");assert.sameValue(JSON.stringify(ans),`["\u0061","b","c"]`);"# = false := by kernel_rfl
theorem excluded_receiver : admitted r#"assert.sameValue(RegExp.prototype[Symbol.split].name,"[Symbol.split]");assert.sameValue(RegExp.prototype[Symbol.split].length,2);var info=Object.getOwnPropertyDescriptor(RegExp.prototype,Symbol.split);assert.sameValue(info.configurable,true);assert.sameValue(info.enumerable,false);assert.sameValue(info.writable,true);var p=/q/ig;var ans=p[Symbol.split]("aQbqc");assert.sameValue(JSON.stringify(p),`["a","b","c"]`);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"assert.sameValue(RegExp.prototype[Symbol.split].name,"[Symbol.split]");assert.sameValue(RegExp.prototype[Symbol.split].length,2);var info=Object.getOwnPropertyDescriptor(RegExp.prototype,Symbol.split);assert.sameValue(info.configurable,true);assert.sameValue(info.enumerable,false);assert.sameValue(info.writable,true);var p=/q/ig;var JSON=p[Symbol.split]("aQbqc");assert.sameValue(JSON.stringify(JSON),`["a","b","c"]`);"# = false := by kernel_rfl
theorem excluded_wrong_method : admitted r#"assert.sameValue(RegExp.prototype[Symbol.split].name,"[Symbol.split]");assert.sameValue(RegExp.prototype[Symbol.split].length,2);var info=Object.getOwnPropertyDescriptor(RegExp.prototype,Symbol.split);assert.sameValue(info.configurable,true);assert.sameValue(info.enumerable,false);assert.sameValue(info.writable,true);var p=/q/ig;var ans=p[Symbol.search]("aQbqc");assert.sameValue(JSON.stringify(ans),`["a","b","c"]`);"# = false := by kernel_rfl
theorem excluded_repeat : admitted r#"assert.sameValue(RegExp.prototype[Symbol.split].name,"[Symbol.split]");assert.sameValue(RegExp.prototype[Symbol.split].length,2);var info=Object.getOwnPropertyDescriptor(RegExp.prototype,Symbol.split);assert.sameValue(info.configurable,true);assert.sameValue(info.enumerable,false);assert.sameValue(info.writable,true);var p=/q/ii;var ans=p[Symbol.split]("aQbqc");assert.sameValue(JSON.stringify(ans),`["a","b","c"]`);"# = false := by kernel_rfl
theorem excluded_regexp : admitted r#"assert.sameValue(RegExp.prototype[Symbol.split].name,"[Symbol.split]");assert.sameValue(RegExp.prototype[Symbol.split].length,2);var info=Object.getOwnPropertyDescriptor(RegExp.prototype,Symbol.split);assert.sameValue(info.configurable,true);assert.sameValue(info.enumerable,false);assert.sameValue(info.writable,true);var p=/q+/ig;var ans=p[Symbol.split]("aQbqc");assert.sameValue(JSON.stringify(ans),`["a","b","c"]`);"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpSymbolSplit.Boundary.excluded_substitution
#print axioms JsProof.Test262.RegExpSymbolSplit.Boundary.excluded_line
#print axioms JsProof.Test262.RegExpSymbolSplit.Boundary.excluded_receiver
#print axioms JsProof.Test262.RegExpSymbolSplit.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpSymbolSplit.Boundary.excluded_wrong_method
#print axioms JsProof.Test262.RegExpSymbolSplit.Boundary.excluded_repeat
#print axioms JsProof.Test262.RegExpSymbolSplit.Boundary.excluded_regexp

end JsProof.Test262.RegExpSymbolSplit.Boundary
