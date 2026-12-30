import Test262RegExpSymbolSplit
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpSymbolSplit.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpSymbolSplit.lexAll s | none
  let c ← RegExpSymbolSplit.parse ts
  return RegExpSymbolSplit.check c

theorem two_calls : checked r#"assert.sameValue(RegExp.prototype[Symbol.split].name,"[Symbol.split]");assert.sameValue(RegExp.prototype[Symbol.split].length,2);var info=Object.getOwnPropertyDescriptor(RegExp.prototype,Symbol.split);assert.sameValue(info.configurable,true);assert.sameValue(info.enumerable,false);assert.sameValue(info.writable,true);var p=/q/ig;var ans=p[Symbol.split]("aQbqc");assert.sameValue(JSON.stringify(ans),`["a","b","c"]`);p=/q/ig;ans=p[Symbol.split]("qQq",2);assert.sameValue(JSON.stringify(ans),`["",""]`);"# = some true := by kernel_rfl
theorem zero : checked r#"assert.sameValue(RegExp.prototype[Symbol.split].name,"[Symbol.split]");assert.sameValue(RegExp.prototype[Symbol.split].length,2);var info=Object.getOwnPropertyDescriptor(RegExp.prototype,Symbol.split);assert.sameValue(info.configurable,true);assert.sameValue(info.enumerable,false);assert.sameValue(info.writable,true);var p=/k/i;var ans=p[Symbol.split]("XkK",0);assert.sameValue(JSON.stringify(ans),`[]`);"# = some true := by kernel_rfl
theorem missing : checked r#"assert.sameValue(RegExp.prototype[Symbol.split].name,"[Symbol.split]");assert.sameValue(RegExp.prototype[Symbol.split].length,2);var info=Object.getOwnPropertyDescriptor(RegExp.prototype,Symbol.split);assert.sameValue(info.configurable,true);assert.sameValue(info.enumerable,false);assert.sameValue(info.writable,true);var p=/r/;var ans=p[Symbol.split]("xyz");assert.sameValue(JSON.stringify(ans),`["xyz"]`);"# = some true := by kernel_rfl
theorem escaped : checked r#"assert.sameValue(RegExp.prototype[Symbol.split].name,"[Symbol.split]");assert.sameValue(RegExp.prototype[Symbol.split].length,2);var info=Object.getOwnPropertyDescriptor(RegExp.prototype,Symbol.split);assert.sameValue(info.configurable,true);assert.sameValue(info.enumerable,false);assert.sameValue(info.writable,true);var p=/z/g;var ans=p[Symbol.split]("z\n");assert.sameValue(JSON.stringify(ans),'["","\\n"]');"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpSymbolSplit.Ordinary.two_calls
#print axioms JsProof.Test262.RegExpSymbolSplit.Ordinary.zero
#print axioms JsProof.Test262.RegExpSymbolSplit.Ordinary.missing
#print axioms JsProof.Test262.RegExpSymbolSplit.Ordinary.escaped

end JsProof.Test262.RegExpSymbolSplit.Ordinary
