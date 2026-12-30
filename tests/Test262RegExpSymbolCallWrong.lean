import Test262RegExpSymbolCall
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpSymbolCall.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpSymbolCall.lexAll s | none
  let c ← RegExpSymbolCall.parse ts
  return RegExpSymbolCall.check c

theorem writable : checked r#"assert.sameValue(RegExp.prototype[Symbol.search].name,"[Symbol.search]");assert.sameValue(RegExp.prototype[Symbol.search].length,1);var info=Object.getOwnPropertyDescriptor(RegExp.prototype,Symbol.search);assert.sameValue(info.configurable,true);assert.sameValue(info.enumerable,false);assert.sameValue(info.writable,false);var p=/q/i;var answer=p[Symbol.search]("mq");assert.sameValue(answer,1);p=/z/;answer=p[Symbol.search]("mq");assert.sameValue(answer,-1);"# = some false := by kernel_rfl
theorem bad_name : checked r#"assert.sameValue(RegExp.prototype[Symbol.search].name,"search");assert.sameValue(RegExp.prototype[Symbol.search].length,1);var info=Object.getOwnPropertyDescriptor(RegExp.prototype,Symbol.search);assert.sameValue(info.configurable,true);assert.sameValue(info.enumerable,false);assert.sameValue(info.writable,true);var p=/q/i;var answer=p[Symbol.search]("mq");assert.sameValue(answer,1);p=/z/;answer=p[Symbol.search]("mq");assert.sameValue(answer,-1);"# = some false := by kernel_rfl
theorem wrong_slot : checked r#"assert.sameValue(RegExp.prototype[Symbol.match].name,"[Symbol.match]");assert.sameValue(RegExp.prototype[Symbol.match].length,1);var info=Object.getOwnPropertyDescriptor(RegExp.prototype,Symbol.match);assert.sameValue(info.configurable,true);assert.sameValue(info.enumerable,false);assert.sameValue(info.writable,true);var p=/q/ig;var answer=p[Symbol.match]("Qxq");assert.sameValue(Array.isArray(answer),true);assert.sameValue(answer.length,2);assert.sameValue(answer[0],"q");assert.sameValue(answer[1],"q");"# = some false := by kernel_rfl
theorem wrong_expansion : checked r#"assert.sameValue(RegExp.prototype[Symbol.replace].name,"[Symbol.replace]");assert.sameValue(RegExp.prototype[Symbol.replace].length,2);var info=Object.getOwnPropertyDescriptor(RegExp.prototype,Symbol.replace);assert.sameValue(info.configurable,true);assert.sameValue(info.enumerable,false);assert.sameValue(info.writable,true);var p=/(x)(y)/;var answer=p[Symbol.replace]("xyz","$2$1:$&:$$");assert.sameValue(answer,"xy:xy:$z");"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpSymbolCall.Wrong.writable
#print axioms JsProof.Test262.RegExpSymbolCall.Wrong.bad_name
#print axioms JsProof.Test262.RegExpSymbolCall.Wrong.wrong_slot
#print axioms JsProof.Test262.RegExpSymbolCall.Wrong.wrong_expansion

end JsProof.Test262.RegExpSymbolCall.Wrong
