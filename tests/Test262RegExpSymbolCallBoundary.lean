import Test262RegExpSymbolCall
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpSymbolCall.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpSymbolCall.lexAll s | return false
  return (RegExpSymbolCall.parse ts).isSome

theorem excluded_mixed : admitted r#"assert.sameValue(RegExp.prototype[Symbol.search].name,"[Symbol.search]");assert.sameValue(RegExp.prototype[Symbol.match].length,1);var info=Object.getOwnPropertyDescriptor(RegExp.prototype,Symbol.search);assert.sameValue(info.configurable,true);assert.sameValue(info.enumerable,false);assert.sameValue(info.writable,true);var p=/q/i;var answer=p[Symbol.search]("mq");assert.sameValue(answer,1);p=/z/;answer=p[Symbol.search]("mq");assert.sameValue(answer,-1);"# = false := by kernel_rfl
theorem excluded_unrelated : admitted r#"assert.sameValue(RegExp.prototype[Symbol.search].name,"[Symbol.search]");assert.sameValue(RegExp.prototype[Symbol.search].length,1);var info=Object.getOwnPropertyDescriptor(RegExp.prototype,Symbol.search);assert.sameValue(info.configurable,true);assert.sameValue(info.enumerable,false);assert.sameValue(info.writable,true);var p=/q/i;var answer=p[Symbol.replace]("mq");assert.sameValue(answer,1);p=/z/;answer=p[Symbol.search]("mq");assert.sameValue(answer,-1);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"assert.sameValue(RegExp.prototype[Symbol.search].name,"[Symbol.search]");assert.sameValue(RegExp.prototype[Symbol.search].length,1);var info=Object.getOwnPropertyDescriptor(RegExp.prototype,Symbol.search);assert.sameValue(info.configurable,true);assert.sameValue(info.enumerable,false);assert.sameValue(info.writable,true);var p=/q/i;var Object=p[Symbol.search]("mq");assert.sameValue(Object,1);p=/z/;Object=p[Symbol.search]("mq");assert.sameValue(Object,-1);"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"assert.sameValue(RegExp.prototype[Symbol.search].name,"[Symbol.search]");assert.sameValue(RegExp.prototype[Symbol.search].length,1);var info=Object.getOwnPropertyDescriptor(RegExp.prototype,Symbol.search);assert.sameValue(info.configurable,true);assert.sameValue(info.enumerable,false);assert.sameValue(info.writable,true);var p=/q/i;var p=p[Symbol.search]("mq");assert.sameValue(answer,1);p=/z/;answer=p[Symbol.search]("mq");assert.sameValue(answer,-1);"# = false := by kernel_rfl
theorem excluded_accessor : admitted r#"assert.sameValue(RegExp.prototype[Symbol.search].name,"[Symbol.search]");assert.sameValue(RegExp.prototype[Symbol.search].length,1);var info=Object.getOwnPropertyDescriptor(RegExp.prototype,Symbol.search);assert.sameValue(info.get,true);assert.sameValue(info.enumerable,false);assert.sameValue(info.writable,true);var p=/q/i;var answer=p[Symbol.search]("mq");assert.sameValue(answer,1);p=/z/;answer=p[Symbol.search]("mq");assert.sameValue(answer,-1);"# = false := by kernel_rfl
theorem excluded_index : admitted r#"assert.sameValue(RegExp.prototype[Symbol.match].name,"[Symbol.match]");assert.sameValue(RegExp.prototype[Symbol.match].length,1);var info=Object.getOwnPropertyDescriptor(RegExp.prototype,Symbol.match);assert.sameValue(info.configurable,true);assert.sameValue(info.enumerable,false);assert.sameValue(info.writable,true);var p=/q/ig;var answer=p[Symbol.match]("Qxq");assert.sameValue(Array.isArray(answer),true);assert.sameValue(answer.length,2);assert.sameValue(answer[4294967295],"Q");assert.sameValue(answer[1],"q");"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"assert.sameValue(RegExp.prototype[Symbol.replace].name,"[Symbol.replace]");assert.sameValue(RegExp.prototype[Symbol.replace].length,2);var info=Object.getOwnPropertyDescriptor(RegExp.prototype,Symbol.replace);assert.sameValue(info.configurable,true);assert.sameValue(info.enumerable,false);assert.sameValue(info.writable,true);var p=/(x)(y)/;var answer=p[Symbol.replace]("xyz","$2$1:$&:$$");assert.sameValue(answer,"yx:xy:$z");answer=null;"# = false := by kernel_rfl
theorem excluded_unknown : admitted r#"assert.sameValue(RegExp.prototype[Symbol.search].name,"[Symbol.search]");assert.sameValue(RegExp.prototype[Symbol.search].length,1);var info=Object.getOwnPropertyDescriptor(RegExp.prototype,Symbol.search);assert.sameValue(info.configurable,true);assert.sameValue(info.enumerable,false);assert.sameValue(info.writable,true);var p=/q/i;var answer=p[Symbol.search]("mq");assert.sameValue(answer,1);p=/z/u;answer=p[Symbol.search]("mq");assert.sameValue(answer,-1);"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpSymbolCall.Boundary.excluded_mixed
#print axioms JsProof.Test262.RegExpSymbolCall.Boundary.excluded_unrelated
#print axioms JsProof.Test262.RegExpSymbolCall.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpSymbolCall.Boundary.excluded_alias
#print axioms JsProof.Test262.RegExpSymbolCall.Boundary.excluded_accessor
#print axioms JsProof.Test262.RegExpSymbolCall.Boundary.excluded_index
#print axioms JsProof.Test262.RegExpSymbolCall.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpSymbolCall.Boundary.excluded_unknown

end JsProof.Test262.RegExpSymbolCall.Boundary
