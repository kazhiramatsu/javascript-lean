import Test262RegExpCartesian
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpCartesian.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpCartesian.lexAll s | none
  let c ← RegExpCartesian.parse ts
  return RegExpCartesian.check c

theorem input_text : checked r#"var table=["PB",];var n=0;for(var a of ["A",]){for(var b of ["B",]){for(var input of ["P",]){for(var tpl of ["$&$1",]){var recv={get exec(){return function(){return [a,b];};}};assert.sameValue(RegExp.prototype[Symbol.replace].call(recv,input,tpl),table[n]);n++;}}}}"# = some false := by kernel_rfl
theorem swapped : checked r#"var table=["BA",];var n=0;for(var a of ["A",]){for(var b of ["B",]){for(var input of ["P",]){for(var tpl of ["$&$1",]){var recv={get exec(){return function(){return [a,b];};}};assert.sameValue(RegExp.prototype[Symbol.replace].call(recv,input,tpl),table[n]);n++;}}}}"# = some false := by kernel_rfl
theorem lost_group : checked r#"var table=["A",];var n=0;for(var a of ["A",]){for(var b of ["B",]){for(var input of ["P",]){for(var tpl of ["$&$1",]){var recv={get exec(){return function(){return [a,b];};}};assert.sameValue(RegExp.prototype[Symbol.replace].call(recv,input,tpl),table[n]);n++;}}}}"# = some false := by kernel_rfl
theorem overrun : checked r#"var table=["AB","AA",];var n=0;for(var a of ["A",]){for(var b of ["B",]){for(var input of ["P",]){for(var tpl of ["$&$1","$1$&",]){var recv={get exec(){return function(){return [a,b];};}};assert.sameValue(RegExp.prototype[Symbol.replace].call(recv,input,tpl),table[n]);n++;}}}}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpCartesian.Wrong.input_text
#print axioms JsProof.Test262.RegExpCartesian.Wrong.swapped
#print axioms JsProof.Test262.RegExpCartesian.Wrong.lost_group
#print axioms JsProof.Test262.RegExpCartesian.Wrong.overrun

end JsProof.Test262.RegExpCartesian.Wrong
