import Test262RegExpCartesian
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpCartesian.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpCartesian.lexAll s | none
  let c ← RegExpCartesian.parse ts
  return RegExpCartesian.check c

theorem fresh : checked r#"var table=["AB",];var n=0;for(var a of ["A",]){for(var b of ["B",]){for(var input of ["P",]){for(var tpl of ["$&$1",]){var recv={get exec(){return function(){return [a,b];};}};assert.sameValue(RegExp.prototype[Symbol.replace].call(recv,input,tpl),table[n]);n++;}}}}"# = some true := by kernel_rfl
theorem escaped : checked r#"var table=["\u548c\u98a8$2$",];var n=0;for(var a of ["\u548c",]){for(var b of ["\u98a8",]){for(var input of ["p",]){for(var tpl of ["$&$1$2$$",]){var recv={get exec(){return function(){return [a,b];};}};assert.sameValue(RegExp.prototype[Symbol.replace].call(recv,input,tpl),table[n]);n++;}}}}"# = some true := by kernel_rfl
theorem suffix : checked r#"var table=["C!!",];var n=0;for(var a of ["C",]){for(var b of ["B",]){for(var input of ["P!",]){for(var tpl of ["$&$'",]){var recv={get exec(){return function(){return [a,b];};}};assert.sameValue(RegExp.prototype[Symbol.replace].call(recv,input,tpl),table[n]);n++;}}}}"# = some true := by kernel_rfl
theorem order : checked r#"var table=["AB","BA",];var n=0;for(var a of ["A",]){for(var b of ["B",]){for(var input of ["p",]){for(var tpl of ["$&$1","$1$&",]){var recv={get exec(){return function(){return [a,b];};}};assert.sameValue(RegExp.prototype[Symbol.replace].call(recv,input,tpl),table[n]);n++;}}}}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpCartesian.Ordinary.fresh
#print axioms JsProof.Test262.RegExpCartesian.Ordinary.escaped
#print axioms JsProof.Test262.RegExpCartesian.Ordinary.suffix
#print axioms JsProof.Test262.RegExpCartesian.Ordinary.order

end JsProof.Test262.RegExpCartesian.Ordinary
