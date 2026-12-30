import Test262RegExpCartesian
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpCartesian.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpCartesian.lexAll s | return false
  return (RegExpCartesian.parse ts).isSome

theorem excluded_scope : admitted r#"var table=["AB",];var n=0;for(var a of ["A",]){for(var b of ["B",]){for(var input of ["P",]){for(var tpl of ["$&$1",]){var recv={get exec(){return function(){return [input,b];};}};assert.sameValue(RegExp.prototype[Symbol.replace].call(recv,input,tpl),table[n]);n++;}}}}"# = false := by kernel_rfl
theorem excluded_caller : admitted r#"var table=["AB",];var n=0;for(var a of ["A",]){for(var b of ["B",]){for(var input of ["P",]){for(var tpl of ["$&$1",]){var recv={get exec(){return function(){return [a,b];};}};assert.sameValue(RegExp.prototype[Symbol.replace].call(input,input,tpl),table[n]);n++;}}}}"# = false := by kernel_rfl
theorem excluded_prototype : admitted r#"var table=["AB",];var n=0;for(var a of ["A",]){for(var b of ["B",]){for(var input of ["P",]){for(var tpl of ["$&$1",]){var recv={get exec(){return function(){return [a,b];};}};assert.sameValue(String.prototype[Symbol.replace].call(recv,input,tpl),table[n]);n++;}}}}"# = false := by kernel_rfl
theorem excluded_template : admitted r#"var table=["AB",];var n=0;for(var a of ["A",]){for(var b of ["B",]){for(var input of ["P",]){for(var tpl of ["$&$1",]){var recv={get exec(){return function(){return [a,b];};}};assert.sameValue(RegExp.prototype[Symbol.replace].call(recv,input,a),table[n]);n++;}}}}"# = false := by kernel_rfl
theorem excluded_row : admitted r#"var table=["AB",];var n=0;for(var a of ["A",]){for(var b of ["B",]){for(var input of ["P",]){for(var tpl of ["$&$1",]){var recv={get exec(){return function(){return [a,b];};}};assert.sameValue(RegExp.prototype[Symbol.replace].call(recv,input,tpl),table[a]);n++;}}}}"# = false := by kernel_rfl
theorem excluded_counter : admitted r#"var table=["AB",];var n=0;for(var a of ["A",]){for(var b of ["B",]){for(var input of ["P",]){for(var tpl of ["$&$1",]){var recv={get exec(){return function(){return [a,b];};}};assert.sameValue(RegExp.prototype[Symbol.replace].call(recv,input,tpl),table[n]);n;}}}}"# = false := by kernel_rfl
theorem excluded_newline : admitted r#"var table=["AB",];var n=0;for(var a of ["A",]){for(var b of ["B",]){for(var input of ["P",]){for(var tpl of ["$&$1",]){var recv={get exec(){return function(){return [a,b];};}};assert.sameValue(RegExp.prototype[Symbol.replace].call(recv,input,tpl),table[n]);n
++;}}}}"# = false := by kernel_rfl
theorem excluded_getter : admitted r#"var table=["AB",];var n=0;for(var a of ["A",]){for(var b of ["B",]){for(var input of ["P",]){for(var tpl of ["$&$1",]){var recv={get exec(s){return function(){return [a,b];};}};assert.sameValue(RegExp.prototype[Symbol.replace].call(recv,input,tpl),table[n]);n++;}}}}"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var table=["AB",];var n=0;for(var a of ["A",]){for(var b of ["B",]){for(var input of ["P",]){for(var tpl of ["$&$1",]){var Array={get exec(){return function(){return [a,b];};}};assert.sameValue(RegExp.prototype[Symbol.replace].call(Array,input,tpl),table[n]);n++;}}}}"# = false := by kernel_rfl
theorem excluded_tail : admitted r#"var table=["AB",];var n=0;for(var a of ["A",]){for(var b of ["B",]){for(var input of ["P",]){for(var tpl of ["$&$1",]){var recv={get exec(){return function(){return [a,b];};}};assert.sameValue(RegExp.prototype[Symbol.replace].call(recv,input,tpl),table[n]);n++;}}}}q();"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpCartesian.Boundary.excluded_scope
#print axioms JsProof.Test262.RegExpCartesian.Boundary.excluded_caller
#print axioms JsProof.Test262.RegExpCartesian.Boundary.excluded_prototype
#print axioms JsProof.Test262.RegExpCartesian.Boundary.excluded_template
#print axioms JsProof.Test262.RegExpCartesian.Boundary.excluded_row
#print axioms JsProof.Test262.RegExpCartesian.Boundary.excluded_counter
#print axioms JsProof.Test262.RegExpCartesian.Boundary.excluded_newline
#print axioms JsProof.Test262.RegExpCartesian.Boundary.excluded_getter
#print axioms JsProof.Test262.RegExpCartesian.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpCartesian.Boundary.excluded_tail

end JsProof.Test262.RegExpCartesian.Boundary
