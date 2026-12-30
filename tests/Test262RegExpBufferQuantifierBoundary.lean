import Test262RegExpBufferQuantifier
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpBufferQuantifier.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpBufferQuantifier.lexAll s | return false
  return (RegExpBufferQuantifier.parse ts).isSome

theorem excluded_alias : admitted r#"var assertions=["\\Z"];var quantifiers=["{2,4}?"];for(var i=0;i<assertions.length;i++){for(var j=0;j<quantifiers.length;j++){var source=assertions[i]+quantifiers[i];assert.throws(SyntaxError,function(){new RegExp(source,"v");},"bad: "+source+" invalid");}}"# = false := by kernel_rfl
theorem excluded_fresh : admitted r#"var assertions=["\\Z"];var quantifiers=["{2,4}?"];for(var i=0;i<assertions.length;i++){for(var j=0;j<quantifiers.length;j++){var RegExp=assertions[i]+quantifiers[j];assert.throws(SyntaxError,function(){new RegExp(source,"v");},"bad: "+source+" invalid");}}"# = false := by kernel_rfl
theorem excluded_shift : admitted r#"var assertions=["\\Z"];var quantifiers=["{2,4}?"];for(var i=0;i<assertions.length;j++){for(var j=0;j<quantifiers.length;j++){var source=assertions[i]+quantifiers[j];assert.throws(SyntaxError,function(){new RegExp(source,"v");},"bad: "+source+" invalid");}}"# = false := by kernel_rfl
theorem excluded_line : admitted r#"var assertions=["\\Z"];var quantifiers=["{2,4}?"];for(var i=0;i<assertions.length;i
++){for(var j=0;j<quantifiers.length;j++){var source=assertions[i]+quantifiers[j];assert.throws(SyntaxError,function(){new RegExp(source,"v");},"bad: "+source+" invalid");}}"# = false := by kernel_rfl
theorem excluded_error : admitted r#"var assertions=["\\Z"];var quantifiers=["{2,4}?"];for(var i=0;i<assertions.length;i++){for(var j=0;j<quantifiers.length;j++){var source=assertions[i]+quantifiers[j];assert.throws(TypeError,function(){new RegExp(source,"v");},"bad: "+source+" invalid");}}"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"var assertions=["\\Z"];var quantifiers=["{2,4}?"];for(var i=0;i<assertions.length;i++){for(var j=0;j<quantifiers.length;j++){var source=assertions[i]+quantifiers[j];assert.throws(SyntaxError,function(){new RegExp(source,"v");},"bad: "+source+" invalid");}}new RegExp("");"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpBufferQuantifier.Boundary.excluded_alias
#print axioms JsProof.Test262.RegExpBufferQuantifier.Boundary.excluded_fresh
#print axioms JsProof.Test262.RegExpBufferQuantifier.Boundary.excluded_shift
#print axioms JsProof.Test262.RegExpBufferQuantifier.Boundary.excluded_line
#print axioms JsProof.Test262.RegExpBufferQuantifier.Boundary.excluded_error
#print axioms JsProof.Test262.RegExpBufferQuantifier.Boundary.excluded_trailing

end JsProof.Test262.RegExpBufferQuantifier.Boundary
