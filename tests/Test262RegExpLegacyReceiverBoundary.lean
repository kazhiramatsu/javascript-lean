import Test262RegExpLegacyReceiver
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpLegacyReceiver.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpLegacyReceiver.lexAll s | return false
  return (RegExpLegacyReceiver.parse ts).isSome

theorem excluded_same : admitted r#"const other=$262.createRealm().global;assert.throws(TypeError,function(){Reflect.get(RegExp,'input',RegExp);},"brand");"# = false := by kernel_rfl
theorem excluded_absent : admitted r#"class MyRegExp extends RegExp {}assert.throws(TypeError,function(){MyRegExp.$0;},"brand");"# = false := by kernel_rfl
theorem excluded_readonly : admitted r#"class MyRegExp extends RegExp {}assert.throws(TypeError,function(){MyRegExp.lastMatch='';},"brand");"# = false := by kernel_rfl
theorem excluded_changed : admitted r#"class MyRegExp extends RegExp {}for(let i=1;i<=8;i++){const property="$"+i; assert.throws(TypeError,function(){MyRegExp[property];},"id"+property+"!");}"# = false := by kernel_rfl
theorem excluded_line : admitted r#"class MyRegExp extends RegExp {}for(let i=1;i<=9;i
++){const property="$"+i; assert.throws(TypeError,function(){MyRegExp[property];},"id"+property+"!");}"# = false := by kernel_rfl
theorem excluded_spaced : admitted r#"class MyRegExp extends RegExp {}for(let i=1;i< =9;i++){const property="$"+i; assert.throws(TypeError,function(){MyRegExp[property];},"id"+property+"!");}"# = false := by kernel_rfl
theorem excluded_parent : admitted r#"class MyRegExp extends Object {}assert.throws(TypeError,function(){MyRegExp.input;},"brand");"# = false := by kernel_rfl
theorem excluded_tail : admitted r#"class MyRegExp extends RegExp {}assert.throws(TypeError,function(){MyRegExp.input;},"brand");alert(0);"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpLegacyReceiver.Boundary.excluded_same
#print axioms JsProof.Test262.RegExpLegacyReceiver.Boundary.excluded_absent
#print axioms JsProof.Test262.RegExpLegacyReceiver.Boundary.excluded_readonly
#print axioms JsProof.Test262.RegExpLegacyReceiver.Boundary.excluded_changed
#print axioms JsProof.Test262.RegExpLegacyReceiver.Boundary.excluded_line
#print axioms JsProof.Test262.RegExpLegacyReceiver.Boundary.excluded_spaced
#print axioms JsProof.Test262.RegExpLegacyReceiver.Boundary.excluded_parent
#print axioms JsProof.Test262.RegExpLegacyReceiver.Boundary.excluded_tail

end JsProof.Test262.RegExpLegacyReceiver.Boundary
