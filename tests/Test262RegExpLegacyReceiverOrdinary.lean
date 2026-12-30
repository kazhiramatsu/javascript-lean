import Test262RegExpLegacyReceiver
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpLegacyReceiver.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpLegacyReceiver.lexAll s | none
  let c ← RegExpLegacyReceiver.parse ts
  return RegExpLegacyReceiver.check c

theorem inherited : checked r#"class MyRegExp extends RegExp {}assert.throws(TypeError,function(){MyRegExp["$'"];},"brand");assert.throws(TypeError,function(){MyRegExp.lastMatch;},"brand");"# = some true := by kernel_rfl
theorem write_first : checked r#"class MyRegExp extends RegExp {}assert.throws(TypeError,function(){MyRegExp.$_='kept';},"brand");assert.throws(TypeError,function(){MyRegExp.input;},"brand");"# = some true := by kernel_rfl
theorem foreign_set : checked r#"const other=$262.createRealm().global;assert.throws(TypeError,function(){Reflect.set(RegExp,"input","no",other.RegExp);},"brand");"# = some true := by kernel_rfl
theorem loop : checked r#"class MyRegExp extends RegExp {}for(let i=1;i<=9;i++){const property="$"+i; assert.throws(TypeError,function(){MyRegExp[property];},"id"+property+"!");}"# = some true := by kernel_rfl
theorem loop_other : checked r#"const other=$262.createRealm().global;for(let i=1;i<=9;i++){const property="$"+i; assert.throws(TypeError,function(){Reflect.get(RegExp,property,other.RegExp);},"id"+property+"!");}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpLegacyReceiver.Ordinary.inherited
#print axioms JsProof.Test262.RegExpLegacyReceiver.Ordinary.write_first
#print axioms JsProof.Test262.RegExpLegacyReceiver.Ordinary.foreign_set
#print axioms JsProof.Test262.RegExpLegacyReceiver.Ordinary.loop
#print axioms JsProof.Test262.RegExpLegacyReceiver.Ordinary.loop_other

end JsProof.Test262.RegExpLegacyReceiver.Ordinary
