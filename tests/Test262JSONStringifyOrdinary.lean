import Test262JSONStringify
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONStringify.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONStringify.lexAll s | none
  let c ← JSONStringify.parse ts
  return JSONStringify.check c

theorem ordered_list : checked r#"var thing={a:7,z:null};assert.sameValue(JSON.stringify(thing,['z','a','a']),'{"z":null,"a":7}');"# = some true := by kernel_rfl
theorem symbol_values : checked r#"var sig=Symbol('slot');var r={x:sig};r[sig]=3;assert.sameValue(JSON.stringify([sig,r]),'[null,{}]');"# = some true := by kernel_rfl
theorem big_array : checked r#"assert.throws(TypeError,()=>JSON.stringify([Object(2n)]));"# = some true := by kernel_rfl
theorem space_width : checked r#"assert.sameValue(JSON.stringify([{},4],null,new Number(2.9)),JSON.stringify([{},4],null,'  '));"# = some true := by kernel_rfl
theorem sparse_filter : checked r#"var keys=new Array(4);keys[2]='ok';assert.sameValue(JSON.stringify({ok:5,lost:false},keys),'{"ok":5}');"# = some true := by kernel_rfl
theorem pair_escape : checked r#"assert.sameValue(JSON.stringify('\uD820\n\uDc02\uD821\uDC01'),'"\\ud820\\n\\udc02\uD821\uDC01"');"# = some true := by kernel_rfl
theorem circular : checked r#"var obj={};obj.b=obj;assert.throws(TypeError,function(){JSON.stringify(obj);});"# = some true := by kernel_rfl
theorem empty_function : checked r#"assert.sameValue(JSON.stringify({item:function(){},ok:true}),'{"ok":true}');"# = some true := by kernel_rfl

#print axioms JsProof.Test262.JSONStringify.Ordinary.ordered_list
#print axioms JsProof.Test262.JSONStringify.Ordinary.symbol_values
#print axioms JsProof.Test262.JSONStringify.Ordinary.big_array
#print axioms JsProof.Test262.JSONStringify.Ordinary.space_width
#print axioms JsProof.Test262.JSONStringify.Ordinary.sparse_filter
#print axioms JsProof.Test262.JSONStringify.Ordinary.pair_escape
#print axioms JsProof.Test262.JSONStringify.Ordinary.circular
#print axioms JsProof.Test262.JSONStringify.Ordinary.empty_function

end JsProof.Test262.JSONStringify.Ordinary
