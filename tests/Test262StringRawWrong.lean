import Test262StringRaw
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringRaw.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringRaw.lexAll s | none
  let c ← StringRaw.parse ts
  return StringRaw.check c

theorem bad_hole : checked r#"assert.sameValue(String.raw({raw:{length:1}}),"");
"# = some false := by kernel_rfl
theorem bad_length : checked r#"assert.sameValue(String.raw({raw:{0:"hidden"}}),"hidden");
"# = some false := by kernel_rfl
theorem bad_sub : checked r#"assert.sameValue(String.raw({raw:["a","b"]},1,2),"a1b2");
"# = some false := by kernel_rfl
theorem bad_order : checked r#"assert.throws(TypeError,function(){String.raw({raw:[{toString(){throw new Test262Error();}},""]},Symbol());});
"# = some false := by kernel_rfl
theorem bad_class : checked r#"assert.throws(Test262Error,function(){String.raw({raw:{length:1,0:Symbol()}});});
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringRaw.Wrong.bad_hole
#print axioms JsProof.Test262.StringRaw.Wrong.bad_length
#print axioms JsProof.Test262.StringRaw.Wrong.bad_sub
#print axioms JsProof.Test262.StringRaw.Wrong.bad_order
#print axioms JsProof.Test262.StringRaw.Wrong.bad_class

end JsProof.Test262.StringRaw.Wrong
