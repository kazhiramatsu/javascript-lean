import Test262StringRaw
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringRaw.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringRaw.lexAll s | return false
  return (StringRaw.parse ts).isSome

theorem excluded_shadow : admitted r#"var String = {raw: ['a']}; assert.sameValue(String.raw(String),'a');
"# = false := by kernel_rfl
theorem excluded_wrong_binding : admitted r#"var a = String.raw({raw:[]}); assert.sameValue(b,'');
"# = false := by kernel_rfl
theorem excluded_duplicate : admitted r#"assert.sameValue(String.raw({raw:{length:1,0:"a","0":"b"}}),"b");
"# = false := by kernel_rfl
theorem excluded_proto : admitted r#"assert.sameValue(String.raw({raw:{"__proto__":null}}),"");
"# = false := by kernel_rfl
theorem excluded_raw_string : admitted r#"assert.sameValue(String.raw({raw:"ab"}),"ab");
"# = false := by kernel_rfl
theorem excluded_missing : admitted r#"var words = {raw:[]};
"# = false := by kernel_rfl
theorem excluded_unknown : admitted r#"value = String.raw({raw:[]}); assert.sameValue(value,'');
"# = false := by kernel_rfl
theorem excluded_restricted : admitted r#"assert.sameValue(String.raw({raw:[{toString(){return
'abc';}}]}),"abc");
"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"assert.sameValue(String.raw({raw:[]}),""); extra();
"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringRaw.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringRaw.Boundary.excluded_wrong_binding
#print axioms JsProof.Test262.StringRaw.Boundary.excluded_duplicate
#print axioms JsProof.Test262.StringRaw.Boundary.excluded_proto
#print axioms JsProof.Test262.StringRaw.Boundary.excluded_raw_string
#print axioms JsProof.Test262.StringRaw.Boundary.excluded_missing
#print axioms JsProof.Test262.StringRaw.Boundary.excluded_unknown
#print axioms JsProof.Test262.StringRaw.Boundary.excluded_restricted
#print axioms JsProof.Test262.StringRaw.Boundary.excluded_trailing

end JsProof.Test262.StringRaw.Boundary
