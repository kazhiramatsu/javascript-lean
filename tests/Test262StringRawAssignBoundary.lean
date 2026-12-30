import Test262StringRawAssign
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringRawAssign.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringRawAssign.lexAll s | return false
  return (StringRawAssign.parse ts).isSome

theorem excluded_no_binding : admitted r#"x.raw=['A'];assert.sameValue(String.raw(x),"A");"# = false := by kernel_rfl
theorem excluded_rename : admitted r#"var x=[];y.raw=[];assert.sameValue(String.raw(x),"");"# = false := by kernel_rfl
theorem excluded_hidden : admitted r#"var String=[];String.raw=[];assert.sameValue(String.raw(String),"");"# = false := by kernel_rfl
theorem excluded_prototype : admitted r#"var x=[];x.raw={"__proto__":null};assert.sameValue(String.raw(x),"");"# = false := by kernel_rfl
theorem excluded_dupe : admitted r#"var x=[];x.raw={length:1,"length":2};assert.sameValue(String.raw(x),"");"# = false := by kernel_rfl
theorem excluded_embedded : admitted r#"var x=[];x.raw=[{}];assert.sameValue(String.raw(x),"");"# = false := by kernel_rfl
theorem excluded_reinit : admitted r#"var x=[];var x=[];x.raw=[];assert.sameValue(String.raw(x),"");"# = false := by kernel_rfl
theorem excluded_suffix : admitted r#"var x=[];x.raw=[];assert.sameValue(String.raw(x),"");x;"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringRawAssign.Boundary.excluded_no_binding
#print axioms JsProof.Test262.StringRawAssign.Boundary.excluded_rename
#print axioms JsProof.Test262.StringRawAssign.Boundary.excluded_hidden
#print axioms JsProof.Test262.StringRawAssign.Boundary.excluded_prototype
#print axioms JsProof.Test262.StringRawAssign.Boundary.excluded_dupe
#print axioms JsProof.Test262.StringRawAssign.Boundary.excluded_embedded
#print axioms JsProof.Test262.StringRawAssign.Boundary.excluded_reinit
#print axioms JsProof.Test262.StringRawAssign.Boundary.excluded_suffix

end JsProof.Test262.StringRawAssign.Boundary
