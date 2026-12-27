import Test262StringExotic
import Test262Reflexivity
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.StringExotic.Boundary

private def accepted (help : Bool) (s : String) : Bool := Id.run do
  let .ok ts := lexAll s | return false
  let some p := parse ts | return false
  return check help p

theorem global : accepted false r#"var String=String('x');assert.sameValue(String[0],'x');"# = false := by kernel_rfl

theorem wrong_binding : accepted false r#"var entry=String('a');assert.sameValue(other[0],'a');"# = false := by kernel_rfl

theorem no_assertion : accepted false r#"var data=new String('a');"# = false := by kernel_rfl

theorem duplicate_attribute : accepted true r#"var box=new String('r');verifyProperty(box,'0',{writable:true,writable:false,enumerable:true,configurable:false});"# = false := by kernel_rfl

theorem other_rhs : accepted false r#"var box=new String('r');box.a=make();assert.sameValue(box.a,1);"# = false := by kernel_rfl

theorem shadow : accepted false r#"var Math=String('r');assert.sameValue(Math[Math.pow(2,2)-1],undefined);"# = false := by kernel_rfl

theorem extra : accepted false r#"var entry=String('a');assert.sameValue(entry[0],'a');throw new Error();"# = false := by kernel_rfl

theorem bad_receiver : accepted true r#"var e=String('a');verifyProperty(e,'0',{writable:false,enumerable:true,configurable:false});"# = false := by kernel_rfl

theorem prototype_name : accepted false r#"var e=new String('a');assert.sameValue(e['constructor'],undefined);"# = false := by kernel_rfl

theorem legacy_proto : accepted false r#"var e=new String('a');e.__proto__=false;assert.sameValue(e['__proto__'],false);"# = false := by kernel_rfl

theorem primitive_write : accepted false r#"var e=String('a');e.test=1;assert.sameValue(e['test'],1);"# = false := by kernel_rfl

theorem wrong_helper : accepted false r#"var e=new String('a');verifyProperty(e,'0',{writable:false,enumerable:true,configurable:false});"# = false := by kernel_rfl

end JsProof.Test262.StringExotic.Boundary

#print axioms JsProof.Test262.StringExotic.Boundary.global
#print axioms JsProof.Test262.StringExotic.Boundary.wrong_binding
#print axioms JsProof.Test262.StringExotic.Boundary.no_assertion
#print axioms JsProof.Test262.StringExotic.Boundary.duplicate_attribute
#print axioms JsProof.Test262.StringExotic.Boundary.other_rhs
#print axioms JsProof.Test262.StringExotic.Boundary.shadow
#print axioms JsProof.Test262.StringExotic.Boundary.extra
#print axioms JsProof.Test262.StringExotic.Boundary.bad_receiver
#print axioms JsProof.Test262.StringExotic.Boundary.prototype_name
#print axioms JsProof.Test262.StringExotic.Boundary.legacy_proto
#print axioms JsProof.Test262.StringExotic.Boundary.primitive_write
#print axioms JsProof.Test262.StringExotic.Boundary.wrong_helper
