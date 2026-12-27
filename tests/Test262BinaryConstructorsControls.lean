import Test262Binary
import Test262Reflexivity

/-! Handwritten cross-engine controls for operator evaluation. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BinaryScript.Controls.Constructors

private def checked (body : String) : Option Bool := do
  let .ok ts := lexAll body | none
  let p ← parse false ts
  let q ← parse true ts
  let ok := check false p
  guard (ok == check true q)
  return ok

theorem laterDeclaration : checked r#"assert.throws(E,function(){x+1;});function E(){}var x={valueOf:function(){throw new E();}};"# = some false := by kernel_rfl
theorem hoist : checked r#"var x={valueOf:function(){throw new E();}};assert.throws(E,function(){x+1;});function E(){}"# = some true := by kernel_rfl
theorem unknown : checked r#"function E(){}function F(){}var x={valueOf:function(){throw new E();}};assert.throws(F,function(){x>0;});"# = some false := by kernel_rfl
theorem skipMethod : checked r#"function bad(){throw new Test262Error();}var x={[Symbol.toPrimitive]:function(){return 10n;},valueOf:bad,toString:bad};assert.sameValue(x%3n,1n);"# = some true := by kernel_rfl
theorem nonPrimitive : checked r#"var x={valueOf:function(){return Object(3);},toString:function(){return 5;}};assert.sameValue(x+1,6);"# = some true := by kernel_rfl
theorem noCallable : checked r#"var x={valueOf:{},toString:1};assert.throws(TypeError,function(){x-1;});"# = some true := by kernel_rfl
theorem boxedResult : checked r#"var x={[Symbol.toPrimitive]:function(){return Object(2);}};assert.throws(TypeError,function(){x+0;});"# = some true := by kernel_rfl
theorem inherit : checked r#"function C(){}var x={valueOf:function(){throw new C();}};var A=C;assert.throws(A,function(){x>=0;});"# = some true := by kernel_rfl

end JsProof.Test262.BinaryScript.Controls.Constructors

#print axioms JsProof.Test262.BinaryScript.Controls.Constructors.laterDeclaration
#print axioms JsProof.Test262.BinaryScript.Controls.Constructors.hoist
#print axioms JsProof.Test262.BinaryScript.Controls.Constructors.unknown
#print axioms JsProof.Test262.BinaryScript.Controls.Constructors.skipMethod
#print axioms JsProof.Test262.BinaryScript.Controls.Constructors.nonPrimitive
#print axioms JsProof.Test262.BinaryScript.Controls.Constructors.noCallable
#print axioms JsProof.Test262.BinaryScript.Controls.Constructors.boxedResult
#print axioms JsProof.Test262.BinaryScript.Controls.Constructors.inherit
