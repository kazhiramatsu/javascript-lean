import Test262Binary
import Test262Reflexivity

/-! Handwritten cross-engine controls for operator evaluation. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BinaryScript.Controls.Coercion

private def checked (body : String) : Option Bool := do
  let .ok ts := lexAll body | none
  let p ← parse false ts
  let q ← parse true ts
  let ok := check false p
  guard (ok == check true q)
  return ok

theorem preferSymbol : checked r#"var x={[Symbol.toPrimitive]:function(){return 8n;},valueOf:function(){throw 'bad';}};assert.sameValue(x-1n,7n);"# = some true := by kernel_rfl
theorem symbolReceiver : checked r#"var x={[Symbol.toPrimitive]:function(){return this;},valueOf:function(){return 9;}};assert.throws(TypeError,function(){x*2;});"# = some true := by kernel_rfl
theorem missing : checked r#"var x={[Symbol.toPrimitive]:null,valueOf:function(){return 0;}};assert(x==0);"# = some true := by kernel_rfl
theorem nonCallable : checked r#"var x={[Symbol.toPrimitive]:4,valueOf:function(){return 1;}};assert.throws(TypeError,function(){x/3;});"# = some true := by kernel_rfl
theorem symbolResult : checked r#"var x={valueOf:function(){return Symbol('v');}};assert.throws(TypeError,function(){x+1;});"# = some true := by kernel_rfl
theorem reference : checked r#"var f=function(){return 3n;};var x={valueOf:f};assert.sameValue(x**2n,9n);"# = some true := by kernel_rfl
theorem same : checked r#"var x={valueOf:function(){throw 'bad';}};assert(x==x);assert(x!=null);"# = some true := by kernel_rfl
theorem compare : checked r#"var x={valueOf:function(){throw 'left';}};var y={valueOf:function(){throw 'right';}};try{x>y;throw new Test262Error('missing');}catch(e){if(e==='right'){throw new Test262Error('first');}else{if(e!=='left'){throw new Test262Error('wrong');}}}"# = some true := by kernel_rfl
theorem rhs : checked r#"var x={valueOf:function(){throw 'left';}};var f=function(){throw 'right';};try{x+f();throw new Test262Error('missing');}catch(e){if(e!=='right'){throw new Test262Error('wrong');}}"# = some true := by kernel_rfl
theorem wrongCatch : checked r#"var f=function(){throw 'x';};try{f();throw new Test262Error('missing');}catch(e){if(e!=='y'){throw new Test262Error('wrong');}}"# = some false := by kernel_rfl
theorem optional : checked r#"var x={valueOf:function(){return 2;}};try{x*4;}catch(e){if(e!=='x'){throw new Test262Error('wrong');}}assert.sameValue(x+1,3);"# = some true := by kernel_rfl
theorem observed : checked r#"var x={valueOf:function(){return 2;}};assert.sameValue(x*4,4);"# = some false := by kernel_rfl

end JsProof.Test262.BinaryScript.Controls.Coercion

#print axioms JsProof.Test262.BinaryScript.Controls.Coercion.preferSymbol
#print axioms JsProof.Test262.BinaryScript.Controls.Coercion.symbolReceiver
#print axioms JsProof.Test262.BinaryScript.Controls.Coercion.missing
#print axioms JsProof.Test262.BinaryScript.Controls.Coercion.nonCallable
#print axioms JsProof.Test262.BinaryScript.Controls.Coercion.symbolResult
#print axioms JsProof.Test262.BinaryScript.Controls.Coercion.reference
#print axioms JsProof.Test262.BinaryScript.Controls.Coercion.same
#print axioms JsProof.Test262.BinaryScript.Controls.Coercion.compare
#print axioms JsProof.Test262.BinaryScript.Controls.Coercion.rhs
#print axioms JsProof.Test262.BinaryScript.Controls.Coercion.wrongCatch
#print axioms JsProof.Test262.BinaryScript.Controls.Coercion.optional
#print axioms JsProof.Test262.BinaryScript.Controls.Coercion.observed
