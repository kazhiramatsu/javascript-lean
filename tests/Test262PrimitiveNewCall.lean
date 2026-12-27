import Test262PrimitiveNew
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PrimitiveNew.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem call_missing : checked r#"assert.throws(TypeError,()=>{new BigInt();});"# = some true := by kernel_rfl

theorem call_empty : checked r#"assert.throws(TypeError,function(){new Symbol('');});"# = some true := by kernel_rfl

theorem call_fraction : checked r#"assert.throws(TypeError,()=>{new BigInt(0.5);});"# = some true := by kernel_rfl

theorem call_syntax : checked r#"assert.throws(TypeError,function(){new BigInt('3.1');});"# = some true := by kernel_rfl

theorem call_wrong_syntax : checked r#"assert.throws(SyntaxError,()=>{new BigInt('3.1');});"# = some false := by kernel_rfl

theorem call_dormant : checked r#"assert.throws(TypeError,function(){new BigInt({valueOf(){new Test262Error();}});});"# = some true := by kernel_rfl

theorem call_throwing : checked r#"assert.throws(TypeError,()=>{new BigInt({valueOf(){throw new Test262Error();}});});"# = some true := by kernel_rfl

theorem call_wrong_early : checked r#"assert.throws(Test262Error,function(){new BigInt({valueOf(){throw new Test262Error();}});});"# = some false := by kernel_rfl

theorem call_symbol : checked r#"assert.throws(TypeError,()=>{new Symbol({toString(){throw new Test262Error();}});});"# = some true := by kernel_rfl

theorem call_wrong_symbol : checked r#"assert.throws(Test262Error,function(){new Symbol({toString(){throw new Test262Error();}});});"# = some false := by kernel_rfl

theorem call_inner_syntax : checked r#"assert.throws(SyntaxError,()=>{new BigInt(BigInt('2.0'));});"# = some true := by kernel_rfl

theorem call_wrong_order : checked r#"assert.throws(TypeError,function(){new BigInt(BigInt('2.0'));});"# = some false := by kernel_rfl

theorem call_inner_symbol : checked r#"assert.throws(SyntaxError,()=>{new Symbol(BigInt('2.0'));});"# = some true := by kernel_rfl

theorem call_inner_range : checked r#"assert.throws(RangeError,function(){new BigInt(BigInt(0.25));});"# = some true := by kernel_rfl

theorem call_wrong_range : checked r#"assert.throws(TypeError,()=>{new BigInt(BigInt(0.25));});"# = some false := by kernel_rfl

theorem call_ok_then_throws : checked r#"assert.throws(TypeError,function(){new Symbol(BigInt(1000));});"# = some true := by kernel_rfl

end JsProof.Test262.PrimitiveNew.Controls

#print axioms JsProof.Test262.PrimitiveNew.Controls.call_missing
#print axioms JsProof.Test262.PrimitiveNew.Controls.call_empty
#print axioms JsProof.Test262.PrimitiveNew.Controls.call_fraction
#print axioms JsProof.Test262.PrimitiveNew.Controls.call_syntax
#print axioms JsProof.Test262.PrimitiveNew.Controls.call_wrong_syntax
#print axioms JsProof.Test262.PrimitiveNew.Controls.call_dormant
#print axioms JsProof.Test262.PrimitiveNew.Controls.call_throwing
#print axioms JsProof.Test262.PrimitiveNew.Controls.call_wrong_early
#print axioms JsProof.Test262.PrimitiveNew.Controls.call_symbol
#print axioms JsProof.Test262.PrimitiveNew.Controls.call_wrong_symbol
#print axioms JsProof.Test262.PrimitiveNew.Controls.call_inner_syntax
#print axioms JsProof.Test262.PrimitiveNew.Controls.call_wrong_order
#print axioms JsProof.Test262.PrimitiveNew.Controls.call_inner_symbol
#print axioms JsProof.Test262.PrimitiveNew.Controls.call_inner_range
#print axioms JsProof.Test262.PrimitiveNew.Controls.call_wrong_range
#print axioms JsProof.Test262.PrimitiveNew.Controls.call_ok_then_throws
