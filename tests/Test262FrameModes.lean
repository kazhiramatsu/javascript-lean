import Test262Frame
import Test262Reflexivity

/-! Both Script modes must be certified. A single passing observation
gives no guarantee for the other invocation's this binding. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FrameScripts.Controls

private def verdicts (source : String) : Option (Bool × Bool × Bool) := do
  let .ok ts := lexAll source | none
  let ss ← parse ts
  return (inMode false ss,inMode true ss,check ss)

theorem implicit_loose : verdicts r#"var a=[1].map(function(){return this;});assert.sameValue(a[0],this);"# = some (true,false,false) := by kernel_rfl

theorem implicit_strict : verdicts r#"var a=[1].map(function(){return this;});assert.sameValue(a[0],undefined);"# = some (false,true,false) := by kernel_rfl

theorem implicit_reduce_loose : verdicts r#"var a=[1].reduce(function(){return this;},7);assert.sameValue(a,this);"# = some (true,false,false) := by kernel_rfl

theorem implicit_reduce_strict : verdicts r#"var a=[1].reduce(function(){return this;},7);assert.sameValue(a,undefined);"# = some (false,true,false) := by kernel_rfl

theorem implicit_reduce_right_loose : verdicts r#"var a=[1].reduceRight(function(){return this;},7);assert.sameValue(a,this);"# = some (true,false,false) := by kernel_rfl

theorem implicit_reduce_right_strict : verdicts r#"var a=[1].reduceRight(function(){return this;},7);assert.sameValue(a,undefined);"# = some (false,true,false) := by kernel_rfl

theorem explicit_null_loose : verdicts r#"var a=[1].map(function(){return this;},null);assert.sameValue(a[0],this);"# = some (true,false,false) := by kernel_rfl

theorem explicit_null_strict : verdicts r#"var a=[1].map(function(){return this;},null);assert.sameValue(a[0],null);"# = some (false,true,false) := by kernel_rfl

theorem explicit_undefined_loose : verdicts r#"var a=[1].map(function(){return this;},undefined);assert.sameValue(a[0],this);"# = some (true,false,false) := by kernel_rfl

theorem explicit_undefined_strict : verdicts r#"var a=[1].map(function(){return this;},undefined);assert.sameValue(a[0],undefined);"# = some (false,true,false) := by kernel_rfl

theorem negative_zero_loose : verdicts r#"var a=[1].map(function(){return typeof this;},-0);assert.sameValue(a[0],'object');"# = some (true,false,false) := by kernel_rfl

theorem negative_zero_strict : verdicts r#"var a=[1].map(function(){return typeof this;},-0);assert.sameValue(a[0],'number');"# = some (false,true,false) := by kernel_rfl

theorem false_receiver_loose : verdicts r#"var a=[1].map(function(){return this===false;},false);assert.sameValue(a[0],false);"# = some (true,false,false) := by kernel_rfl

theorem false_receiver_strict : verdicts r#"var a=[1].map(function(){return this===false;},false);assert.sameValue(a[0],true);"# = some (false,true,false) := by kernel_rfl

theorem string_receiver_loose : verdicts r#"var a=[1].map(function(){return this instanceof String;},'');assert.sameValue(a[0],true);"# = some (true,false,false) := by kernel_rfl

theorem string_receiver_strict : verdicts r#"var a=[1].map(function(){return this instanceof String;},'');assert.sameValue(a[0],false);"# = some (false,true,false) := by kernel_rfl

theorem number_receiver_loose : verdicts r#"var a=[1].map(function(){return this instanceof Number;},Infinity);assert.sameValue(a[0],true);"# = some (true,false,false) := by kernel_rfl

theorem number_receiver_strict : verdicts r#"var a=[1].map(function(){return this instanceof Number;},Infinity);assert.sameValue(a[0],false);"# = some (false,true,false) := by kernel_rfl

theorem boolean_receiver_loose : verdicts r#"var a=[1].map(function(){return this instanceof Boolean;},true);assert.sameValue(a[0],true);"# = some (true,false,false) := by kernel_rfl

theorem boolean_receiver_strict : verdicts r#"var a=[1].map(function(){return this instanceof Boolean;},true);assert.sameValue(a[0],false);"# = some (false,true,false) := by kernel_rfl

theorem wrapper_fresh_loose : verdicts r#"var a=[1,2].map(function(){return this;},true);var x=a[0];var y=a[1];var b=[x].map(function(v){return v===y;});assert.sameValue(b[0],false);"# = some (true,false,false) := by kernel_rfl

theorem wrapper_fresh_strict : verdicts r#"var a=[1,2].map(function(){return this;},true);var x=a[0];var y=a[1];var b=[x].map(function(v){return v===y;});assert.sameValue(b[0],true);"# = some (false,true,false) := by kernel_rfl

end JsProof.Test262.FrameScripts.Controls

#print axioms JsProof.Test262.FrameScripts.Controls.implicit_loose
#print axioms JsProof.Test262.FrameScripts.Controls.implicit_strict
#print axioms JsProof.Test262.FrameScripts.Controls.implicit_reduce_loose
#print axioms JsProof.Test262.FrameScripts.Controls.implicit_reduce_strict
#print axioms JsProof.Test262.FrameScripts.Controls.implicit_reduce_right_loose
#print axioms JsProof.Test262.FrameScripts.Controls.implicit_reduce_right_strict
#print axioms JsProof.Test262.FrameScripts.Controls.explicit_null_loose
#print axioms JsProof.Test262.FrameScripts.Controls.explicit_null_strict
#print axioms JsProof.Test262.FrameScripts.Controls.explicit_undefined_loose
#print axioms JsProof.Test262.FrameScripts.Controls.explicit_undefined_strict
#print axioms JsProof.Test262.FrameScripts.Controls.negative_zero_loose
#print axioms JsProof.Test262.FrameScripts.Controls.negative_zero_strict
#print axioms JsProof.Test262.FrameScripts.Controls.false_receiver_loose
#print axioms JsProof.Test262.FrameScripts.Controls.false_receiver_strict
#print axioms JsProof.Test262.FrameScripts.Controls.string_receiver_loose
#print axioms JsProof.Test262.FrameScripts.Controls.string_receiver_strict
#print axioms JsProof.Test262.FrameScripts.Controls.number_receiver_loose
#print axioms JsProof.Test262.FrameScripts.Controls.number_receiver_strict
#print axioms JsProof.Test262.FrameScripts.Controls.boolean_receiver_loose
#print axioms JsProof.Test262.FrameScripts.Controls.boolean_receiver_strict
#print axioms JsProof.Test262.FrameScripts.Controls.wrapper_fresh_loose
#print axioms JsProof.Test262.FrameScripts.Controls.wrapper_fresh_strict
