import Test262ForwardArguments
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ForwardArguments.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := ForwardArguments.lexAll s | return false
  return (ForwardArguments.parse ts).isSome

theorem excluded_split_operator : admitted r#"var holder = {}; Function("a,b", "this.buf=a;").call(holder, new Array("d","e","f")); assert.sameValue(holder.buf.length,3); assert.sameValue(holder.buf.constructor, Array); if ((holder.buf[0] ! == "d") || (holder.buf[1] !== "e") || (holder.buf[2] !== "f")) { throw new Test262Error("unordered"); } if (typeof this.buf !== "undefined") { throw new Test262Error("wrong binding"); }"# = false := by kernel_rfl
theorem excluded_wrong_equality : admitted r#"var holder = {}; Function("a,b", "this.buf=a;").call(holder, new Array("d","e","f")); assert.sameValue(holder.buf.length,3); assert.sameValue(holder.buf.constructor, Array); if ((holder.buf[0] === "d") || (holder.buf[1] !== "e") || (holder.buf[2] !== "f")) { throw new Test262Error("unordered"); } if (typeof this.buf !== "undefined") { throw new Test262Error("wrong binding"); }"# = false := by kernel_rfl
theorem excluded_wrong_join : admitted r#"var holder = {}; Function("a,b", "this.buf=a;").call(holder, new Array("d","e","f")); assert.sameValue(holder.buf.length,3); assert.sameValue(holder.buf.constructor, Array); if ((holder.buf[0] !== "d") && (holder.buf[1] !== "e") || (holder.buf[2] !== "f")) { throw new Test262Error("unordered"); } if (typeof this.buf !== "undefined") { throw new Test262Error("wrong binding"); }"# = false := by kernel_rfl
theorem excluded_throw_gap : admitted r#"var holder = {}; Function("a,b", "this.buf=a;").call(holder, new Array("d","e","f")); assert.sameValue(holder.buf.length,3); assert.sameValue(holder.buf.constructor, Array); if ((holder.buf[0] !== "d") || (holder.buf[1] !== "e") || (holder.buf[2] !== "f")) { throw /*
*/ new Test262Error("unordered"); } if (typeof this.buf !== "undefined") { throw new Test262Error("wrong binding"); }"# = false := by kernel_rfl
theorem excluded_mixed_constructor : admitted r#"function Box(){ var slot = {}; Function("a,b,c","this.key=a+b.length+c;").call(slot,"",arguments,7); return slot; } var slot = new Remote("r",2,1,void 0); assert.sameValue(typeof this["key"],"undefined"); assert.sameValue(slot.key,"47");"# = false := by kernel_rfl
theorem excluded_unused_return : admitted r#"function Box(){ var slot = {}; Function("a,b,c","this.key=a+b.length+c;").call(slot,"",arguments,7); return this; } var slot = new Box("r",2,1,void 0); assert.sameValue(typeof this["key"],"undefined"); assert.sameValue(slot.key,"47");"# = false := by kernel_rfl
theorem excluded_early_return : admitted r#"function Box(){ var slot = {}; Function("a,b,c","this.key=a+b.length+c;").call(slot,"",arguments,7); return
slot; } var slot = new Box("r",2,1,void 0); assert.sameValue(typeof this["key"],"undefined"); assert.sameValue(slot.key,"47");"# = false := by kernel_rfl
theorem excluded_counter_alias : admitted r#"var seq = 0; var gen = { toString: function() { return "v" + (++remote); } }; var pocket = {}; new Function(gen,gen,gen,"this.item=v3;").apply(pocket,(function(){return arguments;})("u","v","w")); assert.sameValue(pocket["item"],"w"); assert.sameValue(typeof this["item"],"undefined");"# = false := by kernel_rfl
theorem excluded_increment_changed : admitted r#"var seq = 0; var gen = { toString: function() { return "v" + (seq++); } }; var pocket = {}; new Function(gen,gen,gen,"this.item=v3;").apply(pocket,(function(){return arguments;})("u","v","w")); assert.sameValue(pocket["item"],"w"); assert.sameValue(typeof this["item"],"undefined");"# = false := by kernel_rfl
theorem excluded_call_arity : admitted r#"Function("a,b","this.step=b;").apply(null,[8,4],8); assert.sameValue(this["step"],4);"# = false := by kernel_rfl
theorem excluded_holes : admitted r#"Function("a,b","this.step=b;").apply(null,[8,,4]); assert.sameValue(this["step"],4);"# = false := by kernel_rfl
theorem excluded_side_effect : admitted r#"var seq = 0; var gen = { toString: function() { return "v" + (++seq); } }; var pocket = {}; new Function(gen,gen,gen,"this.item=v3;").apply(pocket,(function(){touch(); return arguments;})("u","v","w")); assert.sameValue(pocket["item"],"w"); assert.sameValue(typeof this["item"],"undefined");"# = false := by kernel_rfl
theorem excluded_trailing_call : admitted r#"var holder = {}; Function("a,b", "this.buf=a;").call(holder, new Array("d","e","f")); assert.sameValue(holder.buf.length,3); assert.sameValue(holder.buf.constructor, Array); if ((holder.buf[0] !== "d") || (holder.buf[1] !== "e") || (holder.buf[2] !== "f")) { throw new Test262Error("unordered"); } if (typeof this.buf !== "undefined") { throw new Test262Error("wrong binding"); } finalCall();"# = false := by kernel_rfl

#print axioms JsProof.Test262.ForwardArguments.Boundary.excluded_split_operator
#print axioms JsProof.Test262.ForwardArguments.Boundary.excluded_wrong_equality
#print axioms JsProof.Test262.ForwardArguments.Boundary.excluded_wrong_join
#print axioms JsProof.Test262.ForwardArguments.Boundary.excluded_throw_gap
#print axioms JsProof.Test262.ForwardArguments.Boundary.excluded_mixed_constructor
#print axioms JsProof.Test262.ForwardArguments.Boundary.excluded_unused_return
#print axioms JsProof.Test262.ForwardArguments.Boundary.excluded_early_return
#print axioms JsProof.Test262.ForwardArguments.Boundary.excluded_counter_alias
#print axioms JsProof.Test262.ForwardArguments.Boundary.excluded_increment_changed
#print axioms JsProof.Test262.ForwardArguments.Boundary.excluded_call_arity
#print axioms JsProof.Test262.ForwardArguments.Boundary.excluded_holes
#print axioms JsProof.Test262.ForwardArguments.Boundary.excluded_side_effect
#print axioms JsProof.Test262.ForwardArguments.Boundary.excluded_trailing_call

end JsProof.Test262.ForwardArguments.Boundary
