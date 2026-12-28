import Test262ForwardArguments
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ForwardArguments.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := ForwardArguments.lexAll s | none
  let c ← ForwardArguments.parse ts
  return ForwardArguments.check c

theorem wrong_kind : checked r#"Function("a,b","this.step=b;").call(null,[8,4]); assert.sameValue(this["step"],4);"# = some false := by kernel_rfl
theorem wrong_order : checked r#"var seq = 0; var gen = { toString: function() { return "v" + (++seq); } }; var pocket = {}; new Function(gen,gen,gen,"this.item=v1;").apply(pocket,(function(){return arguments;})("u","v","w")); assert.sameValue(pocket["item"],"w"); assert.sameValue(typeof this["item"],"undefined");"# = some false := by kernel_rfl
theorem one_wrong : checked r#"var holder = {}; Function("a,b", "this.buf=a;").call(holder, new Array("d","e","f")); assert.sameValue(holder.buf.length,3); assert.sameValue(holder.buf.constructor, Array); if ((holder.buf[0] !== "d") || (holder.buf[1] !== "d") || (holder.buf[2] !== "f")) { throw new Test262Error("unordered"); } if (typeof this.buf !== "undefined") { throw new Test262Error("wrong binding"); }"# = some false := by kernel_rfl
theorem wrong_frame : checked r#"function Box(){ var slot = {}; Function("a,b,c","this.key=a+b.length+c;").call(slot,"",arguments,7); return slot; } var slot = new Box("r",2,1,void 0); assert.sameValue(typeof this["key"],"undefined"); assert.sameValue(slot.key,"37");"# = some false := by kernel_rfl
theorem wrong_last : checked r#"var holder = {}; Function("a,b", "this.buf=a;").call(holder, new Array("d","e","f")); assert.sameValue(holder.buf.length,3); assert.sameValue(holder.buf.constructor, Array); if ((holder.buf[0] !== "d") || (holder.buf[1] !== "e") || (holder.buf[2] !== "f")) { throw new Test262Error("unordered"); } if (typeof holder.buf !== "undefined") { throw new Test262Error("wrong binding"); }"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ForwardArguments.Wrong.wrong_kind
#print axioms JsProof.Test262.ForwardArguments.Wrong.wrong_order
#print axioms JsProof.Test262.ForwardArguments.Wrong.one_wrong
#print axioms JsProof.Test262.ForwardArguments.Wrong.wrong_frame
#print axioms JsProof.Test262.ForwardArguments.Wrong.wrong_last

end JsProof.Test262.ForwardArguments.Wrong
