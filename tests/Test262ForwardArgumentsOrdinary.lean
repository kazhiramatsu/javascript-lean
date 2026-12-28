import Test262ForwardArguments
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ForwardArguments.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := ForwardArguments.lexAll s | none
  let c ← ForwardArguments.parse ts
  return ForwardArguments.check c

theorem spread_inputs : checked r#"Function("a,b","this.step=b;").apply(null,[8,4]); assert.sameValue(this["step"],4);"# = some true := by kernel_rfl
theorem argument_counter : checked r#"var seq = 0; var gen = { toString: function() { return "v" + (++seq); } }; var pocket = {}; new Function(gen,gen,gen,"this.item=v3;").apply(pocket,(function(){return arguments;})("u","v","w")); assert.sameValue(pocket["item"],"w"); assert.sameValue(typeof this["item"],"undefined");"# = some true := by kernel_rfl
theorem collection_identity : checked r#"var holder = {}; Function("a,b", "this.buf=a;").call(holder, new Array("d","e","f")); assert.sameValue(holder.buf.length,3); assert.sameValue(holder.buf.constructor, Array); if ((holder.buf[0] !== "d") || (holder.buf[1] !== "e") || (holder.buf[2] !== "f")) { throw new Test262Error("unordered"); } if (typeof this.buf !== "undefined") { throw new Test262Error("wrong binding"); }"# = some true := by kernel_rfl
theorem returned_local : checked r#"function Box(){ var slot = {}; Function("a,b,c","this.key=a+b.length+c;").call(slot,"",arguments,7); return slot; } var slot = new Box("r",2,1,void 0); assert.sameValue(typeof this["key"],"undefined"); assert.sameValue(slot.key,"47");"# = some true := by kernel_rfl
theorem receiver_scope : checked r#"(function(){Function("q,r,s","this.k=q+r+s").apply(this,arguments);})("",3,6); assert.sameValue(this.k,"36");"# = some true := by kernel_rfl
theorem current_constructor : checked r#"function Build() { Function("x,y,z","this.entry=x+y+z").apply(this, arguments); } var made = new Build("g",4,2); assert.sameValue(made.entry,"g42"); assert.sameValue(typeof this.entry,"undefined");"# = some true := by kernel_rfl
theorem carried_length : checked r#"var seq = 0; var gen = { toString: function() { return "v" + (++seq); } }; var ref = {}; Function(gen,gen,gen,"this.done=v3+v2+v1.length").call(ref,(function(){return arguments;})("left","right"),"",6); assert.sameValue(ref.done,"62");"# = some true := by kernel_rfl

#print axioms JsProof.Test262.ForwardArguments.Ordinary.spread_inputs
#print axioms JsProof.Test262.ForwardArguments.Ordinary.argument_counter
#print axioms JsProof.Test262.ForwardArguments.Ordinary.collection_identity
#print axioms JsProof.Test262.ForwardArguments.Ordinary.returned_local
#print axioms JsProof.Test262.ForwardArguments.Ordinary.receiver_scope
#print axioms JsProof.Test262.ForwardArguments.Ordinary.current_constructor
#print axioms JsProof.Test262.ForwardArguments.Ordinary.carried_length

end JsProof.Test262.ForwardArguments.Ordinary
