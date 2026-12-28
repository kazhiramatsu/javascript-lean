import Test262ForwardReceiver
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ForwardReceiver.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := ForwardReceiver.lexAll s | return false
  return (ForwardReceiver.parse ts).isSome

theorem excluded_reserved : admitted r#"function Holder(){(function(){this.constructor="slate"}).call(null);} var slot = new Holder; assert.sameValue(this['constructor'],"slate"); assert.sameValue(typeof slot.constructor, "undefined");"# = false := by kernel_rfl
theorem excluded_line_return : admitted r#"var fn = function(){this.paint = true; return /*
*/ this;}; var answer = fn.apply(later); assert.sameValue(typeof later, "undefined"); assert(answer["paint"],"returned global"); var later;"# = false := by kernel_rfl
theorem excluded_hidden_call : admitted r#"(function Window(){(function(){this.stroke = 5;}).apply(undefined,[]);})(); assert.sameValue(this.stroke, 6);"# = false := by kernel_rfl
theorem excluded_duplicate : admitted r#"var fn = function(){this.paint = true; return this;}; var answer = fn.apply(answer); assert.sameValue(typeof answer, "undefined"); assert(answer["paint"],"returned global"); var answer;"# = false := by kernel_rfl
theorem excluded_undeclared : admitted r#"var fn = function(){this.paint = true; return this;}; var answer = fn.apply(later); assert.sameValue(typeof later, "undefined"); assert(answer["paint"],"returned global"); "# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var fn = function() { this.changed = true; }; var Function = {}; fn.call(Function); assert(Function.changed);"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"var fn = function() { this.changed = true; }; var item = {}; other.call(item); assert(item.changed);"# = false := by kernel_rfl
theorem excluded_wrong_global : admitted r#"function Holder(){(function(){this.slot="slate"}).call(null);} var slot = new Holder; assert.sameValue(this['slot'],"slate"); assert.sameValue(typeof slot.slot, "undefined");"# = false := by kernel_rfl
theorem excluded_captured : admitted r#"var t = "blue"; var result = (function(){ this.done = t; return this; }).call(t); assert.sameValue(typeof t.done, "undefined"); assert(result.done);"# = false := by kernel_rfl
theorem excluded_strict_directive : admitted r#"var amount = 8; var after = new Function("'use strict'; this.used=true; return this;").apply(amount); assert.sameValue(typeof amount.used,"undefined"); assert(after.used);"# = false := by kernel_rfl
theorem excluded_hidden_eval : admitted r#"eval("(function(){this.steps=9}).apply(); fail()"); assert.sameValue(this.steps,9);"# = false := by kernel_rfl
theorem excluded_inner_break : admitted r#"var amount = 8; var after = new Function("this.used=true; return\nthis;").apply(amount); assert.sameValue(typeof amount.used,"undefined"); assert(after.used);"# = false := by kernel_rfl
theorem excluded_unrelated_tail : admitted r#"var amount = 8; var after = new Function("this.used=true; return this;").apply(amount); assert.sameValue(typeof amount.used,"undefined"); assert(after.used); missed();"# = false := by kernel_rfl

theorem excluded_missing_receiver : admitted r#"publish = function(){this.ready=true; return this;}; copy = publish.apply(held); assert.sameValue(typeof held, "undefined"); assert(copy.ready); "# = false := by kernel_rfl
theorem excluded_implicit_collision : admitted r#"publish = function(){this.ready=true; return this;}; publish = publish.apply(held); assert.sameValue(typeof held, "undefined"); assert(publish.ready); var held;"# = false := by kernel_rfl

private def bothModes (s : String) : Option Bool := do
  let .ok ts := ForwardReceiver.lexAll s | none
  let c ← ForwardReceiver.parse ts
  return ForwardReceiver.check false true c

theorem restricted_to_sloppy : bothModes r#"publish = function(){this.ready=true; return this;}; copy = publish.apply(held); assert.sameValue(typeof held, "undefined"); assert(copy.ready); var held;"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ForwardReceiver.Boundary.excluded_missing_receiver
#print axioms JsProof.Test262.ForwardReceiver.Boundary.excluded_implicit_collision
#print axioms JsProof.Test262.ForwardReceiver.Boundary.restricted_to_sloppy
#print axioms JsProof.Test262.ForwardReceiver.Boundary.excluded_reserved
#print axioms JsProof.Test262.ForwardReceiver.Boundary.excluded_line_return
#print axioms JsProof.Test262.ForwardReceiver.Boundary.excluded_hidden_call
#print axioms JsProof.Test262.ForwardReceiver.Boundary.excluded_duplicate
#print axioms JsProof.Test262.ForwardReceiver.Boundary.excluded_undeclared
#print axioms JsProof.Test262.ForwardReceiver.Boundary.excluded_shadow
#print axioms JsProof.Test262.ForwardReceiver.Boundary.excluded_alias
#print axioms JsProof.Test262.ForwardReceiver.Boundary.excluded_wrong_global
#print axioms JsProof.Test262.ForwardReceiver.Boundary.excluded_captured
#print axioms JsProof.Test262.ForwardReceiver.Boundary.excluded_strict_directive
#print axioms JsProof.Test262.ForwardReceiver.Boundary.excluded_hidden_eval
#print axioms JsProof.Test262.ForwardReceiver.Boundary.excluded_inner_break
#print axioms JsProof.Test262.ForwardReceiver.Boundary.excluded_unrelated_tail

end JsProof.Test262.ForwardReceiver.Boundary
