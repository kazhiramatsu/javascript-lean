import Test262ForwardReceiver
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ForwardReceiver.Sloppy

private def checked (s : String) : Option Bool := do
  let .ok ts := ForwardReceiver.lexAll s | none
  let c ← ForwardReceiver.parse ts
  return ForwardReceiver.check false false c

theorem ctor_inner : checked r#"function Holder(){(function(){this.token="slate"}).call(null);} var slot = new Holder; assert.sameValue(this['token'],"slate"); assert.sameValue(typeof slot.token, "undefined");"# = some true := by kernel_rfl
theorem hoisted : checked r#"var fn = function(){this.paint = true; return this;}; var answer = fn.apply(later); assert.sameValue(typeof later, "undefined"); assert(answer["paint"],"returned global"); var later;"# = some true := by kernel_rfl
theorem detached_string : checked r#"var t = "blue"; var result = (function(){ this.done = true; return this; }).call(t); assert.sameValue(typeof t.done, "undefined"); assert(result.done);"# = some true := by kernel_rfl
theorem wrong_global : checked r#"(function Window(){(function(){this.stroke = 5;}).apply(undefined);})(); assert.sameValue(this.stroke, 6);"# = some false := by kernel_rfl

theorem implicit_ok : checked r#"publish = function(){this.ready=true; return this;}; copy = publish.apply(held); assert.sameValue(typeof held, "undefined"); assert(copy.ready); var held;"# = some true := by kernel_rfl

#print axioms JsProof.Test262.ForwardReceiver.Sloppy.implicit_ok
#print axioms JsProof.Test262.ForwardReceiver.Sloppy.ctor_inner
#print axioms JsProof.Test262.ForwardReceiver.Sloppy.hoisted
#print axioms JsProof.Test262.ForwardReceiver.Sloppy.detached_string
#print axioms JsProof.Test262.ForwardReceiver.Sloppy.wrong_global

end JsProof.Test262.ForwardReceiver.Sloppy
