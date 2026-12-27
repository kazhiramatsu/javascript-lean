import Test262StringCallback
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringCallback.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem unknown : accepted "function stop(){throw new Test262Error();}assert.throws(Test262Error,function(){'qxx'.replaceAll('x',free);});" = false := by kernel_rfl

theorem collision : accepted "function assert(){throw new Test262Error();}assert.throws(Test262Error,function(){'qxx'.replaceAll('x',assert);});" = false := by kernel_rfl

theorem duplicate : accepted "function stop(){throw new Test262Error();}function stop(){throw new Test262Error();}assert.throws(Test262Error,function(){'qxx'.replaceAll('x',stop);});" = false := by kernel_rfl

theorem newline : accepted "function wrapped(){return\n{toString(){throw new Test262Error();}}}assert.throws(Test262Error,function(){'qxx'.replaceAll('x',wrapped);});" = false := by kernel_rfl

theorem shadow : accepted "function wrapped(Test262Error){return {toString(){throw new Test262Error();}}}assert.throws(Test262Error,function(){'qxx'.replaceAll('x',wrapped);});" = false := by kernel_rfl

theorem changed : accepted "function wrapped(){return {valueOf(){throw new Test262Error();}}}assert.throws(Test262Error,function(){'qxx'.replaceAll('x',wrapped);});" = false := by kernel_rfl

theorem ignored : accepted "function stop(){throw new Test262Error();}assert.throws(Test262Error,function(){'qxx'.replaceAll('x',stop);});stop();" = false := by kernel_rfl

theorem args : accepted "function stop(){throw new Test262Error();}assert.throws(Test262Error,function(){'qxx'.replaceAll('x',stop,stop);});" = false := by kernel_rfl

theorem other : accepted "function stop(){throw new Test262Error();}assert.throws(Test262Error,function(){'qxx'.split('x',stop);});" = false := by kernel_rfl

theorem harness : accepted "function stop(){throw new Error();}assert.throws(Test262Error,function(){'qxx'.replaceAll('x',stop);});" = false := by kernel_rfl

theorem asynchronous : accepted "async function token(){return {toString(){return Symbol();}};}assert.throws(TypeError,function(){'qxx'.replaceAll('x',token);});" = false := by kernel_rfl

theorem accessor : accepted "function token(){return {get toString(){return Symbol();}};}assert.throws(TypeError,function(){'qxx'.replaceAll('x',token);});" = false := by kernel_rfl

theorem nocall : accepted "function dollars(){return '$&';}" = false := by kernel_rfl

end JsProof.Test262.StringCallback.Boundary

#print axioms JsProof.Test262.StringCallback.Boundary.unknown
#print axioms JsProof.Test262.StringCallback.Boundary.collision
#print axioms JsProof.Test262.StringCallback.Boundary.duplicate
#print axioms JsProof.Test262.StringCallback.Boundary.newline
#print axioms JsProof.Test262.StringCallback.Boundary.shadow
#print axioms JsProof.Test262.StringCallback.Boundary.changed
#print axioms JsProof.Test262.StringCallback.Boundary.ignored
#print axioms JsProof.Test262.StringCallback.Boundary.args
#print axioms JsProof.Test262.StringCallback.Boundary.other
#print axioms JsProof.Test262.StringCallback.Boundary.harness
#print axioms JsProof.Test262.StringCallback.Boundary.asynchronous
#print axioms JsProof.Test262.StringCallback.Boundary.accessor
#print axioms JsProof.Test262.StringCallback.Boundary.nocall
