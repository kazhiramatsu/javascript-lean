import Test262FunctionCapturedThis
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionCapturedThis.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionCapturedThis.lexAll s | none
  let c ← FunctionCapturedThis.parse ts
  return FunctionCapturedThis.check c

theorem wrong_flat : checked r#"function strictThis(){'use strict';return this;}
function flat(f){function h(){return f();}return h;}
assert.sameValue(flat(strictThis)(),globalThis);
function upvar(g){function h(){return g();}return h();}
assert.sameValue(upvar(strictThis),undefined);
var obj={f:strictThis};with(obj){function g(){return f();}assert.sameValue(g(),obj);}"# = some false := by kernel_rfl
theorem wrong_upvar : checked r#"function strictThis(){return this;}
function flat(f){function h(){return f();}return h();}
assert.sameValue(flat(strictThis),globalThis);
function upvar(g){function h(){return g();}return h();}
assert.sameValue(upvar(strictThis),undefined);
var obj={f:strictThis};with(obj){function g(){return f();}assert.sameValue(g(),obj);}"# = some false := by kernel_rfl
theorem wrong_obj : checked r#"function strictThis(){'use strict';return this;}
function flat(f){function h(){return f();}return h;}
assert.sameValue(flat(strictThis)(),undefined);
function upvar(g){function h(){return g();}return h();}
assert.sameValue(upvar(strictThis),undefined);
var obj={f:strictThis};with(obj){function g(){return f();}assert.sameValue(g(),undefined);}"# = some false := by kernel_rfl
theorem wrong_global : checked r#"function strictThis(){return this;}
function flat(f){function h(){return f();}return h();}
assert.sameValue(flat(strictThis),globalThis);
function upvar(g){function h(){return g();}return h();}
assert.sameValue(upvar(strictThis),globalThis);
var obj={f:strictThis};with(obj){function g(){return f();}assert.sameValue(g(),globalThis);}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.FunctionCapturedThis.Wrong.wrong_flat
#print axioms JsProof.Test262.FunctionCapturedThis.Wrong.wrong_upvar
#print axioms JsProof.Test262.FunctionCapturedThis.Wrong.wrong_obj
#print axioms JsProof.Test262.FunctionCapturedThis.Wrong.wrong_global

end JsProof.Test262.FunctionCapturedThis.Wrong
