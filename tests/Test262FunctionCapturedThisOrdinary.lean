import Test262FunctionCapturedThis
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionCapturedThis.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionCapturedThis.lexAll s | none
  let c ← FunctionCapturedThis.parse ts
  return FunctionCapturedThis.check c

theorem saved_cells : checked r#"function strictThis(){'use strict';return this;}
function flat(f){function h(){return f();}return h;}
assert.sameValue(flat(strictThis)(),undefined);
function upvar(g){function h(){return g();}return h();}
assert.sameValue(upvar(strictThis),undefined);
var obj={f:strictThis};with(obj){function g(){return f();}assert.sameValue(g(),obj);}"# = some true := by kernel_rfl
theorem sloppy_both : checked r#"function strictThis(){return this;}
function flat(f){function h(){return f();}return h();}
assert.sameValue(flat(strictThis),globalThis);
function upvar(g){function h(){return g();}return h();}
assert.sameValue(upvar(strictThis),globalThis);
var obj={f:strictThis};with(obj){function g(){return f();}assert.sameValue(g(),obj);}"# = some true := by kernel_rfl
theorem reverse_transfer : checked r#"function strictThis(){'use strict';return this;}
function flat(g){function h(){return g();}return h();}
assert.sameValue(flat(strictThis),undefined);
function upvar(f){function h(){return f();}return h;}
assert.sameValue(upvar(strictThis)(),undefined);
var obj={f:strictThis};with(obj){function g(){return f();}assert.sameValue(g(),obj);}"# = some true := by kernel_rfl
theorem double_escape : checked r#"function strictThis(){'use strict';return this;}
function flat(f){function h(){return f();}return h;}
assert.sameValue(flat(strictThis)(),undefined);
function upvar(g){function h(){return g();}return h;}
assert.sameValue(upvar(strictThis)(),undefined);
var obj={f:strictThis};with(obj){function g(){return f();}assert.sameValue(g(),obj);}"# = some true := by kernel_rfl
theorem sloppy_escapes : checked r#"function strictThis(){return this;}
function flat(f){function h(){return f();}return h;}
assert.sameValue(flat(strictThis)(),globalThis);
function upvar(f){function h(){return f();}return h;}
assert.sameValue(upvar(strictThis)(),globalThis);
var obj={f:strictThis};with(obj){function g(){return f();}assert.sameValue(g(),obj);}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.FunctionCapturedThis.Ordinary.saved_cells
#print axioms JsProof.Test262.FunctionCapturedThis.Ordinary.sloppy_both
#print axioms JsProof.Test262.FunctionCapturedThis.Ordinary.reverse_transfer
#print axioms JsProof.Test262.FunctionCapturedThis.Ordinary.double_escape
#print axioms JsProof.Test262.FunctionCapturedThis.Ordinary.sloppy_escapes

end JsProof.Test262.FunctionCapturedThis.Ordinary
