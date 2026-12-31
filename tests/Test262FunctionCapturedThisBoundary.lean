import Test262FunctionCapturedThis
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionCapturedThis.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := FunctionCapturedThis.lexAll s | return false
  return (FunctionCapturedThis.parse ts).isSome

theorem excluded_restricted : admitted r#"function strictThis(){'use strict';return this;}
function flat(f){function h(){return/*
*/f();}return h;}
assert.sameValue(flat(strictThis)(),undefined);
function upvar(g){function h(){return g();}return h();}
assert.sameValue(upvar(strictThis),undefined);
var obj={f:strictThis};with(obj){function g(){return f();}assert.sameValue(g(),obj);}"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"function strictThis(){'use strict';return this;}
function flat(f){function h(f){return f();}return h;}
assert.sameValue(flat(strictThis)(),undefined);
function upvar(g){function h(){return g();}return h();}
assert.sameValue(upvar(strictThis),undefined);
var obj={f:strictThis};with(obj){function g(){return f();}assert.sameValue(g(),obj);}"# = false := by kernel_rfl
theorem excluded_callee : admitted r#"function strictThis(){'use strict';return this;}
function flat(f){function h(){return g();}return h;}
assert.sameValue(flat(strictThis)(),undefined);
function upvar(g){function h(){return g();}return h();}
assert.sameValue(upvar(strictThis),undefined);
var obj={f:strictThis};with(obj){function g(){return f();}assert.sameValue(g(),obj);}"# = false := by kernel_rfl
theorem excluded_binding : admitted r#"function strictThis(){'use strict';return this;}
function flat(h){function h(){return f();}return h;}
assert.sameValue(flat(strictThis)(),undefined);
function upvar(g){function h(){return g();}return h();}
assert.sameValue(upvar(strictThis),undefined);
var obj={f:strictThis};with(obj){function g(){return f();}assert.sameValue(g(),obj);}"# = false := by kernel_rfl
theorem excluded_owner : admitted r#"function strictThis(){'use strict';return this;}
function flat(f){function h(){return f();}return h;}
assert.sameValue(flat(strictThis)(),undefined);
function upvar(g){function h(){return g();}return h();}
assert.sameValue(upvar(strictThis),undefined);
var obj={f:strictThis};with({}){function g(){return f();}assert.sameValue(g(),obj);}"# = false := by kernel_rfl
theorem excluded_missing : admitted r#"function strictThis(){'use strict';return this;}
function flat(f){function h(){return f();}return h;}
assert.sameValue(flat(strictThis)(),undefined);
function upvar(g){function h(){return g();}return h();}
assert.sameValue(upvar(strictThis),undefined);
var obj={h:strictThis};with(obj){function g(){return f();}assert.sameValue(g(),obj);}"# = false := by kernel_rfl
theorem excluded_indirect : admitted r#"function strictThis(){'use strict';return this;}
function flat(f){function h(){return (0,f)();}return h;}
assert.sameValue(flat(strictThis)(),undefined);
function upvar(g){function h(){return g();}return h();}
assert.sameValue(upvar(strictThis),undefined);
var obj={f:strictThis};with(obj){function g(){return f();}assert.sameValue(g(),obj);}"# = false := by kernel_rfl
theorem excluded_early : admitted r#"function strictThis(){'use strict';return this;}
function flat(f){function h(){return f();}return h;}
assert.sameValue(flat(strictThis)(),obj);
function upvar(g){function h(){return g();}return h();}
assert.sameValue(upvar(strictThis),undefined);
var obj={f:strictThis};with(obj){function g(){return f();}assert.sameValue(g(),obj);}"# = false := by kernel_rfl
theorem excluded_unhandled : admitted r#"function strictThis(){'use strict';return this;}
function flat(f){function h(){return f();}return h;}
assert.sameValue(flat(strictThis),undefined);
function upvar(g){function h(){return g();}return h();}
assert.sameValue(upvar(strictThis),undefined);
var obj={f:strictThis};with(obj){function g(){return f();}assert.sameValue(g(),obj);}"# = false := by kernel_rfl
theorem excluded_implicit : admitted r#"function strictThis(){'use strict';return
this;}
function flat(f){function h(){return f();}return h;}
assert.sameValue(flat(strictThis)(),undefined);
function upvar(g){function h(){return g();}return h();}
assert.sameValue(upvar(strictThis),undefined);
var obj={f:strictThis};with(obj){function g(){return f();}assert.sameValue(g(),obj);}"# = false := by kernel_rfl
theorem excluded_setter : admitted r#"function strictThis(){'use strict';return this;}
function flat(f){function h(){return f();}return h;}
assert.sameValue(flat(strictThis)(),undefined);
function upvar(g){function h(){return g();}return h();}
assert.sameValue(upvar(strictThis),undefined);
var obj={get f(){return strictThis;}};with(obj){function g(){return f();}assert.sameValue(g(),obj);}"# = false := by kernel_rfl
theorem excluded_spoof : admitted r#"function strictThis(){'use strict';return this;}
function flat(f){function h(){return f();}return h;}
assert.sameValue(flat(strictThis)(),undefined);
function upvar(g){function h(){return g();}return h();}
assert.sameValue(upvar(strictThis),undefined);
var obj={f:strictThis};with(obj){function g(){return f();}assert.sameValue(g(),obj);}0;"# = false := by kernel_rfl

#print axioms JsProof.Test262.FunctionCapturedThis.Boundary.excluded_restricted
#print axioms JsProof.Test262.FunctionCapturedThis.Boundary.excluded_shadow
#print axioms JsProof.Test262.FunctionCapturedThis.Boundary.excluded_callee
#print axioms JsProof.Test262.FunctionCapturedThis.Boundary.excluded_binding
#print axioms JsProof.Test262.FunctionCapturedThis.Boundary.excluded_owner
#print axioms JsProof.Test262.FunctionCapturedThis.Boundary.excluded_missing
#print axioms JsProof.Test262.FunctionCapturedThis.Boundary.excluded_indirect
#print axioms JsProof.Test262.FunctionCapturedThis.Boundary.excluded_early
#print axioms JsProof.Test262.FunctionCapturedThis.Boundary.excluded_unhandled
#print axioms JsProof.Test262.FunctionCapturedThis.Boundary.excluded_implicit
#print axioms JsProof.Test262.FunctionCapturedThis.Boundary.excluded_setter
#print axioms JsProof.Test262.FunctionCapturedThis.Boundary.excluded_spoof

end JsProof.Test262.FunctionCapturedThis.Boundary
