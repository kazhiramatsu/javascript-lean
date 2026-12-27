import Test262EvalErrors
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalErrors.Controls

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← parseProgram ts
  return check m helper p

theorem called_strict : checked .strict false r#"assert.throws(SyntaxError,function(){eval("function child(a,a){}");});"# = some true := by kernel_rfl

theorem called_sloppy : checked .sloppy false r#"assert.throws(SyntaxError,function(){eval("function child(a,a){}");});"# = some false := by kernel_rfl

theorem ordinary_names : checked .both false r#"assert.throws(SyntaxError,function(){eval("function child(a,b){}");});"# = some false := by kernel_rfl

theorem callback_strict : checked .both false r#"assert.throws(SyntaxError,function(){'use strict';eval("function child(a,a){}");});"# = some true := by kernel_rfl

theorem outer_strict : checked .both false r#"'use strict';assert.throws(SyntaxError,function(){eval("function child(a,a){}");});"# = some true := by kernel_rfl

theorem eval_strict : checked .both false r#"assert.throws(SyntaxError,function(){eval("'use strict';function child(a,a){}");});"# = some true := by kernel_rfl

theorem body_strict : checked .both false r#"assert.throws(SyntaxError,function(){eval("function child(a,a){'use strict';}");});"# = some true := by kernel_rfl

theorem escaped_binding : checked .strict false r#"assert.throws(SyntaxError,function(){eval("var \\u0065val;");});"# = some true := by kernel_rfl

theorem escaped_safe : checked .both false r#"assert.throws(SyntaxError,function(){eval("var \\u0065v;");});"# = some false := by kernel_rfl

theorem binding_sloppy : checked .sloppy false r#"assert.throws(SyntaxError,function(){eval("var arguments;");});"# = some false := by kernel_rfl

theorem binding_strict : checked .strict false r#"assert.throws(SyntaxError,function(){eval("var arguments;");});"# = some true := by kernel_rfl

theorem callback_word : checked .both false r#"assert.throws(SyntaxError,function(){'use strict';eval("var public=1;");});"# = some true := by kernel_rfl

theorem sloppy_word : checked .sloppy false r#"assert.throws(SyntaxError,function(){eval("var public=1;");});"# = some false := by kernel_rfl

theorem catch_strict : checked .strict false r#"assert.throws(SyntaxError,function(){eval("try {} catch(eval) {}");});"# = some true := by kernel_rfl

theorem catch_sloppy : checked .sloppy false r#"assert.throws(SyntaxError,function(){eval("try {} catch(eval) {}");});"# = some false := by kernel_rfl

theorem eval_target : checked .strict false r#"assert.throws(SyntaxError,function(){eval("(function () { eval = 5; })()");});"# = some true := by kernel_rfl

theorem target_sloppy : checked .sloppy false r#"assert.throws(SyntaxError,function(){eval("(function () { eval = 5; })()");});"# = some false := by kernel_rfl

theorem following_call : checked .both false r#"assert.throws(SyntaxError,function(){eval("'use strict';function child(a,a){}");unreachable();});"# = some true := by kernel_rfl

theorem with_strict : checked .strict false r#"assert.throws(SyntaxError,function(){eval("var box={};with(box){}");});"# = some true := by kernel_rfl

theorem with_sloppy : checked .sloppy false r#"assert.throws(SyntaxError,function(){eval("var box={};with(box){}");});"# = some false := by kernel_rfl

theorem nonsimple_strict : checked .both false r#"assert.throws(SyntaxError,function(){eval("var fn=function(a=0){'use strict';};");});"# = some true := by kernel_rfl

theorem nonsimple_sloppy : checked .sloppy false r#"assert.throws(SyntaxError,function(){eval("var fn=function(a=0){};");});"# = some false := by kernel_rfl

theorem default_duplicate : checked .both false r#"assert.throws(SyntaxError,function(){eval("var fn=function(a=0,a){};");});"# = some true := by kernel_rfl

theorem no_duplicate : checked .both false r#"assert.throws(SyntaxError,function(){eval("var fn=function(a=0,b){};");});"# = some false := by kernel_rfl

theorem indirect : checked .strict false r#"assert.throws(SyntaxError,function(){(0,eval)("function child(a,a){}");});"# = none := by kernel_rfl

theorem alias : checked .strict false r#"assert.throws(SyntaxError,function(){run("function child(a,a){}");});"# = none := by kernel_rfl

theorem target_after : checked .both false r#"assert.throws(SyntaxError,function(){eval("'use strict';function child(a,a){}");eval=3;});"# = none := by kernel_rfl

theorem fake_directive : checked .sloppy false r#"assert.throws(SyntaxError,function(){'use\x20strict';eval("function child(a,a){}");});"# = none := by kernel_rfl

-- The following inputs are outside the reader. Node can report an error
-- for other reasons, so they are refusal tests only.
private def unsupported (s : String) := checked .strict false s

theorem unsupported_input : unsupported r#"assert.throws(SyntaxError,function(){eval("var arguments; x.y;");});"# = some false := by kernel_rfl

theorem unterminated : unsupported r#"assert.throws(SyntaxError,function(){eval("function f(a,a){");});"# = some false := by kernel_rfl

theorem no_second_pass : checked .sloppy false r#"assert.throws(ReferenceError,function(){eval("var x=1;");});"# = none := by kernel_rfl

end JsProof.Test262.EvalErrors.Controls

#print axioms JsProof.Test262.EvalErrors.Controls.called_strict
#print axioms JsProof.Test262.EvalErrors.Controls.called_sloppy
#print axioms JsProof.Test262.EvalErrors.Controls.ordinary_names
#print axioms JsProof.Test262.EvalErrors.Controls.callback_strict
#print axioms JsProof.Test262.EvalErrors.Controls.outer_strict
#print axioms JsProof.Test262.EvalErrors.Controls.eval_strict
#print axioms JsProof.Test262.EvalErrors.Controls.body_strict
#print axioms JsProof.Test262.EvalErrors.Controls.escaped_binding
#print axioms JsProof.Test262.EvalErrors.Controls.escaped_safe
#print axioms JsProof.Test262.EvalErrors.Controls.binding_sloppy
#print axioms JsProof.Test262.EvalErrors.Controls.binding_strict
#print axioms JsProof.Test262.EvalErrors.Controls.callback_word
#print axioms JsProof.Test262.EvalErrors.Controls.sloppy_word
#print axioms JsProof.Test262.EvalErrors.Controls.catch_strict
#print axioms JsProof.Test262.EvalErrors.Controls.catch_sloppy
#print axioms JsProof.Test262.EvalErrors.Controls.eval_target
#print axioms JsProof.Test262.EvalErrors.Controls.target_sloppy
#print axioms JsProof.Test262.EvalErrors.Controls.following_call
#print axioms JsProof.Test262.EvalErrors.Controls.with_strict
#print axioms JsProof.Test262.EvalErrors.Controls.with_sloppy
#print axioms JsProof.Test262.EvalErrors.Controls.nonsimple_strict
#print axioms JsProof.Test262.EvalErrors.Controls.nonsimple_sloppy
#print axioms JsProof.Test262.EvalErrors.Controls.default_duplicate
#print axioms JsProof.Test262.EvalErrors.Controls.no_duplicate
#print axioms JsProof.Test262.EvalErrors.Controls.indirect
#print axioms JsProof.Test262.EvalErrors.Controls.alias
#print axioms JsProof.Test262.EvalErrors.Controls.target_after
#print axioms JsProof.Test262.EvalErrors.Controls.fake_directive
#print axioms JsProof.Test262.EvalErrors.Controls.unsupported_input
#print axioms JsProof.Test262.EvalErrors.Controls.unterminated
#print axioms JsProof.Test262.EvalErrors.Controls.no_second_pass
