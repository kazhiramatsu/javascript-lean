import Test262FunctionHeritage
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionHeritage.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionHeritage.lexAll s | none
  let c ← FunctionHeritage.parse ts
  return FunctionHeritage.check c

theorem fresh_base_wrong : checked r#"var BUGNUMBER=12;var summary="family";var actual;var expect;var Y={widget:{}};Y.widget.DataSource=function(){};Y.widget.DS_JSArray=function(A){this.data=A;};var J=new Y.widget.DS_JSArray([]);actual=J instanceof Y.widget.DataSource;expect=true;assert.sameValue(expect,actual,summary);"# = some false := by kernel_rfl
theorem linked_base_wrong : checked r#"var BUGNUMBER=12;var summary="family";var actual;var expect;var Y={widget:{}};Y.widget.DataSource=function(){};Y.widget.DS_JSArray=function(A){this.data=A;};Y.widget.DS_JSArray.prototype=new Y.widget.DataSource();var J=new Y.widget.DS_JSArray([]);actual=J instanceof Y.widget.DataSource;expect=false;assert.sameValue(expect,actual,summary);"# = some false := by kernel_rfl
theorem fresh_child_wrong : checked r#"var BUGNUMBER=12;var summary="family";var actual;var expect;var Y={widget:{}};Y.widget.DataSource=function(){};Y.widget.DS_JSArray=function(A){this.data=A;};var J=new Y.widget.DS_JSArray([]);actual=J instanceof Y.widget.DS_JSArray;expect=false;assert.sameValue(expect,actual,summary);"# = some false := by kernel_rfl
theorem linked_child_wrong : checked r#"var BUGNUMBER=12;var summary="family";var actual;var expect;var Y={widget:{}};Y.widget.DataSource=function(){};Y.widget.DS_JSArray=function(A){this.data=A;};Y.widget.DS_JSArray.prototype=new Y.widget.DataSource();var J=new Y.widget.DS_JSArray([]);actual=J instanceof Y.widget.DS_JSArray;expect=false;assert.sameValue(expect,actual,summary);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.FunctionHeritage.Wrong.fresh_base_wrong
#print axioms JsProof.Test262.FunctionHeritage.Wrong.linked_base_wrong
#print axioms JsProof.Test262.FunctionHeritage.Wrong.fresh_child_wrong
#print axioms JsProof.Test262.FunctionHeritage.Wrong.linked_child_wrong

end JsProof.Test262.FunctionHeritage.Wrong
