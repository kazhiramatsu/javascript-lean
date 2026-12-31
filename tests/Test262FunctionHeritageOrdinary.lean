import Test262FunctionHeritage
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionHeritage.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionHeritage.lexAll s | none
  let c ← FunctionHeritage.parse ts
  return FunctionHeritage.check c

theorem fresh_base : checked r#"var BUGNUMBER=12;var summary="family";var actual;var expect;var Y={widget:{}};Y.widget.DataSource=function(){};Y.widget.DS_JSArray=function(A){this.data=A;};var J=new Y.widget.DS_JSArray([]);actual=J instanceof Y.widget.DataSource;expect=false;assert.sameValue(expect,actual,summary);"# = some true := by kernel_rfl
theorem linked_base : checked r#"var BUGNUMBER=12;var summary="family";var actual;var expect;var Y={widget:{}};Y.widget.DataSource=function(){};Y.widget.DS_JSArray=function(A){this.data=A;};Y.widget.DS_JSArray.prototype=new Y.widget.DataSource();var J=new Y.widget.DS_JSArray([]);actual=J instanceof Y.widget.DataSource;expect=true;assert.sameValue(expect,actual,summary);"# = some true := by kernel_rfl
theorem fresh_child : checked r#"var BUGNUMBER=12;var summary="family";var actual;var expect;var Y={widget:{}};Y.widget.DataSource=function(){};Y.widget.DS_JSArray=function(A){this.data=A;};var J=new Y.widget.DS_JSArray([]);actual=J instanceof Y.widget.DS_JSArray;expect=true;assert.sameValue(expect,actual,summary);"# = some true := by kernel_rfl
theorem linked_child : checked r#"var BUGNUMBER=12;var summary="family";var actual;var expect;var Y={widget:{}};Y.widget.DataSource=function(){};Y.widget.DS_JSArray=function(A){this.data=A;};Y.widget.DS_JSArray.prototype=new Y.widget.DataSource();var J=new Y.widget.DS_JSArray([]);actual=J instanceof Y.widget.DS_JSArray;expect=true;assert.sameValue(expect,actual,summary);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.FunctionHeritage.Ordinary.fresh_base
#print axioms JsProof.Test262.FunctionHeritage.Ordinary.linked_base
#print axioms JsProof.Test262.FunctionHeritage.Ordinary.fresh_child
#print axioms JsProof.Test262.FunctionHeritage.Ordinary.linked_child

end JsProof.Test262.FunctionHeritage.Ordinary
