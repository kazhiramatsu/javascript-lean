import Test262FunctionHeritage
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionHeritage.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := FunctionHeritage.lexAll s | return false
  return (FunctionHeritage.parse ts).isSome

theorem excluded_missing_constructor : admitted r#"var BUGNUMBER=12;var summary="family";var actual;var expect;var Y={widget:{}};Y.widget.DataSource=function(){};Y.widget.DS_JSArray=function(A){this.data=A;};Y.widget.DS_JSArray.prototype=Y.widget.DataSource();var J=new Y.widget.DS_JSArray([]);actual=J instanceof Y.widget.DS_JSArray;expect=true;assert.sameValue(expect,actual,summary);"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"var BUGNUMBER=12;var summary="family";var actual;var expect;var Y={widget:{}};Y.widget.DataSource=function(){};Y.widget.DS_JSArray=function(A){this.data=Y;};Y.widget.DS_JSArray.prototype=new Y.widget.DataSource();var J=new Y.widget.DS_JSArray([]);actual=J instanceof Y.widget.DS_JSArray;expect=true;assert.sameValue(expect,actual,summary);"# = false := by kernel_rfl
theorem excluded_other : admitted r#"var BUGNUMBER=12;var summary="family";var actual;var expect;var Y={widget:{}};Y.widget.DataSource=function(){};Y.widget.DS_JSArray=function(A){this.data=A;};Y.widget.DS_JSArray.prototype=new Y.widget.DataSource();var J=new Y.widget.DataSource([]);actual=J instanceof Y.widget.DS_JSArray;expect=true;assert.sameValue(expect,actual,summary);"# = false := by kernel_rfl
theorem excluded_arg : admitted r#"var BUGNUMBER=12;var summary="family";var actual;var expect;var Y={widget:{}};Y.widget.DataSource=function(){};Y.widget.DS_JSArray=function(A){this.data=A;};Y.widget.DS_JSArray.prototype=new Y.widget.DataSource();var J=new Y.widget.DS_JSArray([1]);actual=J instanceof Y.widget.DS_JSArray;expect=true;assert.sameValue(expect,actual,summary);"# = false := by kernel_rfl
theorem excluded_prototype : admitted r#"var BUGNUMBER=12;var summary="family";var actual;var expect;var Y={widget:{}};Y.widget.DataSource=function(){};Y.widget.DS_JSArray=function(A){this.data=A;};Y.widget.DS_JSArray.__proto__=new Y.widget.DataSource();var J=new Y.widget.DS_JSArray([]);actual=J instanceof Y.widget.DS_JSArray;expect=true;assert.sameValue(expect,actual,summary);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var BUGNUMBER=12;var summary="family";var actual;var expect;var Y={widget:{}};Y.widget.DataSource=function(){};Y.widget.DS_JSArray=function(Y){this.data=A;};Y.widget.DS_JSArray.prototype=new Y.widget.DataSource();var J=new Y.widget.DS_JSArray([]);actual=J instanceof Y.widget.DS_JSArray;expect=true;assert.sameValue(expect,actual,summary);"# = false := by kernel_rfl
theorem excluded_primitive : admitted r#"var BUGNUMBER=12;var summary="family";var actual;var expect;var Y={widget:{}};Y.widget.DataSource=function(){};Y.widget.DS_JSArray=function(A){this.data=A;};Y.widget.DS_JSArray.prototype=new Y.widget.DataSource();var J=new Y.widget.DS_JSArray([]);actual=true instanceof Y.widget.DS_JSArray;expect=true;assert.sameValue(expect,actual,summary);"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"var BUGNUMBER=12;var summary="family";var actual;var expect;var Y={widget:{}};Y.widget.DataSource=function(){};Y.widget.DS_JSArray=function(A){this.data=A;};Y.widget.DS_JSArray.prototype=new Y.widget.DataSource();var J=new Y.widget.DS_JSArray([]);actual=J instanceof Y.widget.DS_JSArray;expect=true;assert.sameValue(expect,actual,summary);J.data=1;"# = false := by kernel_rfl
theorem excluded_stray : admitted r#"var BUGNUMBER=12;var summary="family";var actual;var expect;var Y={widget:{}};Y.widget.DataSource=function(){};Y.widget.DS_JSArray=function(A){this.data=A;};Y.widget.DS_JSArray.prototype=new Y.widget.DataSource();var J=new Y.widget.DS_JSArray([]);actual=J instanceof Y.widget.DS_JSArray;expect=true;assert.sameValue(expect,J,summary);"# = false := by kernel_rfl

#print axioms JsProof.Test262.FunctionHeritage.Boundary.excluded_missing_constructor
#print axioms JsProof.Test262.FunctionHeritage.Boundary.excluded_alias
#print axioms JsProof.Test262.FunctionHeritage.Boundary.excluded_other
#print axioms JsProof.Test262.FunctionHeritage.Boundary.excluded_arg
#print axioms JsProof.Test262.FunctionHeritage.Boundary.excluded_prototype
#print axioms JsProof.Test262.FunctionHeritage.Boundary.excluded_shadow
#print axioms JsProof.Test262.FunctionHeritage.Boundary.excluded_primitive
#print axioms JsProof.Test262.FunctionHeritage.Boundary.excluded_extra
#print axioms JsProof.Test262.FunctionHeritage.Boundary.excluded_stray

end JsProof.Test262.FunctionHeritage.Boundary
