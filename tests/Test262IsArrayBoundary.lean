import Test262IsArray
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IsArrayScripts.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem shadow : accepted r#"var Array=[];"# = false := by kernel_rfl

theorem replace_method : accepted r#"Array.isArray=function(){};"# = false := by kernel_rfl

theorem replace_alias : accepted r#"var f=function(){};"# = false := by kernel_rfl

theorem wrong_brand : accepted r#"assert.sameValue(Array.isArray([]),1);"# = false := by kernel_rfl

theorem wrong_exception : accepted r#"assert.throws(RangeError,function(){Array.isArray([]);});"# = false := by kernel_rfl

theorem extra_callback : accepted r#"assert.throws(TypeError,function(){Array.isArray([]);throw new TypeError();});"# = false := by kernel_rfl

theorem wrong_argument_capture : accepted r#"var arg;(function fun(){arg=[];}(1,2));"# = false := by kernel_rfl

theorem custom_constructor : accepted r#"var Con=Array;"# = false := by kernel_rfl

theorem wrong_proxy_method : accepted r#"var source=new Proxy([],{foo:function(){throw new Test262Error();}});"# = false := by kernel_rfl

theorem extra_trap_effect : accepted r#"var source=new Proxy([],{get:function(){return 1;}});"# = false := by kernel_rfl

theorem injection : accepted r#"assert.sameValue(Array.isArray([]),true); bad();"# = false := by kernel_rfl

theorem duplicate_key : accepted r#"var proto={0:1,0:2};"# = false := by kernel_rfl

end JsProof.Test262.IsArrayScripts.Boundary

#print axioms JsProof.Test262.IsArrayScripts.Boundary.shadow
#print axioms JsProof.Test262.IsArrayScripts.Boundary.replace_method
#print axioms JsProof.Test262.IsArrayScripts.Boundary.replace_alias
#print axioms JsProof.Test262.IsArrayScripts.Boundary.wrong_brand
#print axioms JsProof.Test262.IsArrayScripts.Boundary.wrong_exception
#print axioms JsProof.Test262.IsArrayScripts.Boundary.extra_callback
#print axioms JsProof.Test262.IsArrayScripts.Boundary.wrong_argument_capture
#print axioms JsProof.Test262.IsArrayScripts.Boundary.custom_constructor
#print axioms JsProof.Test262.IsArrayScripts.Boundary.wrong_proxy_method
#print axioms JsProof.Test262.IsArrayScripts.Boundary.extra_trap_effect
#print axioms JsProof.Test262.IsArrayScripts.Boundary.injection
#print axioms JsProof.Test262.IsArrayScripts.Boundary.duplicate_key
