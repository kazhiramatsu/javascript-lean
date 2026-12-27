import Test262StringRegExp
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringRegExp.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem regex_flags : accepted "const q=/./g;assert.throws(TypeError,()=>{\"abc\".includes(q);});" = false := by kernel_rfl

theorem other_body : accepted "const q=/x/;assert.throws(TypeError,()=>{\"abc\".includes(q);});" = false := by kernel_rfl

theorem wrong_key : accepted "const q=/./;Object.defineProperty(q,Symbol.matchAll,{get:function(){throw new Test262Error(\"called\");}});assert.throws(Test262Error,()=>{\"abc\".startsWith(q);});" = false := by kernel_rfl

theorem wrong_target : accepted "const q=/./;Object.defineProperty(x,Symbol.match,{get:function(){throw new Test262Error(\"called\");}});assert.throws(Test262Error,()=>{\"abc\".startsWith(q);});" = false := by kernel_rfl

theorem wrong_argument : accepted "const q=/./;Object.defineProperty(q,Symbol.match,{get:function(){throw new Test262Error(\"called\");}});assert.throws(Test262Error,()=>{\"abc\".startsWith(x);});" = false := by kernel_rfl

theorem alias : accepted "const String=/./;assert.throws(TypeError,()=>{\"abc\".startsWith(String);});" = false := by kernel_rfl

theorem unobserved : accepted "const q=/./;assert.throws(TypeError,()=>{\"abc\".startsWith(q);});var x={};" = false := by kernel_rfl

theorem unsafe_method : accepted "const q=/./;assert.throws(TypeError,()=>{\"abc\".lastIndexOf(q);});" = false := by kernel_rfl

theorem broken_throw : accepted "const q={};Object.defineProperty(q,Symbol.match,{get:function(){throw/*\n*/new Test262Error(\"called\");}});assert.throws(Test262Error,()=>{\"abc\".includes(q);});" = false := by kernel_rfl

theorem unsupported_get : accepted "const q={};Object.defineProperty(q,Symbol.match,{get:function(){return true;}});assert.throws(TypeError,()=>{\"abc\".includes(q);});" = false := by kernel_rfl

theorem regexp_string : accepted "const q='/./';assert.throws(TypeError,()=>{\"abc\".includes(q);});" = false := by kernel_rfl

theorem unclosed : accepted "const q=/.;assert.throws(TypeError,()=>{\"abc\".includes(q);});" = false := by kernel_rfl

end JsProof.Test262.StringRegExp.Boundary

#print axioms JsProof.Test262.StringRegExp.Boundary.regex_flags
#print axioms JsProof.Test262.StringRegExp.Boundary.other_body
#print axioms JsProof.Test262.StringRegExp.Boundary.wrong_key
#print axioms JsProof.Test262.StringRegExp.Boundary.wrong_target
#print axioms JsProof.Test262.StringRegExp.Boundary.wrong_argument
#print axioms JsProof.Test262.StringRegExp.Boundary.alias
#print axioms JsProof.Test262.StringRegExp.Boundary.unobserved
#print axioms JsProof.Test262.StringRegExp.Boundary.unsafe_method
#print axioms JsProof.Test262.StringRegExp.Boundary.broken_throw
#print axioms JsProof.Test262.StringRegExp.Boundary.unsupported_get
#print axioms JsProof.Test262.StringRegExp.Boundary.regexp_string
#print axioms JsProof.Test262.StringRegExp.Boundary.unclosed
