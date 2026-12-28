import Test262RegExpDetached
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpDetached.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_alias : accepted "[\"source\"].forEach(function(label) {\nObject.defineProperty(this,label,{get:function(){throw new Test262Error(label+\" invoked\");},});\n},this);\nvar source = RegExp.prototype.toString;\nassert.throws(TypeError,function(){source();});" = false := by kernel_rfl

theorem excluded_parameter : accepted "[\"flags\",\"source\"].forEach(function(Object) {\nObject.defineProperty(this,Object,{get:function(){throw new Test262Error(Object+\" invoked\");},});\n},this);\nvar toString = RegExp.prototype.toString;\nassert.throws(TypeError,function(){toString();});" = false := by kernel_rfl

theorem excluded_global : accepted "[\"flags\",\"source\"].forEach(function(label) {\nObject.defineProperty(this,label,{get:function(){throw new Test262Error(label+\" invoked\");},});\n},this);\nvar Object = RegExp.prototype.toString;\nassert.throws(TypeError,function(){toString();});" = false := by kernel_rfl

theorem excluded_duplicate : accepted "[\"flags\",\"flags\"].forEach(function(label) {\nObject.defineProperty(this,label,{get:function(){throw new Test262Error(label+\" invoked\");},});\n},this);\nvar copy = RegExp.prototype.toString;\nassert.throws(TypeError,function(){copy();});" = false := by kernel_rfl

theorem excluded_other : accepted "[\"name\"].forEach(function(label) {\nObject.defineProperty(this,label,{get:function(){throw new Test262Error(label+\" invoked\");},});\n},this);\nvar copy = RegExp.prototype.toString;\nassert.throws(TypeError,function(){copy();});" = false := by kernel_rfl

theorem excluded_owner : accepted "[\"flags\",\"source\"].forEach(function(label) {\nObject.defineProperty(RegExp,label,{get:function(){throw new Test262Error(label+\" invoked\");},});\n},this);\nvar toString = RegExp.prototype.toString;\nassert.throws(TypeError,function(){toString();});" = false := by kernel_rfl

theorem excluded_binding : accepted "[\"flags\",\"source\"].forEach(function(label) {\nObject.defineProperty(this,label,{get:function(){throw new Test262Error(label+\" invoked\");},});\n},null);\nvar toString = RegExp.prototype.toString;\nassert.throws(TypeError,function(){toString();});" = false := by kernel_rfl

theorem excluded_receiver : accepted "[\"source\"].forEach(function(label) {\nObject.defineProperty(this,label,{get:function(){throw new Test262Error(label+\" invoked\");},});\n},this);\nvar copy = RegExp.prototype.toString;\nassert.throws(TypeError,function(){copy.call(this);});" = false := by kernel_rfl

theorem excluded_line : accepted "[\"flags\",\"source\"].forEach(function(label) {\nObject.defineProperty(this,label,{get:function(){throw\nnew Test262Error(label+\" invoked\");},});\n},this);\nvar toString = RegExp.prototype.toString;\nassert.throws(TypeError,function(){toString();});" = false := by kernel_rfl

theorem excluded_partial : accepted "[\"flags\",\"source\"].forEach(function(label) {\nObject.defineProperty(this,label,{get:function(){throw new Test262Error(label+\" invoked\");},});\n},this);\nvar toString = RegExp.prototype.toString;\nassert.throws(TypeError,function(){toString();});\nnew Error();" = false := by kernel_rfl

end JsProof.Test262.RegExpDetached.Boundary

#print axioms JsProof.Test262.RegExpDetached.Boundary.excluded_alias
#print axioms JsProof.Test262.RegExpDetached.Boundary.excluded_parameter
#print axioms JsProof.Test262.RegExpDetached.Boundary.excluded_global
#print axioms JsProof.Test262.RegExpDetached.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpDetached.Boundary.excluded_other
#print axioms JsProof.Test262.RegExpDetached.Boundary.excluded_owner
#print axioms JsProof.Test262.RegExpDetached.Boundary.excluded_binding
#print axioms JsProof.Test262.RegExpDetached.Boundary.excluded_receiver
#print axioms JsProof.Test262.RegExpDetached.Boundary.excluded_line
#print axioms JsProof.Test262.RegExpDetached.Boundary.excluded_partial
