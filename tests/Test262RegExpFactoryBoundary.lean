import Test262RegExpFactory
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpFactory.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_newline : accepted "function factory(){ return\n/x/; }\nassert.notSameValue(factory(),factory());\nvar out=[];\nfor(var k=0;k<3;++k){out[k]=/a/g;}\nassert.notSameValue(out[1],out[2]);" = false := by kernel_rfl

theorem excluded_comment : accepted "function factory(){ return /*\r*/ /x/; }\nassert.notSameValue(factory(),factory());\nvar out=[];\nfor(var k=0;k<3;++k){out[k]=/a/g;}\nassert.notSameValue(out[1],out[2]);" = false := by kernel_rfl

theorem excluded_parameter : accepted "function factory(k){ return /x/; }\nassert.notSameValue(factory(),factory());\nvar out=[];\nfor(var k=0;k<3;++k){out[k]=/a/g;}\nassert.notSameValue(out[1],out[2]);" = false := by kernel_rfl

theorem excluded_shadow : accepted "function assert(){ return /x/; }\nassert.notSameValue(assert(),assert());\nvar out=[];\nfor(var k=0;k<3;++k){out[k]=/a/g;}\nassert.notSameValue(out[1],out[2]);" = false := by kernel_rfl

theorem excluded_alias : accepted "function factory(){ return /x/; }\nassert.notSameValue(factory(),factory());\nvar factory=[];\nfor(var k=0;k<3;++k){factory[k]=/a/g;}\nassert.notSameValue(factory[1],factory[2]);" = false := by kernel_rfl

theorem excluded_other_ref : accepted "function factory(){ return /x/; }\nassert.notSameValue(factory(),factory());\nvar out=[];\nfor(var k=0;k<3;++k){out[j]=/a/g;}\nassert.notSameValue(out[1],out[2]);" = false := by kernel_rfl

theorem excluded_wrong_name : accepted "function factory(){ return /x/; }\nassert.notSameValue(factory(),other());\nvar out=[];\nfor(var k=0;k<3;++k){out[k]=/a/g;}\nassert.notSameValue(out[1],out[2]);" = false := by kernel_rfl

theorem excluded_constructor : accepted "function factory(){ return /x/; }\nassert.notSameValue(factory(),factory());\nvar out=[];\nfor(var k=0;k<3;++k){out[k]=new RegExp(\"a\",\"g\");}\nassert.notSameValue(out[1],out[2]);" = false := by kernel_rfl

theorem excluded_postfix : accepted "function factory(){ return /x/; }\nassert.notSameValue(factory(),factory());\nvar out=[];\nfor(var k=0;k<3;k++){out[k]=/a/g;}\nassert.notSameValue(out[1],out[2]);" = false := by kernel_rfl

theorem excluded_suffix : accepted "function factory(){ return /x/; }\nassert.notSameValue(factory(),factory());\nvar out=[];\nfor(var k=0;k<3;++k){out[k]=/a/g;}\nassert.notSameValue(out[1],out[2]);\nout[2]=out[0];" = false := by kernel_rfl

end JsProof.Test262.RegExpFactory.Boundary

#print axioms JsProof.Test262.RegExpFactory.Boundary.excluded_newline
#print axioms JsProof.Test262.RegExpFactory.Boundary.excluded_comment
#print axioms JsProof.Test262.RegExpFactory.Boundary.excluded_parameter
#print axioms JsProof.Test262.RegExpFactory.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpFactory.Boundary.excluded_alias
#print axioms JsProof.Test262.RegExpFactory.Boundary.excluded_other_ref
#print axioms JsProof.Test262.RegExpFactory.Boundary.excluded_wrong_name
#print axioms JsProof.Test262.RegExpFactory.Boundary.excluded_constructor
#print axioms JsProof.Test262.RegExpFactory.Boundary.excluded_postfix
#print axioms JsProof.Test262.RegExpFactory.Boundary.excluded_suffix
