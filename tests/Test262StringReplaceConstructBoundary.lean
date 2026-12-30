import Test262StringReplaceConstruct
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringReplaceConstruct.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringReplaceConstruct.lexAll s | return false
  return (StringReplaceConstruct.parse ts).isSome

theorem excluded_other_index : admitted r#"if (new String("qundefined").replace(hole, Function("return arguments[2]+42;")) !== "q43") { throw new Test262Error("bad result " + new String("qundefined").replace(hole, Function("return arguments[2]+42;"))); }
var hole;
"# = false := by kernel_rfl
theorem excluded_unlisted : admitted r#"if (new String("qundefined").replace(hole, Function("return arguments[1]+17;")) !== "q43") { throw new Test262Error("bad result " + new String("qundefined").replace(hole, Function("return arguments[1]+17;"))); }
var hole;
"# = false := by kernel_rfl
theorem excluded_other_expression : admitted r#"if (new String("qundefined").replace(hole, Function("return next();")) !== "q43") { throw new Test262Error("bad result " + new String("qundefined").replace(hole, Function("return next();"))); }
var hole;
"# = false := by kernel_rfl
theorem excluded_extra_parameter : admitted r#"if (new String("qundefined").replace(hole, Function("a","return arguments[1]+42;")) !== "q43") { throw new Test262Error("bad result " + new String("qundefined").replace(hole, Function("a","return arguments[1]+42;"))); }
var hole;
"# = false := by kernel_rfl
theorem excluded_unknown : admitted r#"if (new String("qundefined").replace(hole, Function("return arguments[1]+42;")) !== "q43") { throw new Test262Error("bad result " + new String("qundefined").replace(hole, Function("return arguments[1]+42;"))); }

"# = false := by kernel_rfl
theorem excluded_dynamic : admitted r#"if (new String("qundefined").replace(hole, Function(source)) !== "q43") { throw new Test262Error("bad result " + new String("qundefined").replace(hole, Function(source))); }
var hole;
"# = false := by kernel_rfl
theorem excluded_newline : admitted r#"if (new String("qundefined").replace(hole, Function("return\narguments[1]+42;")) !== "q43") { throw new Test262Error("bad result " + new String("qundefined").replace(hole, Function("return\narguments[1]+42;"))); }
var hole;
"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"if (new String("qundefined").replace(hole, Function("return arguments[1]+42;")) !== "q43") { throw new Test262Error("bad result " + new String("qundefined").replace(hole, Function("return arguments[1]+42;"))); }
var hole;
untrusted();
"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"if (new String("qundefined").replace(Function, Function("return arguments[1]+42;")) !== "q43") { throw new Test262Error("bad result " + new String("qundefined").replace(Function, Function("return arguments[1]+42;"))); }
var Function;
"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringReplaceConstruct.Boundary.excluded_other_index
#print axioms JsProof.Test262.StringReplaceConstruct.Boundary.excluded_unlisted
#print axioms JsProof.Test262.StringReplaceConstruct.Boundary.excluded_other_expression
#print axioms JsProof.Test262.StringReplaceConstruct.Boundary.excluded_extra_parameter
#print axioms JsProof.Test262.StringReplaceConstruct.Boundary.excluded_unknown
#print axioms JsProof.Test262.StringReplaceConstruct.Boundary.excluded_dynamic
#print axioms JsProof.Test262.StringReplaceConstruct.Boundary.excluded_newline
#print axioms JsProof.Test262.StringReplaceConstruct.Boundary.excluded_trailing
#print axioms JsProof.Test262.StringReplaceConstruct.Boundary.excluded_alias

end JsProof.Test262.StringReplaceConstruct.Boundary
