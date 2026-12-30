import Test262StringPatternDirect
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringPatternDirect.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringPatternDirect.lexAll s | return false
  return (StringPatternDirect.parse ts).isSome

theorem excluded_early : admitted r#"if (function(){return
"xnullx";}().match(null)[0] !== "null") {throw new Test262Error("bad" + function(){return "xnullx";}().match(null)[0]);}
"# = false := by kernel_rfl
theorem excluded_after_throw : admitted r#"if (function(){return "xnullx";}().match(null)[0] !== "null") {throw
new Test262Error("bad" + function(){return "xnullx";}().match(null)[0]);}
"# = false := by kernel_rfl
theorem excluded_outer : admitted r#"if (function(){return "xnullx";}().match(unknown)[0] !== "null") {throw new Test262Error("bad" + function(){return "xnullx";}().match(unknown)[0]);}
"# = false := by kernel_rfl
theorem excluded_empty : admitted r#"if (function(){return "xnullx";}().match(null)[1] !== "null") {throw new Test262Error("bad" + function(){return "xnullx";}().match(null)[0]);}
"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var RegExp = "a".search();
"# = false := by kernel_rfl
theorem excluded_diagnostic : admitted r#"if (function(){return "xnullx";}().match(null)[0] !== "null") {throw new Test262Error("bad" + gone(){return "xnullx";}().match(null)[0]);}
"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"if (function(){return "xnullx";}().match(null)[0] !== "null") {throw new Test262Error("bad" + function(){return "xnullx";}().match(null)[0]);}
throw 1;
"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringPatternDirect.Boundary.excluded_early
#print axioms JsProof.Test262.StringPatternDirect.Boundary.excluded_after_throw
#print axioms JsProof.Test262.StringPatternDirect.Boundary.excluded_outer
#print axioms JsProof.Test262.StringPatternDirect.Boundary.excluded_empty
#print axioms JsProof.Test262.StringPatternDirect.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringPatternDirect.Boundary.excluded_diagnostic
#print axioms JsProof.Test262.StringPatternDirect.Boundary.excluded_trailing

end JsProof.Test262.StringPatternDirect.Boundary
