import Test262StringReplaceConstruct
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringReplaceConstruct.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringReplaceConstruct.lexAll s | none
  let c ← StringReplaceConstruct.parse ts
  return StringReplaceConstruct.check c

theorem bad_empty : checked r#"if (function(){return "xnullx";}().replace(null, Function()) !== "xx") { throw new Test262Error("bad result " + function(){return "xnullx";}().replace(null, Function())); }
"# = some false := by kernel_rfl
theorem bad_position : checked r#"if (new String("qundefined").replace(hole, Function("return arguments[1]+42;")) !== "q42") { throw new Test262Error("bad result " + new String("qundefined").replace(hole, Function("return arguments[1]+42;"))); }
var hole;
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringReplaceConstruct.Wrong.bad_empty
#print axioms JsProof.Test262.StringReplaceConstruct.Wrong.bad_position

end JsProof.Test262.StringReplaceConstruct.Wrong
