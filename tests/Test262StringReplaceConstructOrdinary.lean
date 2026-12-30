import Test262StringReplaceConstruct
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringReplaceConstruct.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringReplaceConstruct.lexAll s | none
  let c ← StringReplaceConstruct.parse ts
  return StringReplaceConstruct.check c

theorem no_body : checked r#"if (function(){return "xnullx";}().replace(null, Function()) !== "xundefinedx") { throw new Test262Error("bad result " + function(){return "xnullx";}().replace(null, Function())); }
"# = some true := by kernel_rfl
theorem offset : checked r#"if (new String("qundefined").replace(hole, Function("return arguments[1]+42;")) !== "q43") { throw new Test262Error("bad result " + new String("qundefined").replace(hole, Function("return arguments[1]+42;"))); }
var hole;
"# = some true := by kernel_rfl
theorem absent : checked r#"if ("apple".replace("pear",Function("return arguments[1]+42;")) !== "apple") { throw new Test262Error("bad result " + "apple".replace("pear",Function("return arguments[1]+42;"))); }
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringReplaceConstruct.Ordinary.no_body
#print axioms JsProof.Test262.StringReplaceConstruct.Ordinary.offset
#print axioms JsProof.Test262.StringReplaceConstruct.Ordinary.absent

end JsProof.Test262.StringReplaceConstruct.Ordinary
