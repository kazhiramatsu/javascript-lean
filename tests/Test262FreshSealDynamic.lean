import Test262FreshSeal
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FreshSeal.Dynamic

private def checked (s : String) : Option Bool := do
  let .ok ts := FreshSeal.lexAll s | none
  let c ← FreshSeal.parse ts
  return FreshSeal.check true c

theorem generator_constructor : checked r#"Object.seal(new ( Object.getPrototypeOf(function*(){ /* sample */ }).constructor )() );"# = some true := by kernel_rfl
theorem async_arrow_constructor : checked r#"Object.seal( new (Object.getPrototypeOf(async ( ) => { }).constructor)() );"# = some true := by kernel_rfl

#print axioms JsProof.Test262.FreshSeal.Dynamic.generator_constructor
#print axioms JsProof.Test262.FreshSeal.Dynamic.async_arrow_constructor

end JsProof.Test262.FreshSeal.Dynamic
