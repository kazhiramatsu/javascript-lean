import Test262FreshSeal
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FreshSeal.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := FreshSeal.lexAll s | none
  let c ← FreshSeal.parse ts
  return FreshSeal.check false c

theorem map_empty : checked r#"Object.seal( new /* no iterable */ Map( ) );"# = some true := by kernel_rfl
theorem typed_empty : checked r#"Object.seal( new Float64Array( /* fixed zero */ ) );"# = some true := by kernel_rfl
theorem proxied : checked r#"Object.seal(new Proxy( { }, /* missing traps */ { } ));"# = some true := by kernel_rfl
theorem new_view : checked r#"Object.seal(new DataView( new ArrayBuffer(9) ));"# = some true := by kernel_rfl

#print axioms JsProof.Test262.FreshSeal.Ordinary.map_empty
#print axioms JsProof.Test262.FreshSeal.Ordinary.typed_empty
#print axioms JsProof.Test262.FreshSeal.Ordinary.proxied
#print axioms JsProof.Test262.FreshSeal.Ordinary.new_view

end JsProof.Test262.FreshSeal.Ordinary
