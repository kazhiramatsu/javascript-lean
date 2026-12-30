import Test262RegExpBufferTable
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpBufferEnd.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpBufferTable.lexAll s | return false
  return (RegExpBufferTable.parse ts).isSome

theorem excluded_extra : admitted r#"assert(/q\z/u.test("q"),"ok");z();"# = false := by kernel_rfl
theorem excluded_empty : admitted r#"assert(/q\z/u.test("q"));"# = false := by kernel_rfl
theorem excluded_getter : admitted r#"assert(/q\z/u.test(input.s),"y");"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpBufferEnd.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpBufferEnd.Boundary.excluded_empty
#print axioms JsProof.Test262.RegExpBufferEnd.Boundary.excluded_getter

end JsProof.Test262.RegExpBufferEnd.Boundary
