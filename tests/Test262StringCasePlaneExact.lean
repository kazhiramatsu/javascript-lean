import Test262StringCasePlane
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringCasePlane.Exact

theorem sharp : entry 0x00df = ⟨[0x53,0x53],[0x00df]⟩ := by kernel_rfl
theorem dotted : entry 0x0130 = ⟨[0x0130],[0x69,0x307]⟩ := by kernel_rfl
theorem edited : entry 0xa7ce = ⟨[0xa7ce],[0xa7cf]⟩ := by kernel_rfl
theorem lone : entry 0xdfff = ⟨[0xdfff],[0xdfff]⟩ := by kernel_rfl
theorem zero : entry 0 = ⟨[0],[0]⟩ := by kernel_rfl
theorem last : entry 65535 = ⟨[65535],[65535]⟩ := by kernel_rfl
theorem expansion : line (entry 0x00df) [] = "  [\"\\u0053\\u0053\", \"\\u00DF\"],\n" := by
  kernel_rfl
theorem comment : line (entry 0xd800) ['A'] = "  [\"\\uD800\", \"\\uD800\"], /* A */\n" := by
  kernel_rfl
theorem marked (ps : List Pair) (run : Passed ps 65535) :
    atIndex ps 0xa7ce = some ⟨[0xa7ce],[0xa7cf]⟩ := by
  rw [run.required (by decide) (by decide),edited]
theorem finite : Passed (rows 3) 2 := passed (by decide)

#print axioms JsProof.Test262.StringCasePlane.Exact.sharp
#print axioms JsProof.Test262.StringCasePlane.Exact.dotted
#print axioms JsProof.Test262.StringCasePlane.Exact.edited
#print axioms JsProof.Test262.StringCasePlane.Exact.lone
#print axioms JsProof.Test262.StringCasePlane.Exact.zero
#print axioms JsProof.Test262.StringCasePlane.Exact.last
#print axioms JsProof.Test262.StringCasePlane.Exact.expansion
#print axioms JsProof.Test262.StringCasePlane.Exact.comment
#print axioms JsProof.Test262.StringCasePlane.Exact.marked
#print axioms JsProof.Test262.StringCasePlane.Exact.finite

end JsProof.Test262.StringCasePlane.Exact
