import ObjectRegExpBufferSyntax
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Objects.RegExpBuffer.Tests

theorem anchor_astral : Anchor.start.accept 0 [0x1F600] = true := by kernel_rfl
theorem mid_line : Anchor.start.accept 1 [97] = false := by kernel_rfl
theorem end_cr : Anchor.stop.accept 2 [13] = false := by kernel_rfl
theorem terminal_ordinary : Anchor.terminal.accept 2 [65] = false := by kernel_rfl
theorem terminal_split : Anchor.terminal.accept 2 [8232] = true := by kernel_rfl
theorem terminal_para : Anchor.terminal.accept 2 [8233] = true := by kernel_rfl
theorem embedded_crlf : Anchor.terminal.accept 0 [13,10,97] = false := by kernel_rfl
theorem mode_v : unicode [118,109] = true := by kernel_rfl
theorem mode_u : unicode [117,109] = true := by kernel_rfl
theorem both : unicode [117,118] = false := by kernel_rfl
theorem legacy : unicode [109] = false := by kernel_rfl
theorem extra : lone [92,65,97] = none := by kernel_rfl
theorem question : quantifier [63,63] = true := by kernel_rfl
theorem reverse_bounds : quantifier [123,50,44,49,125] = false := by kernel_rfl
theorem extra_lazy : quantifier [42,63,63] = false := by kernel_rfl

#print axioms JsProof.Objects.RegExpBuffer.Tests.anchor_astral
#print axioms JsProof.Objects.RegExpBuffer.Tests.mid_line
#print axioms JsProof.Objects.RegExpBuffer.Tests.end_cr
#print axioms JsProof.Objects.RegExpBuffer.Tests.terminal_ordinary
#print axioms JsProof.Objects.RegExpBuffer.Tests.terminal_split
#print axioms JsProof.Objects.RegExpBuffer.Tests.terminal_para
#print axioms JsProof.Objects.RegExpBuffer.Tests.embedded_crlf
#print axioms JsProof.Objects.RegExpBuffer.Tests.mode_v
#print axioms JsProof.Objects.RegExpBuffer.Tests.mode_u
#print axioms JsProof.Objects.RegExpBuffer.Tests.both
#print axioms JsProof.Objects.RegExpBuffer.Tests.legacy
#print axioms JsProof.Objects.RegExpBuffer.Tests.extra
#print axioms JsProof.Objects.RegExpBuffer.Tests.question
#print axioms JsProof.Objects.RegExpBuffer.Tests.reverse_bounds
#print axioms JsProof.Objects.RegExpBuffer.Tests.extra_lazy

end JsProof.Objects.RegExpBuffer.Tests
