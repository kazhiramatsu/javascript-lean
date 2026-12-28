import Test262LiteralSpace
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.LiteralSpace.Tests
open Values (Text)

def inspectSource (s : String) : Option (Text × Bool) := do
  let .ok ts := lex s | none
  let p ← parse ts
  guard (p.literal = sample.literal)
  pure (ts.between,ts.newline)

theorem u3000 : inspectSource "/x/g　;" = some ([12288],false) := by kernel_rfl
theorem crlf : inspectSource "/x/g\r\n;" = some ([13,10],true) := by kernel_rfl
theorem u2029 : inspectSource "/x/g\u2029;" = some ([8233],true) := by kernel_rfl
theorem escape : inspectSource "/x/g\\u0020;" = none := by kernel_rfl
theorem retracted : inspectSource "/x/g\u180e;" = none := by kernel_rfl
theorem noBreak : inspectSource "/x/g\u200b;" = none := by kernel_rfl
theorem suffix : inspectSource "/x/gx ;" = none := by kernel_rfl
theorem embedded : inspectSource "/x/g q;" = none := by kernel_rfl
theorem trailing : inspectSource "/x/g ; true" = none := by kernel_rfl
theorem missing : inspectSource "/x/g;" = none := by kernel_rfl
theorem wrongPattern : inspectSource "/X/g ;" = none := by kernel_rfl


end JsProof.Test262.LiteralSpace.Tests

#print axioms JsProof.Test262.LiteralSpace.Input
#print axioms JsProof.Test262.LiteralSpace.isLine
#print axioms JsProof.Test262.LiteralSpace.line_iff
#print axioms JsProof.Test262.LiteralSpace.raw
#print axioms JsProof.Test262.LiteralSpace.step
#print axioms JsProof.Test262.LiteralSpace.consumed
#print axioms JsProof.Test262.LiteralSpace.gap
#print axioms JsProof.Test262.LiteralSpace.Gap
#print axioms JsProof.Test262.LiteralSpace.sound
#print axioms JsProof.Test262.LiteralSpace.complete
#print axioms JsProof.Test262.LiteralSpace.readGap
#print axioms JsProof.Test262.LiteralSpace.gap_iff
#print axioms JsProof.Test262.LiteralSpace.Gap.named
#print axioms JsProof.Test262.LiteralSpace.Gap.unique
#print axioms JsProof.Test262.LiteralSpace.Tokens
#print axioms JsProof.Test262.LiteralSpace.Tokens.newline
#print axioms JsProof.Test262.LiteralSpace.newline_iff
#print axioms JsProof.Test262.LiteralSpace.token
#print axioms JsProof.Test262.LiteralSpace.token_iff
#print axioms JsProof.Test262.LiteralSpace.scan
#print axioms JsProof.Test262.LiteralSpace.Scanned
#print axioms JsProof.Test262.LiteralSpace.scan_iff
#print axioms JsProof.Test262.LiteralSpace.lex
#print axioms JsProof.Test262.LiteralSpace.lex_iff
#print axioms JsProof.Test262.LiteralSpace.utf8
#print axioms JsProof.Test262.LiteralSpace.exampleInput
#print axioms JsProof.Test262.LiteralSpace.exampleTokens
#print axioms JsProof.Test262.LiteralSpace.table_size
#print axioms JsProof.Test262.LiteralSpace.table_checked
#print axioms JsProof.Test262.LiteralSpace.each
#print axioms JsProof.Test262.LiteralSpace.separates
#print axioms JsProof.Test262.LiteralSpace.lines
#print axioms JsProof.Test262.LiteralSpace.simple
#print axioms JsProof.Test262.LiteralSpace.Program
#print axioms JsProof.Test262.LiteralSpace.parse
#print axioms JsProof.Test262.LiteralSpace.parse_iff
#print axioms JsProof.Test262.LiteralSpace.make
#print axioms JsProof.Test262.LiteralSpace.Action
#print axioms JsProof.Test262.LiteralSpace.expression
#print axioms JsProof.Test262.LiteralSpace.directive
#print axioms JsProof.Test262.LiteralSpace.body
#print axioms JsProof.Test262.LiteralSpace.Returns
#print axioms JsProof.Test262.LiteralSpace.created
#print axioms JsProof.Test262.LiteralSpace.Returns.retained
#print axioms JsProof.Test262.LiteralSpace.check
#print axioms JsProof.Test262.LiteralSpace.Effects
#print axioms JsProof.Test262.LiteralSpace.check_iff
#print axioms JsProof.Test262.LiteralSpace.sample
#print axioms JsProof.Test262.LiteralSpace.queries
#print axioms JsProof.Test262.LiteralSpace.lastIndex
#print axioms JsProof.Test262.LiteralSpace.advanced
#print axioms JsProof.Test262.LiteralSpace.probe
#print axioms JsProof.Test262.LiteralSpace.accepted
#print axioms JsProof.Test262.LiteralSpace.inspect
#print axioms JsProof.Test262.LiteralSpace.Pass
#print axioms JsProof.Test262.LiteralSpace.pass_both
#print axioms JsProof.Test262.LiteralSpace.replay
#print axioms JsProof.Test262.LiteralSpace.same_literal
#print axioms JsProof.Test262.LiteralSpace.example_accepted
#print axioms JsProof.Test262.LiteralSpace.every_separator
#print axioms JsProof.Test262.LiteralSpace.Pass.behavior
#print axioms JsProof.Test262.LiteralSpace.Selected
#print axioms JsProof.Test262.LiteralSpace.selected
#print axioms JsProof.Test262.LiteralSpace.Tests.u3000
#print axioms JsProof.Test262.LiteralSpace.Tests.crlf
#print axioms JsProof.Test262.LiteralSpace.Tests.u2029
#print axioms JsProof.Test262.LiteralSpace.Tests.escape
#print axioms JsProof.Test262.LiteralSpace.Tests.retracted
#print axioms JsProof.Test262.LiteralSpace.Tests.noBreak
#print axioms JsProof.Test262.LiteralSpace.Tests.suffix
#print axioms JsProof.Test262.LiteralSpace.Tests.embedded
#print axioms JsProof.Test262.LiteralSpace.Tests.trailing
#print axioms JsProof.Test262.LiteralSpace.Tests.missing
#print axioms JsProof.Test262.LiteralSpace.Tests.wrongPattern
