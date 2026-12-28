import Test262RegExpContextRun

/-! Preserve the existing Script grammar for inputs and assertions.
Only the literal grammar and its corresponding matcher are extended. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpContext

abbrev lexAll := RegExpScan.lexAll

def parse := RegExpLiteral.Parser.parseWith literal Program.mk

end JsProof.Test262.RegExpContext
