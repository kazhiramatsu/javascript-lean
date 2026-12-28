import Test262RegExpDelimiterPattern

/-! Preserve argument evaluation and all original array observations
from the canonical non-Unicode context checker. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpDelimiter
abbrev lexAll := RegExpDelimiterScan.lexAll
abbrev Program := RegExpContext.Program
abbrev Verified := RegExpContext.Verified
abbrev check := RegExpContext.check

def parse := RegExpLiteral.Parser.parseWith literal RegExpContext.Program.mk

theorem verified (ok : check p = true) : Verified p := RegExpContext.verified ok
end JsProof.Test262.RegExpDelimiter
