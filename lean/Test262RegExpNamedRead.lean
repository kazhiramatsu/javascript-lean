import Test262RegExpNamedOps

/-! Resolve each custom @@match call using the actual accessor and
exec closures captured by the assignment and declaration sequence. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpNamed
open RegExpClosures (Runner Semantics)
abbrev Program := RegExpClosures.Program
abbrev lexAll := RegExpScan.lexAll

def run : Runner := fun x i => Objects.RegExpMatches.run (ops x) x.heap (.object i)
def relation : Semantics := fun x i => Objects.RegExpMatches.Executed (ops x) x.heap (.object i)

theorem sound : RegExpClosures.Sound run relation :=
  fun ok => Objects.RegExpMatches.run_iff.mp ok

def parse := RegExpClosures.Parser.parse .matches
def check := RegExpClosures.checkScript .matches run
def Verified := RegExpClosures.Verified .matches relation

theorem verified (ok : check p = true) : Verified p :=
  RegExpClosures.verified sound ok

end JsProof.Test262.RegExpNamed
