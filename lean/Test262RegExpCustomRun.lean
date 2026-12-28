import Test262RegExpClosureRead
import ObjectRegExpQuery

/-! Resolve each custom @@search call using the actual accessor and
exec closures captured by the assignment and declaration sequence. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCustom
open RegExpClosures (Runner Semantics ops)
abbrev Program := RegExpClosures.Program
abbrev lexAll := RegExpScan.lexAll

def run : Runner := fun x i => Objects.RegExpQuery.run (ops x) x.heap (.object i)
def relation : Semantics := fun x i => Objects.RegExpQuery.Executed (ops x) x.heap (.object i)

theorem sound : RegExpClosures.Sound run relation :=
  fun ok => Objects.RegExpQuery.run_iff.mp ok

def parse := RegExpClosures.Parser.parse .search
def check := RegExpClosures.checkScript .search run
def Verified := RegExpClosures.Verified .search relation

theorem verified (ok : check p = true) : Verified p :=
  RegExpClosures.verified sound ok

end JsProof.Test262.RegExpCustom
