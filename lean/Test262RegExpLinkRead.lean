import Test262RegExpLinkCompile
import Test262RegExpSetStatements

/-! The compiler and executor for resolved references supply the grammar
and operational semantics of the shared literal site. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpLink
open Objects.RegExpNamedContext (supported run Executed run_iff)
open RegExpSteps (ops)

def language : RegExpSetSite.Language Objects.RegExpNamedContext.Program where
  compile := compile
  accepts := supported
  run p := run ops p
  Executed p := Executed ops p
  checked := run_iff

abbrev Program := RegExpSetSite.Program
abbrev lexAll := RegExpSetScan.lexAll
def parse := RegExpSetSite.parse language
def check := RegExpSetSite.check language
def Verified := RegExpSetSite.Verified language

theorem verified (ok : check c = true) : Verified c := RegExpSetSite.verified ok

end JsProof.Test262.RegExpLink
