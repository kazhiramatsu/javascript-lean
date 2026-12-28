import Test262RegExpSetAliasPattern
import Test262RegExpSetStatements

/-! The compiler and executor for u-mode properties supply the grammar
and operational semantics of the shared literal site. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSetAlias
open Objects.RegExpProperty (Rule supported run Executed run_iff)
open RegExpSteps (ops)

def language : RegExpSetSite.Language Rule where
  compile := compile
  accepts _ := supported
  run p := run ops p
  Executed p := Executed ops p
  checked := run_iff

abbrev Program := RegExpSetSite.Program
abbrev lexAll := RegExpSetScan.lexAll
def parse := RegExpSetSite.parse language
def check := RegExpSetSite.check language
def Verified := RegExpSetSite.Verified language

theorem verified (ok : check c = true) : Verified c := RegExpSetSite.verified ok

end JsProof.Test262.RegExpSetAlias
