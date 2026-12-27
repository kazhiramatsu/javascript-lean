import Test262MethodObservations

/-! Resolve a whole Script against the §18 table selected by its own
source path. This entry point requires verifyNotWritable. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.MethodReadonly

abbrev Program := MethodFacts.Program
abbrev lexAll := DataViewNumericScan.lexAll
def parse := MethodFacts.Parser.parse true
def check := MethodFacts.check Properties.standard true
def Verified := MethodFacts.Verified Properties.standard true

theorem verified (ok : check p = true) : Verified p := MethodFacts.verified ok

end JsProof.Test262.MethodReadonly
