import Test262MethodObservations

/-! Resolve a whole Script against the §18 table selected by its own
source path. This entry point excludes verifyNotWritable. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.MethodTraits

abbrev Program := MethodFacts.Program
abbrev lexAll := DataViewNumericScan.lexAll
def parse := MethodFacts.Parser.parse false
def check := MethodFacts.check Properties.standard false
def Verified := MethodFacts.Verified Properties.standard false

theorem verified (ok : check p = true) : Verified p := MethodFacts.verified ok

end JsProof.Test262.MethodTraits
