import Test262StringConcatRun
import Test262StringLoanRead
import Test262StringLiteralScan

/-! The key is fixed by the selected intrinsic. Every call in this
profile must have this key, including calls in skipped diagnostics. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringConcat
abbrev lexAll := StringLiteralScan.lexAll

def parse := StringLoan.Parser.program method.name

end JsProof.Test262.StringConcat
