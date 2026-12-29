import Test262DateDisplayInvalidRun
import Test262DateUtcRead

set_option backward.match.sparseCases false
namespace JsProof.Test262.DateDisplayInvalid
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (take word)
open EnumerateOwnFlag (text endAssert)
open ArrayLengthRestore (same)

abbrev lexAll := DateUtc.lexAll

def parse (ts : Tokens) : Option Program := do
  let (x,t) ← DateUtc.operand (← take [.word "new",.word "Date",.lp] (← same ts))
  let (m,t) ← word (← take [.rp,.dot] t)
  let (s,t) ← text (← take [.lp,.rp,.comma] t)
  let [] ← endAssert t | none
  return ⟨x,← DateDisplayRealm.style m,s⟩

end JsProof.Test262.DateDisplayInvalid
