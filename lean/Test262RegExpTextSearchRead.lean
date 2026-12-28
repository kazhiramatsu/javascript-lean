import Test262RegExpTextSearchRun
import Test262RegExpTextReader

/-! Search results are UTF-16 offsets or the Number −1. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpTextSearch
open RegExpBorrowedText (Header)
open RegExpBorrowedText.Parser
open RegExpTextScan (Tokens Reader)

def number : Reader Values.Number
  | .basic (.decimal n) :: xs => some (.ofNat n,xs)
  | .basic (.sign true) :: .basic (.decimal 1) :: xs => some (.ofInt (-1),xs)
  | _ => none

def row (f : Header) : Reader Row := fun ts => do
  let (r,xs) ← singleArg f (← assertion "sameValue" ts)
  let (n,tail) ← number xs
  return (⟨r,n⟩,← close tail)

abbrev lexAll := RegExpTextScan.lexAll
def parse : Tokens → Option Program := scriptOf (header "search") row

end JsProof.Test262.RegExpTextSearch
