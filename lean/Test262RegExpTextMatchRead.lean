import Test262RegExpTextMatchRun
import Test262RegExpTextReader

/-! Dense expected arrays are read separately, after the literal. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpTextMatch
open RegExpBorrowedText (Header)
open RegExpBorrowedText.Parser
open RegExpTextScan (Tokens Reader)
open Values (Datum)

def element : Reader Datum
  | .basic (.text s) :: tail => some (.text s,tail)
  | .basic (.decimal n) :: tail => some (.number (.ofNat n),tail)
  | _ => none

def elements : Nat → Reader (List Datum)
  | _,.basic .rb :: tail => some ([],tail)
  | 0,_ => none
  | fuel+1,ts => do
    let (d,xs) ← element ts
    match xs with
    | .basic .comma :: more => do
      let (ds,tail) ← elements fuel more
      return (d :: ds,tail)
    | .basic .rb :: tail => some ([d],tail)
    | _ => none

def array : Reader (List Datum)
  | .basic .lb :: ts => elements ts.length ts
  | _ => none

def row (f : Header) : Reader Row := fun ts => do
  if let some args := assertion "sameValue" ts then
    let (r,.basic (.word "null") :: xs) ← singleArg f args | none
    return (⟨r,.null⟩,← close xs)
  let (r,xs) ← singleArg f (← assertion "compareArray" ts)
  let (ds,tail) ← array xs
  return (⟨r,.array ds⟩,← close tail)

abbrev lexAll := RegExpTextScan.lexAll
def parse : Tokens → Option Program := scriptOf (header "match") row

end JsProof.Test262.RegExpTextMatch
