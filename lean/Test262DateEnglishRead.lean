import Test262DateEnglishRun
import Test262DateAppearanceRead

set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateEnglish
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (take Reader)
open EnumerateOwnFlag (text endAssert)
open ArrayLengthRestore (same)

abbrev lexAll := DateAppearance.lexAll

def row : Reader Row := fun t => do
  let (s,t) ← text (← same t)
  let (src,t) ← text (← take [.comma,.lp,.word "new",.word "Date",.lp] t)
  let t ← take [.rp,.rp,.dot,.word "toUTCString",.lp,.rp] t
  return (⟨src,s⟩,← endAssert t)

def rows : Nat → Tokens → Option Program
  | 0,_ => none
  | _+1,[] => some []
  | k+1,t => do
    let (a,t) ← row t
    return a::(← rows k t)

def parse (ts : Tokens) : Option Program := do
  guard (!ts.isEmpty)
  rows 13 ts

end JsProof.Test262.DateEnglish
