import Test262DateJSONResultRun
import Test262DateUtcRead

/-! Only two fresh var declarations and a closure over an earlier binding.
No line terminator is permitted between return and the closed-over name. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DateJSONResult
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (take word)
open EnumerateOwnFlag (localName endAssert)
open ArrayLengthRestore (same)

abbrev lexAll := DateUtc.lexAll

def binding (x y z : String) : Option Reference :=
  if x == z then some .date else if y == z then some .saved else none

def safe (x : String) := !["Date","assert","Infinity","NaN","undefined","arguments","eval"].contains x

def parse (ts : Tokens) : Option Program := do
  let (x,t) ← localName (← take [.word "var"] ts)
  guard (safe x)
  let (arg,t) ← DateUtc.numeric (← take [.eq,.word "new",.word "Date",.lp] t)
  let t ← same (← take [.rp,.semi] t)
  let t ← take [.word x,.dot,.word "toJSON",.lp,.rp,.comma,.word x,.dot,
    .word "toISOString",.lp,.rp] t
  let (y,t) ← localName (← take [.word "var"] (← endAssert t))
  guard (safe y && x != y)
  let t ← same (← take [.eq,.lc,.rc,.semi] t)
  let ⟨.word z,false⟩::t ← take [.word "Date",.dot,.word "prototype",.dot,.word "toJSON",.dot,
    .word "call",.lp,.lc,.word "toISOString",.colon,.word "function",.lp,.rp,.lc,.word "return"] t
    | none
  let t ← take [.semi,.rc] t
  let t := match t with | ⟨.comma,_⟩::rest => rest | _ => t
  let (v,t) ← word (← take [.rc,.rp,.comma] t)
  let [] ← endAssert t | none
  return ⟨arg,← binding x y z,← binding x y v⟩

end JsProof.Test262.DateJSONResult
