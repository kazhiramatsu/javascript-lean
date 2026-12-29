import Test262DateTimeClipValueRun
import Test262DateTimeClipValueLex
import Test262DateUtcRead

set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateTimeClipValue
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (take word Reader)
open EnumerateOwnFlag (localName endAssert)
open ArrayLengthRestore (same)

def input : Reader Input
  | ⟨.word "true",_⟩::t => some (.flag true,t)
  | ⟨.word "false",_⟩::t => some (.flag false,t)
  | ⟨.word "Number",_⟩::⟨.dot,_⟩::⟨.word "NaN",_⟩::t => some (.nanProperty,t)
  | t => do
    let (a,t) ← DateUtc.numeric t
    if let ⟨.plus,_⟩::t := t then
      let (b,t) ← DateUtc.numeric t
      return (.sum a b,t)
    return (.literal a,t)

def expected (x : String) : Reader Expect := fun ts => do
  if let some t := same ts then
    let t ← take [.word x,.dot,.word "valueOf",.lp,.rp,.comma] t
    let (n,t) ← DateUtc.numeric t
    return (.value n,← endAssert t)
  let (err,t) ← word (← take [.word "assert",.dot,.word "throws",.lp] ts)
  guard (err == "RangeError" || err == "TypeError")
  let t ← take [.comma,.word "function",.lp,.rp,.lc,.word x,.dot,.word "toISOString",
    .lp,.rp,.semi,.rc] t
  return (.error (err == "RangeError"),← endAssert t)

def rows : Nat → List String → Tokens → Option Program
  | 0,_,_ => none
  | _+1,_,[] => some []
  | k+1,seen,t => do
    let (x,t) ← localName (← take [.word "var"] t)
    guard (!seen.contains x)
    let (a,t) ← input (← take [.eq,.word "new",.word "Date",.lp] t)
    let (e,t) ← expected x (← take [.rp,.semi] t)
    return ⟨a,e⟩::(← rows k (x::seen) t)

def parse (ts : Tokens) : Option Program := do
  guard (!ts.isEmpty)
  rows 13 ["Date","Number","Infinity","NaN","RangeError","TypeError","undefined","assert"] ts

end JsProof.Test262.DateTimeClipValue
