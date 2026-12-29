import Test262DateISORun
import Test262DateUtcRead

set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateISO
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (take word Reader)
open EnumerateOwnFlag (localName text endAssert)
open ArrayLengthRestore (same)

abbrev lexAll := DateUtc.lexAll

def source : Reader Source := fun ts => do
  let t ← take [.word "new",.word "Date",.lp] ts
  if let some t := take [.word "Date",.dot,.word "UTC",.lp] t then
    let (xs,t) ← DateUtc.args 7 t
    return (.utc xs,← take [.rp] t)
  let (xs,t) ← DateUtc.args 7 t
  match xs with
  | [] => none
  | [v] => return (.single v,t)
  | a::b::tail => return (.parts a b tail,t)

def isoCall (ts : Tokens) := take [.dot,.word "toISOString",.lp,.rp] ts

def compare (x : String) (ts : Tokens) : Option Expect := do
  if let some t := same ts then
    let t ← isoCall (← take [.word x] t)
    let (s,t) ← text (← take [.comma] t)
    let [] ← endAssert t | none
    return .text s
  let (err,t) ← word (← take [.word "assert",.dot,.word "throws",.lp] ts)
  guard (err == "RangeError" || err == "TypeError")
  let t ← isoCall (← take [.comma,.word "function",.lp,.rp,.lc,.word x] t)
  let [] ← endAssert (← take [.semi,.rc] t) | none
  return .error (err == "RangeError")

def parse (ts : Tokens) : Option Program := do
  let (x,t) ← localName (← take [.word "var"] ts)
  guard (!["Date","Infinity","NaN","TypeError","RangeError","undefined"].contains x)
  let t ← take [.eq] t
  if let some t := take [.lp] t then
    let (s,t) ← source t
    let t ← isoCall (← take [.rp] t)
    let t ← same (← take [.semi] t)
    let (last,t) ← text (← take [.word x,.lb,.word x,.dot,.word "length",.minus,
      .number 1,.rb,.comma] t)
    let [] ← endAssert t | none
    return ⟨s,.endChar last⟩
  let (s,t) ← source t
  return ⟨s,← compare x (← take [.semi] t)⟩

end JsProof.Test262.DateISO
