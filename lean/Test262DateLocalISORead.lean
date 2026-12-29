import Test262DateLocalISORun
import Test262DateUtcRead

set_option backward.match.sparseCases false
namespace JsProof.Test262.DateLocalISO
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (take)
open EnumerateOwnFlag (localName text endAssert)
open ArrayLengthRestore (same)

abbrev lexAll := DateUtc.lexAll

def safe (x : String) := !["Date","Infinity","NaN","undefined","assert"].contains x

def parse (ts : Tokens) : Option Program := do
  let (x,t) ← localName (← take [.word "var"] ts)
  guard (safe x)
  let (args,t) ← DateUtc.args 7 (← take [.eq,.word "new",.word "Date",.lp] t)
  guard (2 ≤ args.length)
  let (y,t) ← localName (← take [.semi,.word "var"] t)
  guard (safe y && y != x)
  let t ← take [.eq,.word "new",.word "Date",.lp,.word x,.dot,.word "getTime",.lp,.rp,
    .minus,.word x,.dot,.word "getTimezoneOffset",.lp,.rp,.star,.number 60000,.rp,.semi] t
  let (s,t) ← text (← take [.word y,.dot,.word "toISOString",.lp,.rp,.comma] (← same t))
  let [] ← endAssert t | none
  return ⟨args,s⟩

end JsProof.Test262.DateLocalISO
