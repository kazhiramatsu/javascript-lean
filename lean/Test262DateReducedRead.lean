import Test262DateReducedRun
import Test262DateUtcRead

set_option backward.match.sparseCases false
namespace JsProof.Test262.DateReduced
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (take Reader)
open EnumerateOwnFlag (localName text endAssert)
open ArrayLengthRestore (same)

abbrev lexAll := DateUtc.lexAll
def reserved := ["Date","assert","NaN","Infinity","undefined"]

def fresh (seen : List String) : Reader String := fun t => do
  let (x,t) ← localName t
  guard (!seen.contains x)
  return (x,← take [.eq] t)

def year : Reader Program := fun t => do
  let (flag,t) ← fresh reserved (← take [.word "var"] t)
  let (want,t) ← fresh (flag::reserved) (← take [.word "false",.semi,.word "var"] t)
  let (expected,t) ← text t
  let (obj,t) ← fresh (want::flag::reserved) (← take [.semi,.word "var"] t)
  let (src,t) ← text (← take [.word "new",.word "Date",.lp] t)
  let (actual,t) ← fresh (obj::want::flag::reserved) (← take [.rp,.semi,.word "var"] t)
  let t ← take [.word obj,.dot,.word "toISOString",.lp,.rp,.semi,
    .word flag,.eq,.word actual,.same,.word want,.semi,
    .word "assert",.lp,.word flag] t
  return (.year src expected,← endAssert t)

def parseText : Reader Values.Text := fun t => do
  let (s,t) ← text (← take [.word "Date",.dot,.word "parse",.lp] (← same t))
  return (s,← take [.rp,.comma] t)

def clock : Reader Program := fun t => do
  let (x,t) ← fresh reserved (← take [.word "const"] t)
  let t ← take [.word "new",.word "Date",.lp,.number 0,.rp,.dot,
    .word "getTimezoneOffset",.lp,.rp,.star,.number 60000,.semi] t
  let (s,t) ← parseText t
  let (d,t) ← parseText (← endAssert (← take [.word x] t))
  let (n,t) ← DateUtc.numeric t
  return (.clock s d n,← endAssert t)

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← (year ts <|> clock ts) | none
  return p

end JsProof.Test262.DateReduced
