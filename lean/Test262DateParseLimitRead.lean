import Test262DateParseLimitRun
import Test262DateUtcRead

/-! Every const binding is fresh and read only after initialization.
The final invalid inputs are observed in declaration order. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.DateParseLimit
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (take Reader)
open EnumerateOwnFlag (localName text endAssert)
open ArrayLengthRestore (same)

abbrev lexAll := DateUtc.lexAll

def label (seen : List String) : Reader String := fun ts => do
  let (x,t) ← localName (← take [.word "const"] ts)
  guard (!seen.contains x)
  return (x,← take [.eq] t)

def pair (seen : List String) (x : String) (s : Values.Text) :
    Reader (Row × String) := fun ts => do
  let (y,t) ← label seen ts
  let (n,t) ← DateUtc.numeric (← take [.word "new",.word "Date",.lp] t)
  let t ← same (← take [.rp,.semi] t)
  let t ← endAssert (← take [.word y,.dot,.word "toISOString",.lp,.rp,.comma,.word x] t)
  let t ← take [.word "Date",.dot,.word "parse",.lp,.word x,.rp,.comma,
    .word y,.dot,.word "valueOf",.lp,.rp] (← same t)
  return ((.round s n,y),← endAssert t)

def invalid : List (String × Values.Text) → Tokens → Option Program
  | [],[] => some []
  | [],_ => none
  | (x,s)::tail,t => do
    let t ← take [.word "Date",.dot,.word "parse",.lp,.word x,.rp,.comma,.word "NaN"] (← same t)
    return (.rejected s)::(← invalid tail (← endAssert t))

def rows : Nat → List String → List (String × Values.Text) → Tokens → Option Program
  | 0,_,_,_ => none
  | k+1,seen,waiting,t => do
    if let some (x,u) := label seen t then
      let (s,u) ← text u
      let u ← take [.semi] u
      if waiting.isEmpty then
        if let some ((r,y),v) := pair (x::seen) x s u then
          return r::(← rows k (x::y::seen) [] v)
      rows k (x::seen) (waiting ++ [(x,s)]) u
    else invalid waiting t

def parse (ts : Tokens) : Option Program := do
  guard (!ts.isEmpty)
  rows 9 ["Date","assert","NaN","Infinity","undefined"] [] ts

end JsProof.Test262.DateParseLimit
