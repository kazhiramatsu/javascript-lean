import Test262DateClockDiagnostic
import Test262AsiChunk

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.DateClockPair
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (take Reader)
open EnumerateOwnFlag (localName endAssert)

abbrev lexAll := Asi.lexAll

def binding (seen : List String) : Reader String := fun ts => do
  let (x,t) ← localName ts
  guard (!seen.contains x)
  return (x,t)

def excluded := ["assert","Math","Number","Date","eval","arguments","NaN","Infinity",
  "undefined","!==","<=","--","&"]

def returned (b : String) (t : Tokens) : Option Tokens := do
  let ⟨.word n,false⟩::t ← take [.lc,.word "return"] t | none
  guard (n == b)
  take [.semi,.rc] t

def helper (t : Tokens) : Option (String × Tokens) := do
  let (fn,t) ← binding excluded (← take [.word "function"] t)
  let (x,t) ← binding (fn::excluded) (← take [.lp] t)
  let (y,t) ← binding (x::fn::excluded) (← take [.comma] t)
  let t ← take [.rp,.lc,.word "if",.lp,.word x,.same,.word y,.rp] t
  let t ← returned "true" t
  let t ← take [.word "else",.word "if",.lp,.word "Math",.dot,.word "abs",.lp,
    .word "Date",.dot,.word "parse",.lp,.word x,.rp,.minus,
    .word "Date",.dot,.word "parse",.lp,.word y,.rp,.rp,.word "<=",.number 1000,.rp] t
  let t ← returned "true" t
  let t ← returned "false" (← take [.word "else"] t)
  return (fn,← take [.rc] t)

def row (fn : String) : Reader Row := fun ts => do
  let t ← take [.word "assert",.lp] ts
  let (positive,t) := match t with
    | ⟨.bang,_⟩::rest => (false,rest)
    | _ => (true,t)
  let (args,t) ← DateCallType.arguments (← take [.word fn,.lp,.word "Date",.lp] t)
  let t ← take [.comma,.lp,.word "new",.word "Date",.lp,.rp,.rp,.dot,
    .word "toString",.lp,.rp,.rp] t
  return (⟨args,positive⟩,← endAssert t)

def rows (fn : String) : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | k+1,t => do
    let (r,t) ← row fn t
    return r::(← rows fn k t)

def parse (ts : Tokens) : Option Program := do
  let (fn,t) ← helper ts
  guard (!t.isEmpty)
  rows fn 24 t

end JsProof.Test262.DateClockPair
