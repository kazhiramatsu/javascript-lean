import Test262DateDefaultRowsReader

/-! Nested ordinary test functions have distinct names and exactly one immediate invocation each. Numeric literals are safe integers. The sole fractional value lives in a dormant callback. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DateDefaultRows
open Objects Objects.Dates
open Values (Number Datum Text)
open GeneratorMeta (V key num ascii)
open DatePeerCopy (Origin initial)
open Conversion (toStringKey valueOfKey)
open Conversion.Exotic (argument Converts)

def membership : Reader Probe
  | .word "obj"::.comma::.word b::.rp::.semi::ts => do
    return (.member (← boolean b),ts)
  | .lc::.word name::.colon::.decimal v::.rc::.comma::.word b::.rp::.semi::ts => do
    guard (name != "__proto__" && small v && (bytes name).all (fun c => c.toNat < 128))
    return (.direct (ascii name) v (← boolean b),ts)
  | _ => none

def probe (name : String) : Reader Probe
  | .word "obj"::.lb::.word x::.rb::.comma::.decimal n::.rp::.semi::ts => do
    guard (x == name && small n)
    return (.read n,ts)
  | .word x::.word "in"::ts => do
    guard (x = name)
    membership ts
  | .word x::.equal false false::ts => do
    guard (x = name)
    let (a,.comma::.word b::.rp::.semi::rest) ← numberOr "DS" ts | none
    return (.equal a (← boolean b),rest)
  | .word x::.sign false::ts => do
    guard (x = name)
    let (a,.comma::t) ← numberOr name ts | none
    let (e,.rp::.semi::rest) ← wanted t | none
    return (.plus a e,rest)
  | _ => none

def readRow : Reader Row
  | .word "var"::.word name::.gt::ts => do
    guard (dateName name)
    let .semi::t ← constructor ts | none
    let (c,k) ← change name t
    let (p,rest) ← probe name (← assertion k)
    return (⟨c,p⟩,rest)
  | _ => none

def rows : Nat → Reader (List Row)
  | _,.rc::rest => some ([],.rc::rest)
  | _,.word "function"::rest => some ([],.word "function"::rest)
  | n+1,ts => do
    let (r,t) ← readRow ts
    let (tail,k) ← rows n t
    return (r::tail,k)
  | _,_ => none

def readFrame (localName : Option String) (ts : Tokens) : Option (Section × Tokens) := do
  let (b,t) ← dictionary ts
  let (rs,rest) ← rows 16 t
  guard (!rs.isEmpty)
  return (⟨localName,b,rs⟩,rest)

end JsProof.Test262.DateDefaultRows
