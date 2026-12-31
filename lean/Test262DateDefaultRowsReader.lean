import Test262DateDefaultRowsNames

/-! The same Date identifier must be used in the assignment, the assertion and both occurrences of a repeated operand. -/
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

def assertion : Tokens → Option Tokens
  | .word "assert"::.dot::.word "sameValue"::.lp::ts => some ts
  | _ => none

def overrideBody : Reader Change
  | .word "valueOf"::.gt::.word "function"::.lp::.rp::.lc::ts => do
    let .word "arguments"::.dot::.word "length"::.comma::.decimal 0::.rp::.semi::
      .word "return"::t ← assertion ts | none
    let (v,.semi::.rc::.semi::rest) ← dormant t | none
    return (.value v,rest)
  | .word "toString"::.gt::.word "function"::.lp::.rp::.lc::.word "return"::ts => do
    let (s,.semi::.rc::.semi::rest) ← scalar ts | none
    return (.string s,rest)
  | _ => none

def change (name : String) (ts : Tokens) : Option (Change × Tokens) := do
  if let .word who::.dot::t := ts then
    if name = who then return ← overrideBody t
  return (.none,ts)

def tableBody : Reader Table
  | .rc::.semi::.word "obj"::.lb::.word "DS"::.rb::.gt::.decimal n::.semi::ts => do
    guard (small n)
    return (.empty n,ts)
  | .decimal 8::.colon::.decimal a::.comma::.decimal 9::.colon::.decimal b::.rc::.semi::
    .word "obj"::.lb::.word "DS"::.rb::.gt::.decimal n::.semi::ts => do
    guard (small n && small a && small b)
    return (.numbered a b n,ts)
  | _ => none

def dictionary : Reader (Option Table)
  | .word "var"::.word "obj"::.gt::.lc::ts => do
    let (b,t) ← tableBody ts
    return (some b,t)
  | ts => some (none,ts)

def numberOr (name : String) : Reader (Option Nat)
  | .word id::ts => if id = name then some (none,ts) else none
  | .decimal n::ts => if small n then some (some n,ts) else none
  | _ => none

def wanted : Reader Sum
  | .word "DS"::.sign false::.word "DS"::ts => some (.pair,ts)
  | .word "DS"::.sign false::.text t::ts => some (.suffix t,ts)
  | .decimal x::.sign false::.decimal y::ts => do
    guard (small x && small y)
    return (.addition x y,ts)
  | .decimal n::ts => if small n then some (.natural n,ts) else none
  | _ => none

end JsProof.Test262.DateDefaultRows
