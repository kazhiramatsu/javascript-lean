import Test262DateDefaultRowsTerms

/-! Every nested helper is hoisted in allTests. Reject collisions, shadowing of the protocol, extra calls, arguments, and unused trailing code. -/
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

def nextSection (used : List String) : Tokens → Option (Section × List String × Tokens)
  | .word "function"::.word name::.lp::.rp::.lc::ts => do
    guard (testName name && !used.contains name)
    let (x,.rc::.word ref::.lp::.rp::.semi::rest) ← readFrame (some name) ts | none
    guard (ref = name)
    return (x,name::used,rest)
  | ts => do
    let (x,rest) ← readFrame none ts
    return (x,used,rest)

def ending : Tokens → Bool
  | [.word "allTests",.lp,.word "Date",.rp,.semi,
    .word "allTests",.lp,.word "$262",.dot,.word "createRealm",.lp,.rp,.dot,.word "global",
    .dot,.word "Date",.rp,.semi] => true
  | _ => false

def groups : Nat → List String → Tokens → Option Program
  | _,_,.rc::ts => if ending ts then some [] else none
  | n+1,used,ts => do
    let (x,next,rest) ← nextSection used ts
    return x::(← groups n next rest)
  | _,_,_ => none

end JsProof.Test262.DateDefaultRows
