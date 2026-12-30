import Test262StringArrayIndexRun

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.StringArrayIndex
open TypedArrayBrands (Tokens Reader)
open Values (Text)

abbrev lexAll := RegExpScan.lexAll

def elementsAfter : Tokens → Option (List Text × Tokens)
  | .rp::.semi::t => some ([],t)
  | .comma::.text s::t => do
    let (ss,rest) ← elementsAfter t
    return (s::ss,rest)
  | _ => none

def dir : String → Option Direction
  | "indexOf" => some .first
  | "lastIndexOf" => some .last
  | _ => none

def call (id : String) : Reader (Direction × Text)
  | .word base::.dot::.word field::.lp::.text s::.rp::t => do
    guard (base = id)
    return ((← dir field,s),t)
  | _ => none

def expected : Reader (Option Nat)
  | .sign true::.decimal 1::t => some (none,t)
  | .decimal n::t => do
    guard (n < 4294967295)
    return (some n,t)
  | _ => none

def row (id : String) : Reader Test
  | .word "if"::.lp::t => do
    let (q,.word "!=="::t) ← call id t | none
    let (n,.rp::.lc::.word "throw"::.word "new"::.word "Test262Error"::.lp::
      .text _::.sign false::t) ← expected t | none
    let (copy,.rp::.semi::.rc::t) ← call id t | none
    guard (q = copy)
    return (⟨q.1,q.2,n⟩,t)
  | _ => none

end JsProof.Test262.StringArrayIndex
