import Test262StringIndexHooksSyntax

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.StringIndexHooks
open TypedArrayBrands (Reader Tokens)
open AccessorScripts.Parser (endAssertion)
open Values (Text)

def arguments : Reader Role
  | .lc::t => some (.needle,t)
  | .text s::.comma::.lc::t => some (.offset s,t)
  | _ => none

def callSite (names : Names) : Reader (Text × Role × Hooks)
  | .text s::.dot::.word "indexOf"::.lp::t => do
    let (role,t) ← arguments t
    let (p,.rp::t) ← hooks names 3 {} t | none
    return ((s,role,p),t)
  | _ => none

def index : Reader Int
  | .decimal n::t => do
    guard (n ≤ 9007199254740991)
    return (.ofNat n,t)
  | .sign true::.decimal 1::t => some (-1,t)
  | _ => none

def errorClass (names : Names) (name : String) : Option Want :=
  if name = "TypeError" then some .native
  else if name = names.custom then some .custom else none

def row (names : Names) : Reader Test
  | .word "assert"::.dot::.word "sameValue"::.lp::t => do
    let ((s,r,p),.comma::t) ← callSite names t | none
    let (n,t) ← index t
    return (⟨s,r,p,.index n⟩,← endAssertion t)
  | .word "assert"::.dot::.word "throws"::.lp::.word who::.comma::.word "function"::
      .lp::.rp::.lc::t => do
    let ((s,r,p),.semi::.rc::t) ← callSite names t | none
    return (⟨s,r,p,← errorClass names who⟩,← endAssertion t)
  | _ => none

end JsProof.Test262.StringIndexHooks
