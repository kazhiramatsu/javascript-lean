import Test262StringIntrinsicCallRun

/-! Immediate calls only. A valid rejection test wraps exactly one
call in a thunk and has no statements after the attempted call. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 21000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.StringIntrinsicCall
open Objects StringHome
open StringMethod (Expected Observed)
open TypedArrayBrands (Reader Tokens)

abbrev lexAll := DataViewNumericScan.lexAll

def input : Reader Input
  | .lc::.rc::ts => some (.empty,ts)
  | .lb::ts => do
    let (items,tail) ← StringMethod.Parser.array ts.length ts
    return (.value (.array items),tail)
  | .word "new"::.word "String"::.lp::.rp::ts => some (.value (.boxed []),ts)
  | .word "new"::.word "String"::.lp::.text s::.rp::ts => some (.value (.boxed s),ts)
  | .word "Symbol"::.lp::.rp::ts => some (.value (.symbol none),ts)
  | .word "Symbol"::.lp::.text s::.rp::ts => some (.value (.symbol (some s)),ts)
  | ts => do
    let (d,tail) ← BoxedMethod.Parser.literal ts
    return (.value (.primitive d),tail)

def method : Reader (Member × Input)
  | .word "String"::.dot::.word "prototype"::.dot::.word name::.dot::.word "call"::.lp::xs => do
    let (arg,.rp::ts) ← input xs | none
    return ((← StringMethod.Parser.member name,arg),ts)
  | _ => none

def test : Reader Row
  | .word "assert"::.dot::.word "sameValue"::.lp::xs => do
    let ((m,arg),.comma::.text s::.rp::.semi::ts) ← method xs | none
    return (⟨m,arg,.text s⟩,ts)
  | .word "assert"::.dot::.word "throws"::.lp::.word "TypeError"::.comma::
    .word "function"::.lp::.rp::.lc::xs => do
    let ((m,arg),.semi::.rc::.rp::.semi::ts) ← method xs | none
    return (⟨m,arg,.typeError .current⟩,ts)
  | _ => none

def tests : Nat → Tokens → Option Program
  | _,[] => some []
  | n+1,xs => do
    let (a,ts) ← test xs
    return a :: (← tests n ts)
  | _,_ => none

def parse (ts : Lex.Tokens) : Option Program := do
  let x::xs ← tests ts.length (ts.map Lex.Token.kind) | none
  return x::xs

end JsProof.Test262.StringIntrinsicCall
