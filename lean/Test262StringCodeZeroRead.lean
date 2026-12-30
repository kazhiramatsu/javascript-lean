import Test262StringCodeZeroRun
import Test262StringCodeScan

/-! The division branch parses its own input. No permission to
reuse the preceding call follows from the diagnostic text. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.StringCodeZero
open TypedArrayBrands (Reader Tokens)

abbrev lexAll := StringCodeScan.lexAll

def input : Reader Input
  | .word "Number"::.dot::.word "NaN"::t => some (.number .nan,t)
  | .word "Number"::.lp::.text s::.rp::t => some (.cast s,t)
  | ts => do
    let (.number x,t) ← BoxedMethod.Parser.literal ts | none
    return (.number x,t)

def projection : Reader Input
  | .word "String"::.dot::.word "fromCharCode"::.lp::t => do
    let (x,.rp::.dot::.word "charCodeAt"::.lp::.decimal 0::.rp::t) ← input t | none
    return (x,t)
  | _ => none

def diagnostic : Tokens → Option Tokens
  | .rp::.lc::.word "throw"::.word "new"::.word "Test262Error"::.lp::.text _::.rp::.semi::.rc::t =>
    some t
  | .rp::.lc::.word "throw"::.word "new"::.word "Test262Error"::.lp::.text _::.sign false::.lp::t => do
    let (_,.rp::.rp::.semi::.rc::t) ← projection t | none
    return t
  | _ => none

def row : Reader Row
  | .word "if"::.lp::t => do
    let (a,.word "!=="::.sign false::.decimal 0::t) ← projection t | none
    let .word "else"::.word "if"::.lp::.decimal 1::.word "/"::t ← diagnostic t | none
    let (b,.word "!=="::t) ← projection t | none
    let (.number inf,t) ← BoxedMethod.Parser.literal t | none
    guard (inf = .posInfinity ∨ inf = .negInfinity)
    return (⟨a,b,inf⟩,← diagnostic t)
  | _ => none

def program : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (r,t) ← row t
    return r :: (← program n t)

def parse (ts : Lex.Tokens) : Option Program := do
  guard (StringCodes.restricted ts && !ts.isEmpty)
  program 16 (ts.map Lex.Token.kind)

end JsProof.Test262.StringCodeZero
