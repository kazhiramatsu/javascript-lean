import Test262RegExpMeasuredTerms
import Test262RegExpScan

/-! One optional local declaration in the entire Script. Both calls
through its name must occur immediately after the initializer. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpMeasured
open Objects
open Values (Text Datum)
open Objects.RegExpMeasured (Term Rule)

open TypedArrayBrands (Tokens Reader)
open RegExpDirectional (entries endAssert)

def row (seen : Bool) : Reader (Row × Bool)
  | .word "assert"::.dot::.word "compareArray"::.lp::t => do
    let (e,.comma::.lb::t) ← expr t | none
    let (ds,rest) ← entries t
    return ((⟨e,.plain (.array ds)⟩,seen),← endAssert rest)
  | .word "assert"::.dot::.word "sameValue"::.lp::t => do
    let (e,.comma::.word "null"::t) ← expr t | none
    return ((⟨e,.plain .null⟩,seen),← endAssert t)
  | .word "let"::.word name::.gt::t => do
    guard (!seen && StringPattern.Parser.safe name)
    let (e,.semi::t) ← expr t | none
    let (g,rest) ← saved name t
    return ((⟨e,g⟩,true),rest)
  | _ => none

def rows : Nat → Bool → Tokens → Option Program
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,seen,t => do
    let ((r,next),rest) ← row seen t
    return r :: (← rows fuel next rest)

def parse (ts : Lex.Tokens) := rows ts.length false (ts.map Lex.Token.kind)
abbrev lexAll := RegExpScan.lexAll

end JsProof.Test262.RegExpMeasured
