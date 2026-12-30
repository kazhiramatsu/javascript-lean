import Test262RegExpResultProbeTerms
import Test262RegExpArrowScan

/-! Reject a line break before postfix ++, including one inside
a comment. No other statement follows the destructive helper here. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpResultProbe
open Objects
open Values (Text Datum)
open StringScripts (World State proto getter)
open RegExpMeasured (Literal evaluate Evaluated evaluated)
open TopLevel (Env)
open PrimitiveHome (key)

open TypedArrayBrands (Tokens)
open Assignments (ascii)

def body : Tokens → Option Program
  | .word "const"::.word owner::.gt::.word src::.semi::.word "const"::.word name::.gt::
    .word rx::.dot::.word "exec"::.lp::.text s::.rp::.dot::.word "indices"::.semi::t => do
    guard (safe owner && safe name && owner != name && owner == rx)
    let p ← RegExpMeasured.literal src
    guard p.rule.indices
    let ((k,f),[]) ← assertion name t | none
    guard (k == ascii "groups")
    return .fixed owner p name s k f
  | t => do
    let (m,[]) ← watched t | none
    return .watch m

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  body (ts.map Lex.Token.kind)

abbrev lexAll := RegExpScan.lexAll

end JsProof.Test262.RegExpResultProbe
