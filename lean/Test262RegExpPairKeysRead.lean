import Test262RegExpPairKeysRows

/-! Reject unsupported receivers, declarations and flags. Every
accepted Script contains at least one observation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpPairKeys
open Objects
open Values (Text Datum)
open StringScripts (World)
open RegExpMeasured (Literal evaluate Evaluated evaluated)
open TopLevel (Env)
open PrimitiveHome (key)

open RegExpNameScan (Tokens)
open StringPattern.Parser (safe)

def parse : Tokens → Option Program
  | .word "let"::.word owner::.gt::.literal src flags::.semi::rest => do
    guard (safe owner && !rest.isEmpty)
    let p ← RegExpMeasured.fromUnits src flags
    return .keys owner p (← collect (keyCheck owner) rest.length rest)
  | .word "let"::.word name::t => do
    guard (safe name)
    return .assigned name (← requests name (t.length+1) (.word name::t))
  | .word "const"::.word owner::.gt::.literal src flags::.semi::
    .word "const"::.word out::.gt::.word rx::.dot::.word "exec"::.lp::.text s::.rp::
    .dot::.word "indices"::.semi::rest => do
    guard (safe owner && safe out && owner != out && owner == rx && !rest.isEmpty)
    let p ← indexedLiteral src flags
    return .constant owner p out s (← collect (expect out) rest.length rest)
  | ts => do
    guard (!ts.isEmpty)
    return .inlinePairs (← collect literalCall ts.length ts)

abbrev lexAll := RegExpNameScan.lexAll

end JsProof.Test262.RegExpPairKeys
