import Test262RegExpPairKeysRun

/-! Use the raw RegExp scanner, which distinguishes pattern escapes
and escaped property identifiers from literal string values. -/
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

open RegExpNameScan (Tokens Reader)
open RegExpMeasured (fromUnits)
open RegExpNameAccess.Parser (endAssert)

def indexedLiteral (s f : Text) : Option Literal := do
  let p ← fromUnits s f
  guard p.rule.indices
  return p

def expression : Reader RegExpMeasured.Expr
  | .literal src flags::.dot::.word "exec"::.lp::.text s::.rp::.dot::.word "indices"::t => do
    return (⟨.exec,← indexedLiteral src flags,s⟩,t)
  | .text s::.dot::.word "match"::.lp::.literal src flags::.rp::.dot::.word "indices"::t => do
    return (⟨.matching,← indexedLiteral src flags,s⟩,t)
  | _ => none

def coord : Reader (Nat × Nat)
  | .lb::.decimal a::.comma::.decimal b::.rb::t => do
    guard (a ≤ 9007199254740991 && b ≤ 9007199254740991)
    return ((a,b),t)
  | _ => none

def group : Reader Text
  | .dot::.word "groups"::.dot::name::t => do
    return (← RegExpNameScan.key name,t)
  | _ => none

def localField (id : String) : Reader Text
  | .word name::t => do
    guard (id == name)
    group t
  | _ => none

def expect (id : String) : Reader Expect
  | .word "assert"::.dot::.word "compareArray"::.lp::.lb::t => do
    let ((a,b),.comma::t) ← coord (.lb::t) | none
    let (k,rest) ← localField id t
    return (.literalFirst k a b,(← endAssert rest).2)
  | .word "assert"::.dot::.word "compareArray"::.lp::t => do
    let (k,.comma::t) ← localField id t | none
    let ((a,b),rest) ← coord t
    return (.literalLast k a b,(← endAssert rest).2)
  | .word "assert"::.dot::.word "sameValue"::.lp::.word "undefined"::.comma::t => do
    let (k,rest) ← localField id t
    return (.missing k,(← endAssert rest).2)
  | _ => none

def literalCall : Reader Single
  | .word "assert"::.dot::.word "compareArray"::.lp::t => do
    let ((a,b),.comma::t) ← coord t | none
    let (expr,t) ← expression t
    let (k,rest) ← group t
    return (⟨expr,.literalFirst k a b⟩,(← endAssert rest).2)
  | _ => none

end JsProof.Test262.RegExpPairKeys
