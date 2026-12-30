import Test262RegExpMatchDepthQueries

/-! Parse the entire Script. No expression outside a group block
can read or shadow its binding. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpMatchDepth
open Objects
open Values (Text Datum)
open StringScripts (World State proto getter)
open RegExpMeasured (Literal evaluate Evaluated evaluated)
open TopLevel (Env)
open PrimitiveHome (key)

open TypedArrayBrands (Reader Tokens)

def assertion : Reader Row
  | .word "deepEqual"::.lp::.lb::t => nested t
  | .word "sameValue"::.lp::t => lengthAssertion t
  | .word "compareArray"::.lp::t => compareInline t
  | _ => none

def rows : Nat → Bool → Tokens → Option Program
  | _,_,[] => some []
  | n+1,available,.word "assert"::.dot::t => do
    let (r,rest) ← assertion t
    return r :: (← rows n available rest)
  | n+1,true,.word "let"::.word name::.gt::t => do
    let (r,rest) ← declaration name t
    return r :: (← rows n false rest)
  | _,_,_ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (!ts.isEmpty)
  rows ts.length true (ts.map Lex.Token.kind)

abbrev lexAll := RegExpUnicodeScan.lexAll


end JsProof.Test262.RegExpMatchDepth
