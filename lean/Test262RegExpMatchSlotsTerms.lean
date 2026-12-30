import Test262RegExpMatchSlotsRun

/-! Syntax of three lexical declarations, a length check, pair
comparisons and captured substrings. Restrict array access to exact
canonical small indices and reject shadowed helper references. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpMatchSlots
open Objects
open Values (Text Datum)
open StringScripts (World State proto getter)
open RegExpMeasured (Literal evaluate Evaluated evaluated)
open TopLevel (Env)
open PrimitiveHome (key)

open TypedArrayBrands (Tokens Reader)
open RegExpResultProbe (safe)
open RegExpDirectional (endAssert)

def input : Reader Input
  | .word "let"::.word subject::.gt::.text s::.semi::
    .word "let"::.word result::.gt::.word src::.dot::.word "exec"::.lp::.word arg::.rp::.semi::
    .word "let"::.word pairs::.gt::.word owner::.dot::.word "indices"::.semi::t => do
    guard (safe subject && safe result && safe pairs && subject != result && subject != pairs &&
      result != pairs && subject == arg && result == owner &&
      ![subject,result,pairs].contains "verifyProperty")
    let p ← RegExpMeasured.literal src
    guard p.rule.indices
    return (⟨subject,result,pairs,s,p⟩,t)
  | _ => none

def index (name : String) : Reader Nat
  | .word id::.lb::.decimal i::.rb::t => do
    guard (id == name && i < Arrays.maxLength)
    return (i,t)
  | _ => none

def pair (x : Input) (ts : Tokens) : Option (Action × Tokens) := do
  let (row,.comma::.lb::.decimal a::.comma::.decimal b::.rb::rest) ← index x.pairs ts | none
  guard (a ≤ 9007199254740991 && b ≤ 9007199254740991)
  return (.pair row a b,← endAssert rest)

def matchSlice (x : Input) (ts : Tokens) : Option (Action × Tokens) := do
  let (n,.lb::.decimal 0::.rb::.comma::t) ← index x.pairs ts | none
  let (m,.lb::.decimal 1::.rb::.rp::.comma::t) ← index x.pairs t | none
  let (k,rest) ← index x.result t
  guard (n == m && n == k)
  return (.slice n,← endAssert rest)

def sameValue (x : Input) : Reader Action
  | .word left::.dot::.word "length"::.comma::.word right::.dot::.word "length"::t => do
    guard (left == x.pairs && right == x.result)
    return (.size,← endAssert t)
  | .word ref::.dot::.word "slice"::.lp::t => do
    guard (ref == x.subject)
    matchSlice x t
  | _ => none


end JsProof.Test262.RegExpMatchSlots
