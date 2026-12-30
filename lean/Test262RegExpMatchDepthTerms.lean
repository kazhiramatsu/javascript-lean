import Test262RegExpMatchDepthRun

/-! Read pair literals and closed operands, retaining the actual UTF-16
literal on which the pattern is evaluated. A pair contains two exact
nonnegative integers. Dense expected arrays have no elisions. -/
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
open RegExpDirectional (endAssert)

def expr : Reader RegExpMeasured.Expr
  | .text s::.dot::.word "match"::.lp::.word src::.rp::t => do
    return (← call .matching src s,t)
  | .word src::.dot::.word "exec"::.lp::.text s::.rp::t => do
    return (← call .exec src s,t)
  | _ => none

def indexed (ts : Tokens) : Option (RegExpMeasured.Expr × Tokens) := do
  let (e,.dot::.word "indices"::rest) ← expr ts | none
  guard e.pattern.rule.indices
  return (e,rest)

def coords : Reader (Nat × Nat)
  | .lb::.decimal x::.comma::.decimal y::.rb::t => do
    guard (x ≤ 9007199254740991 && y ≤ 9007199254740991)
    return ((x,y),t)
  | _ => none

def elem : Reader (Option (Nat × Nat))
  | .word "undefined"::t => some (none,t)
  | t => do
    let (span,r) ← coords t
    return (some span,r)

def list : Nat → Reader Expected
  | _,.rb::t => some ([],t)
  | n+1,t => do
    let (q,r) ← elem t
    match r with
    | .comma::r =>
      let (qs,rest) ← list n r
      return (q::qs,rest)
    | .rb::r => return ([q],r)
    | _ => none
  | _,_ => none

def nested (t : Tokens) : Option (Row × Tokens) := do
  let (qs,.comma::t) ← list t.length t | none
  let (e,rest) ← indexed t
  return (.nested qs e,← endAssert rest)

def receiver : Reader Operand
  | .text s::.dot::.word "length"::t => some (.direct s,t)
  | t => do
    let (e,.lb::.decimal n::.rb::.dot::.word "length"::r) ← expr t | none
    guard (n < Arrays.maxLength)
    return (.captured e n,r)

def lengthAssertion : Reader Row
  | .decimal n::.comma::t => do
    let (a,rest) ← receiver t
    guard (n ≤ 9007199254740991)
    return (.size a n,← endAssert rest)
  | t => do
    let (a,.comma::.decimal n::rest) ← receiver t | none
    guard (n ≤ 9007199254740991)
    return (.size a n,← endAssert rest)


end JsProof.Test262.RegExpMatchDepth
