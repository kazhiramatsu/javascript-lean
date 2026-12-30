import Test262StringSplitTaggedRun

/-! Ordinary own-method or Math namespace receiver, followed by
three assertions about the same result. No alias can shadow Array. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.StringSplitTagged
open TypedArrayBrands (Tokens Reader)
open StringPattern.Parser (safe restricted)
open Values (Text)

abbrev lexAll := RegExpScan.lexAll

def input : Reader Input
  | .word "Math"::.semi::t => some (.math,t)
  | .lc::.word "toString"::.colon::.word "function"::.lp::.rp::.lc::.word "return"::
      .text s::.semi::.rc::.rc::.semi::t => some (.method s,t)
  | _ => none

def assertion (out : String) : Tokens → Option Tokens
  | .word "assert"::.dot::.word "sameValue"::.lp::.word name::t =>
    if name == out then some t else none
  | _ => none

def close : Tokens → Option Tokens
  | .rp::.semi::t | .comma::.text _::.rp::.semi::t => some t
  | _ => none

def projection : Reader View
  | .dot::.word "substring"::.lp::.decimal i::.comma::.decimal j::.rp::t => do
    guard (i ≤ 9007199254740991 && j ≤ 9007199254740991)
    return (.part i j,t)
  | t => some (.original,t)

def parse (ts : Lex.Tokens) : Option Program := do
  guard (restricted ts)
  let .word "var"::.word self::.gt::t := ts.map Lex.Token.kind | none
  let (receiver,.word owner::.dot::.word "split"::.gt::.word "String"::.dot::
    .word "prototype"::.dot::.word "split"::.semi::.word "var"::.word out::.gt::
    .word base::.dot::.word "split"::.lp::.rp::.semi::t) ← input t | none
  guard (safe self && safe out && out != self && self == owner && self == base)
  let .dot::.word "constructor"::.comma::.word "Array"::t ← assertion out t | none
  let .dot::.word "length"::.comma::.decimal n::t ← assertion out (← close t) | none
  guard (n ≤ 9007199254740991)
  let .lb::.decimal 0::.rb::t ← assertion out (← close t) | none
  let (view,.comma::.text want::u) ← projection t | none
  let [] ← close u | none
  return ⟨receiver,n,view,want⟩

end JsProof.Test262.StringSplitTagged
