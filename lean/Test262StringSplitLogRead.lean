import Test262StringSplitLogRun

/-! Closed concise methods. Both writes and the final join must resolve
to the same global. No metadata is used to infer the callback order. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 25000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.StringSplitLog
open Objects
open Values (Text Datum Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open StringSplitInputs (global Allocated allocate allocated)
open StringSplit (splitKey splitFn)
open StringSplitOrder (uint)

abbrev lexAll := RegExpArrowScan.lexAll

def method (name expectedKey : String) : Reader Text
  | .lc::.word k::.lp::.rp::.lc::.word x::.dot::.word "push"::.lp::.text note::.rp::
    .semi::.word "return"::ts => do
    guard (name = x ∧ expectedKey = k)
    return (note,ts)
  | _ => none

def assertion (name : String) : Tokens → Option (Text × Text)
  | [.word "assert",.dot,.word "sameValue",.lp,.word x,.dot,.word "join",.lp,.text glue,
      .rp,.comma,.text expected,.rp,.semi] => do
    guard (x = name)
    return (glue,expected)
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let .word "var"::.word n::.gt::.lb::.rb::.semi::.text s::.dot::.word "split"::.lp::xs :=
    ts.map Lex.Token.kind | none
  guard (RegExpSymbolCall.fresh [] n)
  let (a,.text delimiter::.semi::.rc::.rc::.comma::xs) ← method n "toString" xs | none
  let (b,.decimal limit::.semi::.rc::.rc::.rp::.semi::xs) ← method n "valueOf" xs | none
  guard (limit ≤ 9007199254740991)
  let (glue,expected) ← assertion n xs
  return ⟨n,s,a,delimiter,b,limit,glue,expected⟩

end JsProof.Test262.StringSplitLog
