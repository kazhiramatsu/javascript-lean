import Test262StringSpanCallsSyntax

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.StringSpanCalls
open TypedArrayBrands (Tokens Reader)
open Values (Text Datum)

def expectIndex : Reader Datum
  | .sign true::.decimal 1::t => some (.number (.ofInt (-1)),t)
  | .decimal n::t => do
    guard (n ≤ 9007199254740991)
    return (.number (.ofNat n),t)
  | _ => none

def missing (s : Text) (ts : Tokens) : Option Program := do
  let (d,.rp::.lc::.word "throw"::.word "new"::.word "Test262Error"::.lp::t) ←
    expectIndex ts | none
  let .text _::.sign false::.lp::.text same::.dot::.word "lastIndexOf"::t := t | none
  let [.lp,.rp,.rp,.rp,.semi,.rc] := t | none
  guard (s = same)
  return ⟨.missing s,d⟩

def parse (ts : Lex.Tokens) : Option Program := do
  guard (StringPattern.Parser.restricted ts)
  match ts.map Lex.Token.kind with
  | .word "if"::.lp::.text s::.dot::.word "lastIndexOf"::.lp::.rp::.word "!=="::t =>
    missing s t
  | rest => localCall rest

end JsProof.Test262.StringSpanCalls
