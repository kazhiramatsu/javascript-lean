import Test262StringGlobalRun

/-! The hook can only return a text literal. The output variable must
be a fresh Script name and both comparisons must read that variable. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000

namespace JsProof.Test262.StringGlobal
open TypedArrayBrands (Tokens)
open StringHint.Parser (legal method)
open StringCreation.Parser (tests)
abbrev lexAll := StringCreationScan.lexAll

def read : Tokens → Option Program
  | .word "var" :: .word "toString" :: .gt :: xs => do
    let (.give (.text s),.semi :: .word "var" :: .word n :: .gt ::
      .word "String" :: .lp :: .word "this" :: .rp :: .semi :: ys) ← method xs | none
    guard (legal n && n != "toString")
    let ([.typeOf ty,.compareText true true expected],[]) ← tests n (ys.length+1) ys | none
    return ⟨PrimitiveHome.key n,s,ty,expected⟩
  | _ => none

def parse (ts : Lex.Tokens) := read (ts.map Lex.Token.kind)

end JsProof.Test262.StringGlobal
