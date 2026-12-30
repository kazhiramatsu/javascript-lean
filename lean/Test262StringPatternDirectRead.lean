import Test262StringPatternDirectSyntax

set_option backward.match.sparseCases false
namespace JsProof.Test262.StringPatternDirect
open StringPattern.Parser (restricted safe)
open StringPatternPair.Parser (init)
open TypedArrayBrands (Tokens)

abbrev lexAll := RegExpScan.lexAll

def source : Tokens → Option Program
  | .word "var"::.word id::.gt::.text s::t => do
    guard (safe id)
    let (x,inv,[.semi]) ← Parser.expression none (.text s::t) | none
    return .declare id x inv
  | ts => do
    let (ref,t) ← init ts
    let ((x,r),u) ← Parser.branch ref t
    return .compare x r (← Parser.tail 12 u)

def parse (ts : Lex.Tokens) : Option Program := do
  guard (restricted ts)
  source (ts.map Lex.Token.kind)

end JsProof.Test262.StringPatternDirect
