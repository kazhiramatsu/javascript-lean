import Test262StringNestedSpanSyntax

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.StringNestedSpan
open TypedArrayBrands (Tokens)

def finish (a b : Nat) : Context → Tokens → Option Input
  | .borrowed _,[] => some (.borrowed a)
  | .captured obj x n v,[.word "var",.word z,.semi] => do
    guard (localName z && z != obj && z != x)
    return .localCall n v a b z
  | _,_ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (StringPattern.Parser.restricted ts)
  let (ctx,.word "if"::.lp::t) ← start (ts.map Lex.Token.kind) | none
  let (args,.word "!=="::.text expected::.rp::.lc::.word "throw"::.word "new"::
    .word "Test262Error"::.lp::.text _::.sign false::t) ← call ctx t | none
  let (again,.rp::.semi::.rc::t) ← call ctx t | none
  guard (args == again)
  return ⟨← finish args.1 args.2 ctx t,expected⟩

end JsProof.Test262.StringNestedSpan
