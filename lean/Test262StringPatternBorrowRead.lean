import Test262StringPatternBorrowSyntax

set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.StringPatternBorrow
open TypedArrayBrands (Tokens Reader)
open StringPattern.Parser (restricted primitive)
open Parser (Scope)

abbrev lexAll := RegExpScan.lexAll

def rhs (n : Scope) : Reader Expected
  | .word "String"::.lp::.word id::.rp::t => do
    guard (n.saved.isSome && n.self == id)
    return (.rendered,t)
  | t => do
    let (d,t) ← primitive t
    return (.constant d,t)

def failure (n : Scope) : Tokens → Option Tokens
  | .rp::.semi::.rc::t => some t
  | .sign false::t => do
    let (_,.rp::.semi::.rc::t) ← Parser.invoked n t | none
    return t
  | _ => none

def row (n : Scope) : Reader Row
  | .word "if"::.lp::t => do
    let ((a,k),.word "!=="::t) ← Parser.invoked n t | none
    let (want,.rp::.lc::.word "throw"::.word "new"::.word "Test262Error"::.lp::.text _::t) ←
      rhs n t | none
    return (⟨a,k,want⟩,← failure n t)
  | _ => none

def rows (n : Scope) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | k+1,t => do
    let (r,t) ← row n t
    return r::(← rows n k t)
  | _,_ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (restricted ts)
  let t := ts.map Lex.Token.kind
  let ((n,x),t) ← Parser.boxed t <|> Parser.numeric t
  let rs ← rows n 12 t
  guard (!rs.isEmpty)
  return ⟨x,n.method,rs⟩

end JsProof.Test262.StringPatternBorrow
