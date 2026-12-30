import Test262StringReplacePlainSyntax

set_option backward.match.sparseCases false
set_option maxRecDepth 26000
namespace JsProof.Test262.StringReplacePlain
open TypedArrayBrands (Tokens)
open Parser (Binding Ref callback)
open StringPattern.Parser (restricted)

abbrev lexAll := RegExpScan.lexAll

def message (env : Binding) : Tokens → Option (Option Ref × Tokens)
  | .rp::.semi::.rc::t => some (none,t)
  | .sign false::t => do
    let (_,_,ref,.rp::.semi::.rc::t) ← Parser.expression env t | none
    return (some ref,t)
  | _ => none

def resolve : Ref → Tokens → Option Replacement
  | .immediate r,[] => some r
  | .localName x,[.word "var",.word id,.semi] =>
    if x = id then some (.hoisted id) else none
  | .localName x,.word "function"::.word id::t => do
    guard (x = id)
    let (b,u) ← callback t
    match u with
    | [] | [.semi] => return .named id b
    | _ => none
  | _,_ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (restricted ts)
  let (env,.word "if"::.lp::t) ← Parser.binding (ts.map Lex.Token.kind) | none
  let (base,q,r,.word "!=="::.text want::.rp::.lc::.word "throw"::.word "new"::
    .word "Test262Error"::.lp::.text _::t) ← Parser.expression env t | none
  let (display,tail) ← message env t
  if let some (.localName id) := display then
    let .localName actual := r | none
    guard (id = actual)
  return ⟨base,q,← resolve r tail,want⟩

end JsProof.Test262.StringReplacePlain
