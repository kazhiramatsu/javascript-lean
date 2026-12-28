import Test262RegExpAttributesSyntax

/-! A closed sequence of declarations, property operations and calls.
The body must contain a symbolic invocation and a checked observation.
No standalone invocation of a getter closure is admitted. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpAttributes
abbrev lexAll := RegExpScan.lexAll

namespace Parser
open TypedArrayBrands (Tokens Reader)

def named (ts : Tokens) : Option (Statement × Tokens) := do
  let (s,tail) ← RegExpClosures.Parser.statement label ts
  match s with
  | .helper .. | .binding _ (.function _) => none
  | _ => return (.standard s,tail)

def one (ts : Tokens) := modify ts <|> compare ts <|> named ts

def read : Nat → Tokens → Option Program
  | _,[] => some []
  | n+1,xs => do
    let (s,tail) ← one xs
    return s :: (← read n tail)
  | _,_ => none

def methodCall : Statement → Bool
  | .same .. | .standard (.use ..) => true
  | _ => false

def assertion : Statement → Bool
  | .same .. | .typeOf .. => true
  | .standard s => RegExpClosures.Parser.asserts [s]
  | _ => false

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  guard (ts.all RegExpExecArguments.Parser.permitted)
  let p ← Parser.read ts.length (ts.map Lex.Token.kind)
  guard (p.any Parser.methodCall && p.any Parser.assertion)
  return p

end JsProof.Test262.RegExpAttributes
