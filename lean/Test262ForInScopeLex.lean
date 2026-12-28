import Test262ForInScopeProgram

/-!
Extend the shared scanner only for logical OR. Preserve the
line-terminator flag for the closure's return statement.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInScope
open JsProof.Test262.Runtime (Lexeme Tokens)
open JsProof.Test262.Runtime.Lex (Part)

def piece (line : Bool) : Char → List Char → Option (Part × List Char)
  | '|','|'::'='::_ => none
  | '|','|'::cs => some (.symbol (.word "||"),cs)
  | c,cs => Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c :: cs => do
    let (part,tail) ← piece line c cs
    let rest ← scan n part.after tail
    pure (part.emit line rest)

def lex (body : String) : JsProof.Result Tokens :=
  let cs := bytes body
  match scan (cs.length+1) false cs with
  | some tokens => .ok tokens
  | none => JsProof.reject "forInScope" "unsupported lexical iteration token"

theorem no_assign (line : Bool) (cs : List Char) :
    piece line '|' ('|'::'='::cs) = none := rfl

end JsProof.Test262.ForInScope
