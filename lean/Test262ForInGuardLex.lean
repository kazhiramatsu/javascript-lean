import Test262ForInScopeLex

/-!
The legacy guards use !==, logical disjunction, logical conjunction
and bitwise conjunction. No corresponding assignment operator is
admitted. A failing branch must throw the harness exception with its
message and an explicitly consumed optional suffix.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInGuard
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken)
open GeneratorMeta (ascii)
open JsProof.Test262.Runtime.Lex (Part)

def ne := Lexeme.word "!=="
def bitAnd := Lexeme.word "&"

def piece (line : Bool) : Char → List Char → Option (Part × List Char)
  | '!','='::'='::cs => some (.symbol ne,cs)
  | '&','&'::cs => Runtime.Lex.read false line '&' ('&'::cs)
  | '&','='::_ => none
  | '&',cs => some (.symbol bitAnd,cs)
  | c,cs => ForInScope.piece line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c :: cs => do
    let (part,tail) ← piece line c cs
    let rest ← scan n part.after tail
    pure (part.emit line rest)

def lex (source : String) : JsProof.Result Tokens :=
  let cs := bytes source
  match scan (cs.length+1) false cs with
  | some tokens => .ok tokens
  | none => JsProof.reject "forInGuard" "unsupported guarded loop token"

def testError (suffix : List Lexeme) (ts : Tokens) : Option Tokens := do
  let ts ← tight (← take [.word "throw"] ts)
  let (_,ts) ← textToken (← take [.word "new",.word "Test262Error",.lp] ts)
  take (suffix ++ [.rp,.semi]) ts

theorem bit_and (line : Bool) (cs : List Char) :
    piece line '&' ('='::cs) = none ∧ piece line '&' ('&'::'='::cs) = none :=
  ⟨rfl,rfl⟩

theorem inequality (line : Bool) (cs : List Char) :
    piece line '!' ('='::'='::cs) = some (.symbol ne,cs) := rfl

end JsProof.Test262.ForInGuard
