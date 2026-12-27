import Test262AsyncFromSyncSyntax

/-!
Do not turn a decimal literal following a question mark into an
optional access. The profile does not admit conditional expressions
or comparison operators other than a single less-than or greater-than.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Optional
open JsProof.Test262.Runtime (Lexeme Tokens)
open JsProof.Test262.Runtime.Lex (Part)

def link := Lexeme.word "?."

def piece (line : Bool) : Char → List Char → Option (Part × List Char)
  | '?','.'::c::cs => if digit c then none else some (.symbol link,c::cs)
  | '<','!'::_ | '<','='::_ | '>','='::_ | '>','>'::_ | '<','<'::_ => none
  | '<',cs => some (.symbol (.word "<"),cs)
  | '>',cs => some (.symbol (.word ">"),cs)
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
  | none => JsProof.reject "optional" "unsupported optional iteration token"

theorem no_digit {c : Char} (number : digit c = true) (line : Bool) (cs : List Char) :
    piece line '?' ('.'::c::cs) = none := by rw [piece,number]; rfl

end JsProof.Test262.Optional
