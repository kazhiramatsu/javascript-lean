import Test262AsyncPromiseMixedSyntax

/-!
Decimal integer literals and string literals share the PromiseMethod lexer. Only the operators with matching observers are exposed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseMixed
open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (take sameLine)

abbrev Tokens := Runtime.Tokens
abbrev Reader (α : Type) := PromiseMethod.Reader α
abbrev lexAll := PromiseMethod.lexAll

def arrow (xs : List Lexeme) (ts : Tokens) : Option Tokens := do
  guard (sameLine ts)
  take (.arrow :: xs) ts

def literal : Reader Atom
  | ⟨.number n,_⟩ :: rest => some (.number n,rest)
  | ⟨.str text,_⟩ :: rest => some (.text text,rest)
  | _ => none

def same (lhs : List Lexeme) : Tokens → Option Tokens :=
  take ([.word "assert",.dot,.word "sameValue",.lp] ++ lhs ++ [.comma])

def host : Tokens → Option Tokens :=
  take [.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp,.semi]

def op : Reader AsyncPromiseIter.Op
  | ⟨.word "any",_⟩ :: tail => some (.any,tail)
  | ⟨.word "allSettled",_⟩ :: tail => some (.allSettled,tail)
  | ⟨.word "race",_⟩ :: tail => some (.race,tail)
  | _ => none

end JsProof.Test262.AsyncPromiseMixed
