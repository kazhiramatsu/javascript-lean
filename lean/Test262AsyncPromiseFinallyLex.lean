import Test262AsyncPromiseFinallySyntax

/-!
Read the complete Script with PromiseMethod's exact tokens. Require an intact line before every arrow and after return or throw. The bindings and delegation receiver are fixed, with only the explicit helper profile admitting isConstructor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseFinally
open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (take sameLine message)

abbrev Tokens := Runtime.Tokens
abbrev Reader (α : Type) := PromiseMethod.Reader α
abbrev lexAll := PromiseMethod.lexAll

def narrow (xs : List Lexeme) (ts : Tokens) : Option Tokens := do
  guard (sameLine ts)
  take xs ts

def arrow (xs : List Lexeme) (ts : Tokens) := narrow (.arrow :: xs) ts

def same (lhs : List Lexeme) (ts : Tokens) : Option Tokens := do
  take ([.word "assert",.dot,.word "sameValue",.lp] ++ lhs ++ [.comma]) ts

def sameNumber (lhs : List Lexeme) : Reader Nat := fun ts => do
  let ⟨.number n,_⟩ :: rest ← same lhs ts | none
  return (n,← message rest)

def sameName (lhs : List Lexeme) : Reader Values.Text := fun ts => do
  let ⟨.str name,_⟩ :: rest ← same lhs ts | none
  return (name,← message rest)

def host (ts : Tokens) :=
  take [.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp,.semi] ts

def firstArm (reject : Bool) (ts : Tokens) : Option Tokens := do
  if !reject then return ts
  let ts ← arrow [.lc,.word "throw"] (← take [.word "value"] ts)
  let ⟨.str _,_⟩ :: ts ← narrow [.word "new",.word "Test262Error",.lp] ts | none
  take [.plus,.word "value",.rp,.semi,.rc,.comma] ts

def observerArrow (reject : Bool) (ts : Tokens) : Option Tokens := do
  let ts ← firstArm reject (← take [.dot,.word "then",.lp] ts)
  arrow [.lc] (← take [.lp,.rp] ts)

def thenOverride (both : Bool) (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "var",.word "then",.eq,.word "Promise",.dot,.word "prototype",.dot,
    .word "then",.semi,.word "Promise",.dot,.word "prototype",.dot,.word "then",.eq,
    .word "function",.lp,.word "resolve"] ts
  let more := if both then [Lexeme.comma,.word "reject"] else []
  take (more ++ [.rp,.lc]) ts

def thenReturn (both : Bool) (ts : Tokens) : Option Tokens := do
  let ts ← narrow [.word "then",.dot,.word "call",.lp,.word "this",.comma,.word "resolve"]
    (← take [.word "return"] ts)
  let more := if both then [Lexeme.comma,.word "reject"] else []
  take (more ++ [.rp,.semi,.rc,.semi]) ts

def constructorChecks (name : String) (ts : Tokens) : Option Tokens := do
  let ts ← same [.word "isConstructor",.lp,.word name,.rp] ts
  let ts ← message (← take [.word "false"] ts)
  let ts ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.lp,.rp] ts
  message (← arrow [.lc,.word "new",.word name,.lp,.rp,.semi,.rc] ts)

end JsProof.Test262.AsyncPromiseFinally
