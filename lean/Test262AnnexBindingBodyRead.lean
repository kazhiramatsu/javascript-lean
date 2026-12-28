import Test262AnnexBindingCases

/-!
Four experiments with exactly ordered initial and final reads. A source assertion targeting the wrong binding, a non-literal initializer or a missing block return cannot be silently replaced by a prediction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexBinding
open JsProof.Test262.Runtime (Tokens Lexeme)
open AnnexEval (Form Home Route Reader Literal branch message)
open AsyncFromSync (take numberToken start)

/-- Assertion arguments are recognized in their given order. Only a
literal optional diagnostic string may follow the expected value. -/
def claim (expression : List Lexeme) : Reader Literal := fun ts => do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp] ts
  let (v,t) ← AnnexEval.literal (← take (expression ++ [.comma]) t)
  pure (v,← take [.rp,.semi] (message t))

def voidBranch : Reader Form := fun ts => do
  let (⟨form,.undef⟩,t) ← branch ts | none
  pure (form,t)

def numeric (lhs : List Lexeme) : Reader Nat := fun ts => do
  let (n,t) ← numberToken (← take (lhs ++ [.eq]) ts)
  pure (n,← take [.semi] t)

def simpleCatch (home : Home) : Reader Program := fun ts => do
  let (a,t) ← claim [.word "f"] ts
  let t ← start "throw" (← take [.word "try",.lc] t)
  let t ← take [.word "null",.semi,.rc,.word "catch",.lp,.word "f",.rp,.lc] t
  let (⟨form,.number n⟩,t) ← branch t | none
  let (b,t) ← claim [.word "typeof",.word "f"] (← take [.rc] t)
  let (c,t) ← claim [.word "f",.lp,.rp] t
  pure (⟨.catchScope home,n,form,[a,b,c]⟩,t)

def scriptLet : Reader Program := fun ts => do
  let (n,t) ← numeric [.word "let",.word "f"] ts
  let (a,t) ← claim [.word "f"] t
  let (form,t) ← voidBranch t
  let (b,t) ← claim [.word "f"] t
  pure (⟨.lexicalScope .global,n,form,[a,b]⟩,t)

def capture (name : String) := take [.word name,.eq,.word "f",.semi]

def procedureLet (a b : Literal) : Reader Program := fun ts => do
  let (n,t) ← numeric [.word "let",.word "f"] ts
  let (form,t) ← voidBranch (← capture "init" t)
  pure (⟨.lexicalScope .caller,n,form,[a,b]⟩,← capture "after" t)

def callArgument (n : Nat) (a b : Literal) : Reader Program := fun ts => do
  let (form,t) ← voidBranch (← capture "init" ts)
  pure (⟨.existingParameter,n,form,[a,b]⟩,← capture "after" t)

def callFresh (a b : Literal) : Reader Program := fun ts => do
  let (n,t) ← numeric [.word "f"] (← capture "init" ts)
  let (form,t) ← voidBranch (← capture "changed" t)
  pure (⟨.freshLocal,n,form,[a,b]⟩,t)

inductive Caller where
  | noCapture (route : Route)
  | lexicalCapture (a b : Literal)
  | parameterized (n : Nat) (a b : Literal)
  | freshCapture (a b : Literal)

def readCode : Caller → Reader Program
  | .noCapture .procedure => simpleCatch .caller
  | .noCapture .direct | .noCapture .indirect => fun ts => scriptLet ts <|> simpleCatch .global ts
  | .lexicalCapture a b => procedureLet a b
  | .parameterized n a b => callArgument n a b
  | .freshCapture a b => callFresh a b

end JsProof.Test262.AnnexBinding
