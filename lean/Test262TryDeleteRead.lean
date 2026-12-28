import Test262TryDeleteExecution
import Test262ForInGuardLex

/-!
Read every comparison, throw, block and catch, even the unreachable sentinel throws. This restricted grammar admits only unqualified non-strict deletion of the catch variable.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryDelete
open AsyncFromSync (Tokens take start textToken)
open ForInGuard (testError ne)
open JsProof.Values (Text)

abbrev lex := ForInGuard.lex

def protectedThrow (ts : Tokens) : Option (Text × Tokens) := do
  let (v,ts) ← textToken (← start "throw" (← take [.word "try",.lc] ts))
  let ts ← testError [] (← take [.semi] ts)
  pure (v,← take [.rc,.word "catch",.lp,.word "e",.rp,.lc] ts)

def parse (ts : Tokens) : Option Program := do
  let (first,ts) ← protectedThrow ts
  let ts ← testError [] (← take [.word "if",.lp,.word "delete",.word "e",.rp,.lc] ts)
  let (want,ts) ← textToken (← take [.rc,.word "if",.lp,.word "e",ne] ts)
  let ts ← testError [.plus,.word "e"] (← take [.rp,.lc] ts)
  let (second,ts) ← protectedThrow (← take [.rc,.rc] ts)
  let ts ← testError [] (← take [.rc,.word "try",.lc,.word "e",.semi] ts)
  let [] ← take [.rc,.word "catch",.lp,.word "err",.rp,.lc,.rc] ts | none
  pure ⟨first,want,second⟩

end JsProof.Test262.TryDelete
