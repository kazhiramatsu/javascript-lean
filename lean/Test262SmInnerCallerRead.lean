import Test262SmGeneratorSyntaxGoal

/-!
Two immediate calls with simple parameters and no await. A missing semicolon before the second parenthesis would change the expression, so ASI cannot separate them.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmInnerCaller
open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take tight finish)

abbrev lex := SmGeneratorSyntax.lex

structure Program where
  first : Bool
  second : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

-- Only literal, unescaped Use Strict Directives are recognized. Handing
-- the line terminator to 'finish' also handles ASI before a following var.
def invocation (ts : Tokens) : Option (Bool × Tokens) := do
  let ts ← tight (← take [.lp,.word "async"] ts)
  let ts ← take [.word "function",.word "f",.lp,.rp,.lc] ts
  let (directive,ts) ← match take [SmGeneratorSyntax.directive] ts with
    | some rest => do pure (true,← finish rest)
    | none => pure (false,ts)
  let ts ← finish (← take [.word "var",.word "inner",.eq,.word "g",.lp,.rp] ts)
  let ts ← finish (← take [.word "assert",.dot,.word "sameValue",.lp,
      .word "inner",.comma,.word "null",.rp] ts)
  let ts ← take [.rc,.rp,.lp,.rp] ts
  pure (directive,← finish ts)

def parse (ts : Tokens) : Option Program := do
  let ts ← tight (← take [.word "function",.word "g",.lp,.rp,.lc,.word "return"] ts)
  let ts ← finish (← take [.word "g",.dot,.word "caller"] ts)
  let (a,ts) ← invocation (← take [.rc] ts)
  let (b,[]) ← invocation ts | none
  pure ⟨a,b⟩

end JsProof.Test262.SmInnerCaller
