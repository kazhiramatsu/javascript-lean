import Test262ForOfAssignRead

/-!
Require both iterator methods, a throwing property setter, the exact
head and all three observations. The next result and the head must both
use the array shape or both use the scalar shape.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Target
open JsProof.Test262.Runtime (Lexeme)
open AsyncFromSync (take tight)
open GeneratorMeta (ascii)

def receiverSetup (ts : Tokens) : Option Tokens := do
  let ts ← initializeVar "callCount" (.number 0) ts
  let ts ← initializeVar "iterationCount" (.number 0) ts
  let ts ← take [.word "var",.word "iterable",.eq,.lc,.rc,.semi,
    .word "var",.word "x",.eq,.lc,.word "set",.word "attr",.lp,.word "_",.rp,
    .lc,.word "throw"] ts
  take [.word "new",.word "Test262Error",.lp,.rp,.semi,.rc,.rc,.semi] (← tight ts)

def factory (ts : Tokens) : Option (Bool × Scalar × Tokens) := do
  let ts ← take [.word "iterable",.lb,.word "Symbol",.dot,.word "iterator",.rb,.eq,
    .word "function",.lp,.rp,.lc,.word "return"] ts
  let ts ← take [.lc,.word "next",.colon,.word "function",.lp,.rp,.lc,.word "return"] (← tight ts)
  let ts ← take [.lc,.word "done",.colon,.word "false",.comma,.word "value",.colon]
    (← tight ts)
  let nested := take [.lb] ts
  let (x,ts) ← Completions.literal (nested.getD ts)
  let ts ← if nested.isSome then take [.rb] ts else some ts
  let ts ← take [.rc,.semi,.rc,.comma,.word "return",.colon,.word "function",.lp,.rp,.lc] ts
  let ts ← take [.rc,.rc,.rc,.semi] (← addOne "callCount" ts)
  pure (nested.isSome,x,ts)

def label (n msg : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let (count,ts) ← smallNumber (← take (Completions.same ++ [.word n,.comma]) ts)
  pure (count,← take [.comma,.str (ascii msg),.rp,.semi] ts)

def setterRead (ts : Tokens) : Option Program := do
  let (nested,x,ts) ← factory (← receiverSetup ts)
  let ts ← take [.word "assert",.dot,.word "throws",.lp,.word "Test262Error",.comma,
    .word "function",.lp,.rp,.lc,.word "for",.lp] ts
  let target := [Lexeme.word "x",.dot,.word "attr"]
  let lhs := if nested then [.lb] ++ target ++ [.rb] else target
  let ts ← take (lhs ++ [.word "of",.word "iterable",.rp,.lc]) ts
  let ts ← take [.rc,.rc,.rp,.semi] (← addOne "iterationCount" ts)
  let (visits,ts) ← label "iterationCount" "The loop body is not evaluated" ts
  let (returns,[]) ← label "callCount" "Iterator is closed" ts | none
  pure (.setter nested x visits returns)

def read (ts : Tokens) : Option Program :=
  asyncTarget ts <|> ordinaryTarget ts <|> setterRead ts

end JsProof.Test262.ForOf.Target
