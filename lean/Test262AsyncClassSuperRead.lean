import Test262AsyncClassSuperQueue
import Test262AsyncFromSyncSyntax

/-!
Consume each class, call and assertion through end of Script. Reject a line terminator between async and the method name, or between return and its operand.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncClassSuper
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken tight)
open JsProof.Values (Text)

abbrev lex := AsyncFromSync.lexAll

inductive Program where
  | bare
  | inherited (phase : Phase) (returned expected : Text)
  deriving Repr, Lean.ToExpr, DecidableEq

def headMethod (ts : Tokens) : Option Tokens := do
  let ts ← tight (← take [.lc,.word "async"] ts)
  take [.word "method",.lp] ts

def assertion (p : Phase) (ts : Tokens) : Option (Text × Tokens) := do
  let ts ← take [.word "assert",.dot,.word "sameValue",.lp] ts
  let ts ← match p with
    | .body => some ts
    | .parameter => take [.word "await"] ts
  let (s,ts) ← textToken (← take [.word "x",.comma] ts)
  pure (s,← take [.rp,.semi,.rc,.rc] ts)

def callSuper : List Lexeme := [.word "super",.dot,.word "method",.lp,.rp]

def inherited (v : Text) (ts : Tokens) : Option Program := do
  let ts ← headMethod (← take [.word "class",.word "B",.word "extends",.word "A"] ts)
  let (phase,ts) ←
    if let some ts := take [.rp,.lc] ts then do
      let ts ← take ([.word "var",.word "x",.eq,.word "await"] ++ callSuper ++ [.semi]) ts
      pure (Phase.body,ts)
    else do
      let ts ← take ([.word "x",.eq] ++ callSuper ++ [.rp,.lc]) ts
      pure (Phase.parameter,ts)
  let (y,ts) ← assertion phase ts
  let [] ← take [.word "var",.word "child",.eq,.word "new",.word "B",.lp,.rp,.semi,
    .word "child",.dot,.word "method",.lp,.rp,.dot,.word "then",.lp,
    .word "$DONE",.comma,.word "$DONE",.rp,.semi] ts | none
  pure (.inherited phase v y)

def parse (ts : Tokens) : Option Program := do
  if let some ts := take [.word "class",.word "Foo"] ts then
    let ts ← headMethod ts
    let ts ← take [.rp,.lc,.rc,.semi,.rc,.word "var",.word "p",.eq,
      .word "new",.word "Foo",.lp,.rp,.dot,.word "method",.lp,.rp,.semi,
      .word "assert",.lp,.word "p",.word "instanceof",.word "Promise",.comma] ts
    let (_,ts) ← textToken ts
    let [] ← take [.rp,.semi] ts | none
    pure .bare
  else
    let ts ← headMethod (← take [.word "class",.word "A"] ts)
    let ts ← tight (← take [.rp,.lc,.word "return"] ts)
    let (x,ts) ← textToken ts
    inherited x (← take [.semi,.rc,.rc] ts)

end JsProof.Test262.AsyncClassSuper
