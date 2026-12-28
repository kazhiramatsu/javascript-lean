import Test262JumpBlockProgram
import Test262ForInGuardLex

/-!
Require the precise variable and declaration scopes. Even dead post-break statements and the empty second loop are parsed. The inner break may target exactly one of the two active loop labels.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JumpBlock
open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take tight textToken numberToken)
open ForInGuard (ne bitAnd)
open Values (Text)

def lex := ForInGuard.lex

def number (ts : Tokens) : Option (Nat × Tokens) := do
  let (n,rest) ← numberToken ts
  guard (n ≤ 2^53)
  pure (n,rest)

def readIncrement (label name : String) (ts : Tokens) := do
  let ts ← take [.word label,.colon,.word name] ts
  take [.increment,.semi] (← tight ts)

def early (name : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let (n,rest) ← number (← take [.word "if",.lp,.word name,.same] ts)
  pure (n,← take [.rp,.word "return",.semi] rest)

def breakTo (ts : Tokens) : Option (String × Tokens) := do
  let ts ← take [.word "break"] ts
  let ⟨.word target,_⟩ :: rest ← tight ts | none
  pure (target,← take [.semi] rest)

def doHead (name : String) := take [.word name,.colon,.word "do",.lc]
def doEnd := take [.rc,.word "while",.lp,.number 0,.rp,.semi]

def subloop (ts : Tokens) : Option (Nested × Tokens) := do
  let ts ← readIncrement "LABEL_IN_NESTED" "xx" (← doHead innerName ts)
  let (limit,ts) ← early "xx" ts
  let (label,ts) ← breakTo ts
  guard (label = innerName ∨ label = outerName)
  let ts ← readIncrement "LABEL_IN_NESTED_2" "yy" ts
  pure (⟨limit,decide (label = innerName)⟩,← doEnd ts)

def called (nested : Bool) (ts : Tokens) : Option (Form × Tokens) := do
  let ts ← take [.lp,.word "function",.lp,.rp,.lc] ts
  let ts ← readIncrement "LABEL_IN" "x" (← doHead outerName ts)
  let (atX,ts) ← early "x" ts
  let (child,ts) ← if nested then do
      let (p,ts) ← subloop ts
      pure (some p,ts)
    else do
      let (name,ts) ← breakTo ts
      guard (name = outerName)
      pure (none,ts)
  pure (.called atX child,← readIncrement "LABEL_IN_2" "y" ts)

def globalBody (ts : Tokens) : Option (Form × Tokens) := do
  let ts ← doHead outerName ts
  let (n,ts) ← number (← take [.word "LABEL_IN",.colon,.word "x",.eq] ts)
  let ts ← take [.semi,.word "break",.semi,.word "LABEL_IN_2",.colon,.word "var",
    .word "y",.eq] ts
  let (v,ts) ← number ts
  pure (.global n v,← take [.semi] ts)

def functionDecl (name : String) :=
  take [.word "function",.word name,.lp,.rp,.lc,.rc]

def readBody (ts : Tokens) : Option (Form × Tokens) := do
  let ts ← take [.word "LABEL_OUT",.colon,.word "var",.word "x",.eq,.number 0,
    .comma,.word "y",.eq,.number 0] ts
  let pair := take [.comma,.word "xx",.eq,.number 0,.comma,.word "yy",.eq,.number 0] ts
  let ts ← take [.semi] (pair.getD ts)
  let (form,ts) ← if let some body := globalBody ts then some body
    else called pair.isSome ts
  guard (form.nested = pair.isSome)
  let ts ← doEnd (← functionDecl "IN_DO_FUNC" ts)
  let ts ← doEnd (← take [.semi] (← doHead "LABEL_ANOTHER_LOOP" ts))
  let ts ← functionDecl "OUT_FUNC" ts
  let ts ← match form.home with
    | .script => some ts
    | .procedure => take [.rc,.rp,.lp,.rp,.semi] ts
  pure (form,ts)

end JsProof.Test262.JumpBlock
