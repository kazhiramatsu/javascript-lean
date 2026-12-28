import Test262ClassicForTrapPost
import Test262ClassicForLabelRead

/-!
A closed throwing function expression is immediately invoked.
Every throw checks the line restriction. Conditional setup, body
declarations and assignment sites retain their exact binding names.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForTrap
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (tight take textToken)
open ForInGuard (ne bitAnd testError)
open ForOf (smallNumber)

def catchHead := take [.rc,.word "catch",.lp,.word "e",.rp,.lc,.word "if",.lp,.word "e",ne]

def catchEnd (ts : Tokens) : Option Tokens := do
  let ts ← testError [] (← take [.rp,.lc] ts)
  take [.rc,.rc] ts

def throwText (ts : Tokens) : Option (Values.Text × Tokens) := do
  let ts ← tight (← take [.word "throw"] ts)
  let (reason,ts) ← textToken ts
  -- A missing semicolon here is legal only at the closing brace.
  let ts := (take [.semi] ts).getD ts
  pure (reason,← take [.rc] ts)

def functionHead := take [.lp,.word "function",.lp,.rp,.lc]

def call (ts : Tokens) : Option (Values.Text × Tokens) := do
  let (reason,ts) ← throwText (← functionHead ts)
  pure (reason,← take [.rp,.lp,.rp] ts)

def maybeCall (ts : Tokens) : Option Values.Text × Tokens :=
  match call ts with
  | some (reason,rest) => (some reason,rest)
  | none => (none,ts)

def write (name : String) (ts : Tokens) : Option (Values.Text × Tokens) := do
  let (text,ts) ← textToken (← take [.word name,.eq] ts)
  pure (text,← take [.semi] ts)

def globals := take [.word "var",.word "__in__NotInExpression__",.comma,
  .word "__in__NotInExpression__2",.comma,.word "__in__for",.semi]

def fields (ts : Tokens) : Option (Code × Tokens) := do
  let (a,ts) ← write "__in__NotInExpression__" (← functionHead ts)
  let (b,ts) ← write "__in__NotInExpression__2" ts
  let ts ← take [.rc,.rp,.lp,.rp,.semi] ts
  let (reason,ts) ← call ts
  let (increment,ts) := maybeCall (← take [.semi] ts)
  let (v,ts) ← write "__in__for" (← take [.rp,.lc] ts)
  pure (.test a b reason (.assign v) increment,← take [.rc] ts)

def ordinary (ts : Tokens) : Option (Code × Tokens) := do
  let (x,ts) := maybeCall ts
  let (test,ts) := maybeCall (← take [.semi] ts)
  let (inc,ts) := maybeCall (← take [.semi] ts)
  let ts ← take [.rp,.lc] ts
  match x with
  | some x =>
    match take [.word "var"] ts with
    | some ts =>
      let (v,ts) ← write "in_for" ts
      pure (.init x test (.declare v) inc,← take [.rc] ts)
    | none =>
      let (reason,ts) ← throwText ts
      pure (.init x test (.trap reason) inc,ts)
  | none =>
    guard test.isNone
    match take [.word "var"] ts with
    | some ts =>
      let some x := inc | none
      let (v,ts) ← write "__in__for" ts
      pure (.change v x,← take [.rc] ts)
    | none =>
      let (reason,ts) ← throwText ts
      pure (.body reason inc,ts)

def ifName (name : String) := take [.word "if",.lp,.word name,ne]

def guardEnd (name : String) (ts : Tokens) : Option Tokens := do
  let ts ← testError [.plus,.word name] (← take [.rp,.lc] ts)
  take [.rc] ts

def spin (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "__in__for",.eq,.number 0,.semi,.word "try",.lc,
    .word "for",.lp,.semi,.semi,.rp,.lc,.word "if",.lp,.increment,.word "__in__for",
    .word ">"] ts
  let (limit,ts) ← smallNumber ts
  let (x,ts) ← smallNumber (← tight (← take [.rp,.word "throw"] ts))
  let (expect,ts) ← smallNumber (← catchHead (← take [.semi,.rc] ts))
  let (counter,ts) ← smallNumber (← ifName "__in__for" (← catchEnd ts))
  let [] ← guardEnd "__in__for" ts | none
  pure ⟨.count limit x,.num expect,.count counter⟩

end JsProof.Test262.ClassicForTrap
