import Test262WhileEvalSimple
import Test262WhileEvalLex

/-!
Validate both the enclosing result assignment and the complete nested loop. The split branch requires the original operator precedence, separator, divisor, threshold and immediate continue statement. No eval code can introduce a binding or replace an intrinsic.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WhileEval
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take finish)
open WhileAbrupt (beforeName afterName compare jumpBody write)
open ForOf (smallNumber Scalar)

def evaluated (ts : Tokens) : Option (Tokens × Tokens) := do
  let (input,ts) ← direct (← take [.word "__evaluated",.eq] ts)
  pure (input,← take [.semi] ts)

def answer (ts : Tokens) : Option Scalar := do
  let (v,[]) ← compare [.word "__evaluated"] ts | none
  pure v

def plain (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "__evaluated",.comma,.word "__in__do",.semi] ts
  let (input,ts) ← evaluated ts
  let (order,condition,v) ← closed Completions.literal (write "__in__do") input
  let (x,ts) ← compare [.word "__in__do"] ts
  pure (.simple ⟨order,condition,.assign v,x,← answer ts⟩)

def jump (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "__evaluated",.comma,.word beforeName,.comma,.word afterName,.semi] ts
  let (input,ts) ← evaluated ts
  let (order,condition,v,w) ← closed Completions.literal jumpBody input
  let (x,ts) ← compare [.word beforeName] ts
  let (y,ts) ← compare [.word "typeof",.word afterName] ts
  pure (.simple ⟨order,condition,.jump v w y,x,← answer ts⟩)

def less (ts : Tokens) : Option (Nat × Tokens) := do
  smallNumber (← take [.word "__condition",.word "<"] ts)

def splitting (ts : Tokens) : Option (Unit × Tokens) := do
  let ts ← increment "__condition" (← take [.lc] ts)
  let ts ← take [.semi,.word "if",.lp,.lp,.lp,.str [],.plus,.word "__condition",.word "/",.number 2,.rp,
    .dot,.word "split",.lp,.str dot,.rp,.rp,.dot,.word "length",.word ">",.number 1,.rp,
    .word "continue",.semi] ts
  pure ((),← take [.semi,.rc] (← increment "__odds" ts))

def field : Mode → String
  | .direct => "__condition"
  | .split => "__odds"

def count (m : Mode) (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "__evaluated",.semi,.word "var",.word "__condition",.eq] ts
  let (i,ts) ← smallNumber ts
  let (j,ts) ← match m with
    | .direct => pure (0,ts)
    | .split => smallNumber (← take [.comma,.word "__odds",.eq] ts)
  let (input,ts) ← evaluated (← finish ts)
  let read := match m with | .direct => inner | .split => splitting
  let (order,limit,()) ← closed less read input
  let (x,ts) ← compare [.word (field m)] ts
  pure (.count ⟨m,order,i,j,limit,x,← answer ts⟩)

def parse (ts : Tokens) := plain ts <|> jump ts <|> count .direct ts <|> count .split ts

end JsProof.Test262.WhileEval
