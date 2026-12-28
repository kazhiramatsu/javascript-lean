import Test262WhileLabelCheck
import Test262WhileGuardRead
import Test262ClassicForLabelRead

/-!
Only fixed, distinct label targets and var slots are admitted. Both abstract and strict equality are restricted to numeric operands. The hoisted var after the break and both unreachable throws are consumed in full.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WhileLabel
open JsProof.Test262.Runtime (Tokens Lexeme)
open WhileGuard (readLoop)
open WhileLoop (Order)
open ForOf (smallNumber)
open AsyncFromSync (take tight textToken)
open ForInGuard (testError)
open ClassicForLabel (Target)
open JsProof.Values (Text)

def lex := ClassicForLabel.lex

def slot : Field → Lexeme
  | .outerBefore => .word "__in__do__before__break"
  | .innerBefore => .word "__in__do__IN__before__break"
  | .innerAfter => .word "__in__do__IN__after__break"
  | .outerAfter => .word "__in__do__after__break"

def write (name : Field) (ts : Tokens) : Option (Text × Tokens) := do
  let (x,ts) ← textToken (← take [.word "var",slot name,.eq] ts)
  pure (x,← take [.semi] ts)

def readTarget (ts : Tokens) : Option (Target × Tokens) := do
  let ts ← take [.word "break"] ts
  if let some ts := take [.semi] ts then pure (.nearest,ts)
  else
    let ts ← tight ts
    if let some ts := take [.word "do_in",.semi] ts then pure (.nested,ts)
    else pure (.outer,← take [.word "do_out",.semi] ts)

def inside (ts : Tokens) : Option ((Text × Target × Text) × Tokens) := do
  let (v,ts) ← write .innerBefore (← take [.lc] ts)
  let (whereTo,ts) ← readTarget ts
  let (w,ts) ← write .innerAfter ts
  pure ((v,whereTo,w),← take [.rc] ts)

def nestedBody (order : Order) (ts : Tokens) : Option ((Text × Inner × Text) × Tokens) := do
  let ts ← take [.lc] ts
  let ts ← match order with
    | .pre => take [.word "if",.lp,slot .outerBefore,.rp,.word "break",.semi] ts
    | .post => pure ts
  let (v,ts) ← write .outerBefore ts
  let ts ← take [.word "do_in",.colon] ts
  let (o,c,(before,whereTo,after),ts) ← readLoop Completions.literal inside ts
  guard (o = order)
  let (w,ts) ← write .outerAfter ts
  pure ((v,⟨c,before,whereTo,after⟩,w),← take [.rc] ts)

def condition (ts : Tokens) : Option ((Nat × Nat) × Tokens) := do
  let (a,ts) ← smallNumber ts
  let ts ← take [.same] ts <|> take [.word "=="] ts
  let (b,ts) ← smallNumber ts
  pure ((a,b),ts)

def verify (negative : Bool) (ts : Tokens) : Option Bool := do
  let formula := [.lp,slot .outerBefore,.both,slot .innerBefore,.both,.bang,slot .innerAfter,.both] ++
    (if negative then [.bang] else []) ++ [slot .outerAfter,.rp]
  let ts ← take ([.word "if",.lp,.bang] ++ formula ++ [.rp,.lc]) ts
  let ts ← testError (.plus :: formula) ts <|> testError [] ts
  let [] ← take [.rc] ts | none
  pure negative

def nested (ts : Tokens) : Option Program := do
  let ts ← take [.word "do_out",.colon] ts
  let o : Order := if (take [.word "do"] ts).isSome then .post else .pre
  let (actual,(a,b),(v,child,w),ts) ← readLoop condition (nestedBody o) ts
  guard (o = actual)
  let negative ← verify true ts <|> verify false ts
  pure (.nested ⟨o,a,b,v,child,w,negative⟩)

def forever (ts : Tokens) : Option (Unit × Tokens) := do
  pure ((),← take [.word "true"] ts)

def stopAt (ts : Tokens) : Option (Nat × Tokens) := do
  let ts ← tight (← take [.lc,.word "i"] ts)
  let ts ← take [.increment,.semi,.word "if",.lp,.word "i",.word "=="] ts
  let (cut,ts) ← smallNumber ts
  let ts ← tight (← take [.rp,.lc,.word "break"] ts)
  let ts ← testError [] (← take [.word "woohoo",.semi] ts)
  pure (cut,← take [.rc,.rc] ts)

def block (ts : Tokens) : Option Program := do
  let (start,ts) ← smallNumber (← take [.word "var",.word "i",.eq] ts)
  let ts ← take [.semi,.word "woohoo",.colon,.lc] ts
  let (o,_,cut,ts) ← readLoop forever stopAt ts
  let ts ← testError [] ts
  let ts ← take [.rc,.word "assert",.dot,.word "sameValue",.lp,.word "i",.comma] ts
  let (expected,ts) ← smallNumber ts
  let [] ← take [.rp,.semi] ts | none
  pure (.block o start cut expected)

def parse (ts : Tokens) := nested ts <|> block ts

end JsProof.Test262.WhileLabel
