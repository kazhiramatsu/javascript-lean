import Test262ShadowCallChecks
import Test262ShadowWrapSource

/-!
Classify the argument and return positions separately. A proxy with an
apply trap is callable only when its target is callable. Re-read each
inner program with the cooked string scanner.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowCall
open JsProof.Values
open GlobalVisibility (ascii)
open JsProof.Test262.Runtime (Tokens Lexeme Token)
open GlobalVisibility (take)
open GlobalPrimitive (string boolean numberLit message)
open ShadowEval (decode quoted literal)
open ShadowWrap (zeroArrow evaluation)
open GlobalPrimitive (start)

abbrev lex := ShadowEval.lex
abbrev sameHead : List Lexeme := [.word "assert",.dot,.word "sameValue",.lp]

def finish (ts : Tokens) : Option Tokens := take [.rp,.semi] ts <|> message ts

def expected (args : List Lexeme) (ts : Tokens) : Option (Datum × Tokens) := do
  let (v,t) ← literal (← start args ts)
  return (v,← finish t)

def readObject (ts : Tokens) : Option (Opaque × Tokens) := do
  if let some t := take [.word "globalThis"] ts then return (.global,t)
  if let some t := take [.lb,.rb] ts then return (.array,t)
  if let some t := take [.word "Object",.dot,.word "create",.lp,.word "null",.rp] ts then
    return (.zeroProto,t)
  if let some t := take [.word "new",.word "Proxy",.lp,.lc,.rc,.comma,.lc,.word "apply",
      .lp,.rp,.lc,.rc,.rc,.rp] ts then return (.proxy,t)
  let t ← ShadowEval.returnText (← take [.lc,.lb,.word "Symbol",.dot,.word "toPrimitive",.rb] ts)
  let t ← ShadowEval.returnText (← take [.word "toString"] t)
  let ⟨.number 1,false⟩::t ← take [.word "valueOf",.lp,.rp,.lc,.word "return"] t | none
  return (.hooks,← take [.semi,.rc,.rc] t)

def result (ts : Tokens) : Option (Test × Tokens) := do
  let (code,t) ← evaluation (← take (ShadowGate.throwsHead "TypeError") ts)
  let body ← zeroArrow code
  let (tag,tail) ← if let some z := take [.lp] body then do
      let (tag,z) ← readObject z
      pure (tag,← take [.rp] z)
    else do
      let (tag,z) ← readObject body
      guard (tag ≠ .hooks)
      pure (tag,z)
  guard (tail.isEmpty || (take [.semi] tail).any List.isEmpty)
  return (.result tag,← message t)

def argument (ts : Tokens) : Option (Test × Tokens) := do
  let t ← ShadowGate.arrow "TypeError" ts
  let (tag,t) ← readObject (← take [.word "wrappedFunction",.lp,.number 1,.comma] t)
  return (.argument tag,← message (← take [.rp] t))

def readForm (ts : Tokens) : Option Form := do
  if let some [] := take [.word "function",.word "fn",.lp,.rp,.lc,.rc,.word "fn"] ts then
    return .decl
  if let some [] := take [.lp,.word "function",.lp,.rp,.lc,.rc,.rp] ts then return .expression
  if let some [] := take [.lp,.word "function",.star,.lp,.rp,.lc,.rc,.rp] ts then
    return .generator
  if let some (⟨.word "function",false⟩::t) := take [.lp,.word "async"] ts then
    if let some [] := take [.lp,.rp,.lc,.rc,.rp] t then return .asyncFn
    let [] ← take [.star,.lp,.rp,.lc,.rc,.rp] t | none
    return .asyncGenerator
  if let some [] := (zeroArrow ts).bind (take [.lc,.rc]) then return .arrow
  let t ← zeroArrow (← take [.word "new",.word "Proxy",.lp] ts)
  let [] ← take [.lc,.rc,.comma,.lc,.word "apply",.lp,.rp,.lc,.rc,.rc,.rp] t | none
  return .proxy

def shape (ts : Tokens) : Option (Test × Tokens) := do
  let (body,t) ← evaluation (← take (sameHead ++ [.word "typeof"]) ts)
  let (label,t) ← string (← take [.comma] t)
  return (.shape (← readForm body) label,← message t)

def repeatedRows (reader : Tokens → Option (Test × Tokens)) :
    Nat → Tokens → Option (List Test)
  | 0,_ => none
  | _+1,[] => some []
  | n+1,ts => do
    let (x,t) ← reader ts
    return x :: (← repeatedRows reader n t)

def arguments (ts : Tokens) : Option (List Test) := do
  let (f,t) ← evaluation (← take [.word "const",.word "wrappedFunction",.eq] ts)
  let [] ← take [.lc,.rc] (← zeroArrow f) | none
  let (.text kind,t) ← expected [.word "typeof",.word "wrappedFunction"] (← take [.semi] t) | none
  return .shape .arrow kind :: (← repeatedRows argument 12 t)

end JsProof.Test262.ShadowCall
