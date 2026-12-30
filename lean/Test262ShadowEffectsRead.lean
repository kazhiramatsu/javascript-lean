import Test262ShadowEffectsCheck

/-!
The checks include every conditional in the identity example. A newline
between return and its expression or before an arrow is rejected.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowEffects
open JsProof.Values
open GlobalVisibility (ascii)
open ShadowCall (Realm World Val Fn End Completion Call Executor Stable Extends
  transfer Transferred invoke Applies invoke_iff)
open JsProof.Test262.Runtime (Tokens Lexeme Token)
open GlobalVisibility (take)
open GlobalPrimitive (string boolean numberLit message)
open ShadowEval (decode quoted literal)
open ShadowWrap (zeroArrow evaluation)
open ShadowCall (declaration sameHead expected finish)
open GlobalPrimitive (start)

abbrev lex := ShadowEval.lex

def lineArrow : Tokens → Option Tokens
  | ⟨.arrow,false⟩::t => some t
  | _ => none

def checkedReturn (value : Lexeme) (ts : Tokens) : Option Tokens := do
  let ⟨actual,false⟩::t ← take [.word "return"] ts | none
  guard (actual = value)
  return t

def test (cond : List Lexeme) (n : Nat) (ts : Tokens) : Option Tokens := do
  let t ← take ([.word "if",.lp] ++ cond ++ [.rp,.lc]) ts
  take [.semi,.rc] (← checkedReturn (.number n) t)

def inspect (ts : Tokens) : Option Text := do
  let t ← take [.word "function",.word "fn",.lp,.word "wrapped1",.comma,
    .word "wrapped2",.comma,.word "wrapped3",.rp,.lc] ts
  let t ← test [.word "wrapped1",.dot,.word "x"] 1 t
  let t ← test [.word "wrapped2",.dot,.word "x"] 2 t
  let t ← test [.word "wrapped3",.dot,.word "x"] 3 t
  let t ← test [.word "wrapped1",.same,.word "wrapped2"] 4 t
  let t ← test [.word "wrapped3",.same,.word "fn"] 5 t
  let t ← checkedReturn (.word "true") (← take [.semi] t)
  let (s,t) ← string (← take [.semi,.rc,.word "fn",.dot,.word "x",.eq] t)
  let [] ← take [.semi,.word "fn",.semi] t | none
  return s

def multiply (ts : Tokens) : Option Unit := do
  let t ← lineArrow (← take [.number 0,.comma,.lp,.word "blueWrappedFn",.comma,.word "a",
    .comma,.word "b",.comma,.word "c",.rp] ts)
  let t ← checkedReturn (.word "blueWrappedFn") (← take [.lc] t)
  let [] ← take [.lp,.word "a",.comma,.word "b",.rp,.star,.word "c",.semi,.rc] t | none

def passed (ts : Tokens) : Option Trace := do
  let t ← lineArrow (← take [.word "const",.word "blueFn",.eq,.lp,.word "x",
    .comma,.word "y",.rp] ts)
  let (body,t) ← declaration "redWrappedFn" (← take [.word "x",.plus,.word "y",.semi] t)
  let t ← take [.semi] t
  if let some secret := inspect body then
    let (d,[]) ← expected [.word "redWrappedFn",.lp,.word "blueFn",.comma,
      .word "blueFn",.comma,.word "redWrappedFn",.rp] t | none
    return .refs secret d
  multiply body
  let t ← take (sameHead ++ [.word "redWrappedFn",.lp,.word "blueFn",.comma]) t
  let (a,t) ← literal t
  let (b,t) ← literal (← take [.comma] t)
  let (c,t) ← literal (← take [.comma] t)
  let (out,t) ← literal (← take [.rp,.comma] t)
  let [] ← finish t | none
  return .sum a b c out

def scopes (ts : Tokens) : Option Trace := do
  let t ← take [.word "let",.word "myValue",.semi,.word "function",.word "blueFn",
    .lp,.word "x",.rp,.lc,.word "myValue",.eq,.word "x",.semi] ts
  let t ← checkedReturn (.word "myValue") t
  let (body,t) ← declaration "redFunction" (← take [.semi,.rc] t)
  let (r,u) ← literal (← take [.word "var",.word "myValue",.eq] body)
  let (x,u) ← literal (← take [.semi,.number 0,.comma,.word "function",.lp,.word "cb",
    .rp,.lc,.word "cb",.lp] u)
  let u ← checkedReturn (.word "myValue") (← take [.rp,.semi] u)
  let [] ← take [.semi,.rc,.semi] u | none
  let (d,t) ← expected [.word "redFunction",.lp,.word "blueFn",.rp] (← take [.semi] t)
  let (o,[]) ← expected [.word "myValue"] t | none
  return .scope r x d o

end JsProof.Test262.ShadowEffects
