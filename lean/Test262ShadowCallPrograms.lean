import Test262ShadowCallRead

/-!
Recognize all expressions in the nested callback and scope cases.
No external callbacks, computed globals or unconsumed tails.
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

def declaration (name : String) (ts : Tokens) : Option (Tokens × Tokens) :=
  do evaluation (← take [.word "const",.word name,.eq] ts)

def constant (ts : Tokens) : Option (Datum × Tokens) := do
  let t ← take [.word "function",.word "fn",.lp,.rp,.lc,.word "return"] ts
  let ⟨.number n,false⟩::t ← some t | none
  guard (n ≤ 1000)
  return (.number (.ofNat n),← take [.semi,.rc] t)

def proxy (ts : Tokens) : Option Test := do
  let (source,t) ← declaration "proxyCallable" ts
  let (d,u) ← constant source
  let [] ← take [.word "new",.word "Proxy",.lp,.word "fn",.comma,.lc,.rc,.rp,.semi] u | none
  let (.text label,t) ← expected [.word "typeof",.word "proxyCallable"] (← take [.semi] t) | none
  let (a,t) ← expected [.word "proxyCallable",.lp,.rp] t
  let (b,[]) ← expected [.lp,.word "new",.word "Proxy",.lp,.word "proxyCallable",.comma,
    .lc,.rc,.rp,.rp,.lp,.rp] t | none
  return .proxy d label a b

def hide (ts : Tokens) : Option Test := do
  let (body,t) ← declaration "wrapped" ts
  let ⟨.word "fn",false⟩::u ← take [.word "function",.word "fn",.lp,.rp,.lc,
    .word "return"] body | none
  let (s,u) ← string (← take [.dot,.word "secret",.semi,.rc,.word "fn",.dot,
    .word "secret",.eq] u)
  let [] ← take [.semi,.word "fn",.semi] u | none
  let (x,t) ← expected [.word "wrapped",.dot,.word "secret"] (← take [.semi] t)
  let (d,[]) ← expected [.word "wrapped",.lp,.rp] t | none
  return .hide s x d

def twice (ts : Tokens) : Option Test := do
  let (source,t) ← evaluation ts
  let (d,[]) ← constant source | none
  let (ref₁,t) ← declaration "wrapped" (← take [.semi] t)
  let [] ← take [.word "fn"] ref₁ | none
  let (ref₂,t) ← declaration "otherWrapped" (← take [.semi] t)
  let [] ← take [.word "fn"] ref₂ | none
  let t ← take [.semi,.word "assert",.dot,.word "notSameValue",.lp,.word "wrapped",
    .comma,.word "otherWrapped",.rp,.semi] t
  let (.text x,t) ← expected [.word "typeof",.word "wrapped"] t | none
  let (.text y,[]) ← expected [.word "typeof",.word "otherWrapped"] t | none
  return .twice d x y

def sloppy (ts : Tokens) : Option Test := do
  let (body,t) ← declaration "res" ts
  let u ← take [.word "function",.word "lol",.lp,.rp,.lc,.word "arguments",.eq] body
  let (d,u) ← literal u
  let ⟨.word "arguments",false⟩::u ← take [.semi,.word "return"] u | none
  let [] ← take [.semi,.rc,.word "lol",.semi] u | none
  let (x,t) ← expected [.word "res",.lp,.rp] (← take [.semi] t)
  let (vars,t) ← declaration "res2" t
  let (v,[]) ← literal (← take [.word "var",.word "public",.eq,.number 1,.semi] vars) | none
  let (y,[]) ← expected [.word "res2"] (← take [.semi] t) | none
  return .sloppy d x v y

def catcher (ts : Tokens) : Option (Text × Text) := do
  let ⟨.arrow,false⟩::u ← take [.lp,.word "f",.rp] ts | none
  let u ← take [.lc,.word "try",.lc,.word "f",.lp,.rp,.semi,.rc,.word "catch",
    .lp,.word "e",.rp,.lc,.word "if",.lp,.word "e",.word "instanceof",.word "TypeError",
    .rp,.lc,.word "return"] u
  let ⟨.str a,false⟩::u ← some u | none
  let ⟨.word "e",false⟩::u ← take [.semi,.rc,.word "else",.lc,.word "return"] u | none
  let ⟨.str b,false⟩::u ← take [.dot,.word "toString",.lp,.rp,.semi,.rc,.rc,.word "return"] u | none
  let [] ← take [.semi,.rc] u | none
  return (a,b)

def throwsArrow (fresh : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.lc,.word "throw"] (← zeroArrow ts)
  let rest ← if fresh then do
      let ⟨.word "new",false⟩::u ← some t | none
      take [.word "Error"] u
    else do
      let ⟨.word "Error",false⟩::u ← some t | none
      pure u
  let (_,t) ← string (← take [.lp] rest)
  take [.rp,.semi,.rc] t

def exception (ts : Tokens) : Option Test := do
  let (body,t) ← evaluation (← take sameHead ts)
  let (a,b) ← catcher body
  let t ← throwsArrow false (← take [.lp] t)
  let (x,t) ← string (← take [.rp,.comma] t)
  let (err,t) ← evaluation (← ShadowGate.arrow "TypeError" (← message t))
  let [] ← throwsArrow true err | none
  let [] ← message (← take [.lp,.rp] t) | none
  return .exception a b x

end JsProof.Test262.ShadowCall
