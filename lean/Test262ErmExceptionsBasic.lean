import Test262ErmExceptionsCall

/-!
Single-error statements. Throw and return expressions must begin before any line terminator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmExceptions
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family load gate Reads load_iff)
open GeneratorMeta (V key num flag ascii str)
open ResourcePromise (World)
open ResourceEffect (Frame Env resolve hooks)
open ErmOrder (Method)
open ErmLocal (runLocal local_trace stack useName)

open ErmFailure (Captured Which create)
open ErmFlow (acquire registered)
open UsingRun (Ticket)
open Resources (Entry Invocation)

namespace Decode
open ErmLocal (tokens)
open ErmLocal.Decode (takeName guardedCall nat member)
open ErmFailure.Decode (makeError)

def start (ts : Tokens) : Option (String × Tokens) := do
  let (n,t) ← takeName (← tokens [.word "function"] ts)
  pure (n,← tokens [.lp,.rp,.lc,.lc] t)

def finish (expected name : String) (ts : Tokens) : Option Tokens := do
  let (_,t) ← guardedCall "throws" expected name (← tokens [.rc,.rc,.semi] ts)
  pure t

def usingName (x : String) (ts : Tokens) : Option Tokens := do
  let ⟨.word "using",_⟩::⟨.word y,false⟩::t := ts | none
  guard (x = y)
  tokens [.eq] t

def object (ts : Tokens) : Option (Nat × Tokens) := do
  let (v,t) ← nat (← tokens [.lc,.word "value",.colon] ts)
  let t ← tokens ([.comma] ++ member .sync ++ [.lp,.rp,.lc]) t
  pure (v,t)

def noLine (expr : String) (ts : Tokens) : Option Tokens := do
  let t ← tokens [.word expr] ts
  let ⟨_,false⟩::_ := t | none
  pure t

def endObject := tokens [.rc,.rc,.semi]

def throwing (ts : Tokens) : Option (Text × Tokens) := do
  makeError (← noLine "throw" ts)

def normal (ts : Tokens) : Option (Nat × Nat × Tokens) := do
  let (v,t) ← object (← usingName "x" ts)
  let (r,t) ← nat (← noLine "return" t)
  pure (v,r,← endObject (← tokens [.semi] t))

def before (ts : Tokens) : Option (String × User × Tokens) := do
  let (name,t) ← start ts
  let (msg,t) ← throwing t
  let (v,r,t) ← normal t
  pure (name,⟨msg,v,r⟩,← finish "Test262Error" name t)

def after (ts : Tokens) : Option (String × User × Tokens) := do
  let (name,t) ← start ts
  let (v,r,t) ← normal t
  let (msg,t) ← throwing t
  pure (name,⟨msg,v,r⟩,← finish "Test262Error" name t)

def fresh (stack : Bool) (ts : Tokens) : Option (String × Fresh × Tokens) := do
  let (name,t) ← start ts
  let t ← if stack then do
      tokens [.word "const",.word "disposable",.eq] (← ErmLocal.Decode.beginStack .sync t)
    else usingName "x" t
  let (v,t) ← object t
  let (msg,t) ← throwing t
  let t ← endObject t
  let t ← if stack then do
    ErmLocal.Decode.dispose (← ErmLocal.Decode.use "disposable" t)
  else some t
  pure (name,⟨v,msg⟩,← finish "Test262Error" name t)

def simple (ts : Tokens) : Option (String × Nat × Tokens) := do
  let (name,t) ← takeName (← tokens [.word "function"] ts)
  let (v,t) ← nat (← usingName "x" (← tokens [.lp,.rp,.lc] t))
  let (_,t) ← guardedCall "throws" "TypeError" name (← tokens [.semi,.rc,.semi] t)
  pure (name,v,t)

end Decode

end JsProof.Test262.ErmExceptions
