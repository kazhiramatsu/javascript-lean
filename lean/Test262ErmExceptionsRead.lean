import Test262ErmExceptionsBasic

/-!
Catch and suppression observations. Allocation order and source role are separate for a prior user throw.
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
open ErmLocal.Decode (takeName message use dispose)
open ErmFailure.Decode (makeError)

def role (k : Target) (w : Which) : String :=
  match k,w with
  | .prior,.first => "disposeError"
  | .prior,.second => "userCodeError"
  | _,_ => w.name

def declare (name : String) (ts : Tokens) : Option (Text × Tokens) := do
  makeError (← tokens [.word "let",.word name,.eq] ts)

def errors (k : Target) (ts : Tokens) : Option (Text × Text × Tokens) := do
  if k = .prior then
    let (user,t) ← declare (role k .second) ts
    let (method,t) ← declare (role k .first) t
    pure (method,user,t)
  else
    let (a,t) ← declare (role k .first) ts
    let (b,t) ← declare (role k .second) t
    pure (a,b,t)

def raise (name : String) (ts : Tokens) : Option Tokens := do
  tokens [.word name,.semi] (← noLine "throw" ts)

def shared (k : Target) (w : Which) (t : Tokens) : Option (Nat × Tokens) := do
  let start ← match k,w with
    | .stack,.first => tokens [.word "const",.word "firstDisposable",.eq] t
    | .stack,.second => tokens [.word "const",.word "secondDisposable",.eq] t
    | _,.first => usingName "x" t
    | _,.second => usingName "y" t
  let (v,t) ← object start
  pure (v,← endObject (← raise (role k w) t))

def body (k : Target) (ts : Tokens) : Option (Nat × Nat × Tokens) := do
  let t ← if k = .stack then ErmLocal.Decode.beginStack .sync ts else some ts
  let (v,t) ← shared k .first t
  if k = .prior then
    pure (v,0,← raise (role k .second) t)
  else
    let (n,t) ← shared k .second t
    let t ← if k = .stack then do
      dispose (← use "secondDisposable" (← use "firstDisposable" t))
    else some t
    pure (v,n,t)

def field (k : Target) (name : String) (ts : Tokens) : Option (Which × Tokens) := do
  let t ← tokens [.word "assert",.dot,.word "sameValue",.lp,.word "error",.dot,
    .word name,.comma] ts
  let ⟨.word x,_⟩::t := t | none
  let w ← if x = role k .first then some Which.first
    else if x = role k .second then some Which.second else none
  let (_,t) ← message (← tokens [.comma] t)
  pure (w,← tokens [.rp,.semi] t)

def inspect (k : Target) (called : String) (ts : Tokens) : Option (Which × Which × Tokens) := do
  let name := "Run" ++ called
  let t ← tokens [.word "function",.word name,.lp,.rp,.lc,.word "try",.lc,.word called,
    .lp,.rp,.semi,.rc,.word "catch",.lp,.word "error",.rp,.lc,
    .word "assert",.lp,.word "error",.word "instanceof",.word "SuppressedError",.comma] ts
  let (_,t) ← message t
  let (x,t) ← field k "error" (← tokens [.rp,.semi] t)
  let (y,t) ← field k "suppressed" t
  pure (x,y,← tokens [.rc,.rc,.word name,.lp,.rp,.semi] t)

def pair (k : Target) (ts : Tokens) : Option (String × Pair × Tokens) := do
  let (a,b,t) ← errors k ts
  let (name,t) ← start t
  let (x,y,t) ← body k t
  let (e,s,t) ← inspect k name (← finish "SuppressedError" name t)
  pure (name,⟨a,b,x,y,e,s⟩,t)

def program (ts : Tokens) : Option Program := do
  let (i,a,t) ← before ts
  let (j,b,t) ← after t
  let (k,c,t) ← fresh false t
  let (l,n,t) ← simple t
  let (m,p,t) ← pair .prior t
  let (r,q,[]) ← pair .both t | none
  pure ⟨[i,j,k,l,m,r],a,b,c,n,p,q⟩

end Decode
abbrev parse := Decode.program

end JsProof.Test262.ErmExceptions
