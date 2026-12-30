import Test262ErmAdoptRun

/-!
Separate the function declaration from the callee name and preserve arrow and return restrictions. Parse all callback arguments and comparisons.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmAdopt
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family load gate Reads load_iff)
open GeneratorMeta (V key num flag ascii str)
open ResourcePromise (World)
open ResourceEffect (Frame Env resolve hooks)
open ErmOrder (Method)
open ErmLocal (runLocal local_trace stack useName)

open ErmSync (log compare)

namespace Decode
open ErmLocal (tokens)
open ErmLocal.Decode (takeName selfCall beginStack namedIife guardedCall nat member use message dispose)
open ErmFlow.Decode (comparison)
open ErmSync.Decode (beginLog method)

def declaration (ts : Tokens) : Option (String × Tokens) := do
  let (n,t) ← takeName (← tokens [.word "function"] ts)
  pure (n,← beginStack .sync (← tokens [.lp,.rp,.lc] t))

def call (member : String) := tokens [.word "stack",.dot,.word member,.lp]

def arrow (ts : Tokens) : Option Tokens := do
  let ⟨.arrow,false⟩::t := ts | none
  pure t

def missing (ts : Tokens) : Option (String × String × Nat × Tokens) := do
  let (defined,t) ← declaration ts
  let (v,t) ← nat (← call "adopt" (← dispose t))
  let t ← tokens [.comma,.word "function",.lp,.word "v",.rp,.lc,.word "return"] t
  let ⟨.word "v",false⟩::t := t | none
  let t ← tokens [.rc,.rp,.semi,.rc,.semi,.word "assert",.dot,.word "throws",.lp,
    .word "ReferenceError",.comma,.lp,.rp] t
  let (called,t) ← takeName (← arrow t)
  let (_,t) ← message (← tokens [.lp,.rp,.comma] t)
  pure (defined,called,v,← tokens [.rp,.semi] t)

def assertion (error name : String) (ts : Tokens) : Option Tokens := do
  let (_,t) ← guardedCall "throws" error name (← tokens [.rp,.semi,.rc,.semi] ts)
  pure t

def wrongAdopt (ts : Tokens) : Option (String × Nat × Nat × Tokens) := do
  let (name,t) ← declaration ts
  let (n,t) ← nat (← call "adopt" t)
  let (m,t) ← nat (← tokens [.comma] t)
  pure (name,n,m,← assertion "TypeError" name t)

def tooLate (ts : Tokens) : Option (String × Nat × Tokens) := do
  let (name,t) ← declaration ts
  let t ← arrow (← tokens [.lp,.rp] (← call "defer" (← dispose t)))
  let (n,t) ← nat (← tokens [.word "console",.dot,.word "log",.lp] t)
  pure (name,n,← assertion "ReferenceError" name (← tokens [.rp] t))

def wrongDefer (ts : Tokens) : Option (String × Nat × Tokens) := do
  let (name,t) ← declaration ts
  let (n,t) ← nat (← call "defer" t)
  pure (name,n,← assertion "TypeError" name t)

def callback (deferred : Bool) (log : String) (ts : Tokens) : Option (Nat × Tokens) := do
  if deferred then
    let t ← arrow (← tokens [.lp,.rp] (← call "defer" ts))
    let (n,t) ← ErmOrder.Decode.push log t
    pure (n,← tokens [.rp,.semi] t)
  else
    let (n,t) ← nat (← call "adopt" ts)
    let t ← tokens [.comma,.word "function",.lp,.word "v",.rp,.lc,.word log,.dot,
      .word "push",.lp,.word "v",.rp,.rc,.rp,.semi] t
    pure (n,t)

def batch (deferred : Bool) (ts : Tokens) : Option (Batch × Tokens) := do
  let name := if deferred then "deferValuesNormal" else "valuesNormal"
  let (a,t) ← callback deferred name (← namedIife .sync (← beginLog name ts))
  let (m,t) ← method name "disposable" t
  let (b,t) ← callback deferred name (← use "disposable" t)
  let (xs,t) ← comparison name (← selfCall (← dispose t))
  pure (⟨a,m,b,xs⟩,t)

def program (ts : Tokens) : Option Program := do
  let (f,g,v,t) ← missing ts
  let (m,x,y,t) ← wrongAdopt t
  let (a,t) ← batch false t
  let (s,n,t) ← tooLate t
  let (u,r,t) ← wrongDefer t
  let (b,[]) ← batch true t | none
  pure ⟨f,g,m,s,u,v,x,y,a,n,r,b⟩

end Decode
abbrev parse := Decode.program

end JsProof.Test262.ErmAdopt
