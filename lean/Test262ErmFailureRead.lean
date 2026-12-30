import Test262ErmFailureRealm

/-!
Read both complete cases and every catch assertion. Respect restricted newlines after throw.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmFailure
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family)
open GeneratorMeta (V key num flag ascii str)
open ResourcePromise (World)
open ResourceEffect (Frame)

open ResourceQueue (Task State promise settle subscribe thenDo)
open ResourceStack (load gate Reads load_iff)
open ResourceEffect (Env resolve)
open ResourcePromise (success)
open ResourceEffect.Jobs (Machine waitFor unpack pack pop)
open Resources (Cursor Invocation)
open ErmState (fire returned)
open ResourceEffect (callback)

namespace Decode
open ErmLocal (tokens)
open ErmLocal.Decode (Input takeName word nat member message guardedCall use beginStack)
open ErmClosed.Decode (harness asyncHead close)

def makeError (ts : Tokens) : Option (Text × Tokens) := do
  let t ← tokens [.word "new",.word "Test262Error",.lp] ts
  let (msg,t) ← message t
  pure (msg,← tokens [.rp,.semi] t)

def declare (w : Which) (ts : Tokens) : Option (Text × Tokens) := do
  makeError (← tokens [.word "let",.word w.name,.eq] ts)

def throwing (name : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let t ← tokens [.word "const",.word name,.eq,.lc,.word "value",.colon] ts
  let (n,t) ← nat t
  let t ← tokens ([.comma] ++ member .async ++ [.lp,.rp,.lc,.word "throw"]) t
  let ⟨_,false⟩::_ := t | none
  pure (n,t)

def literalEnd := tokens [.rc,.rc,.semi]

def shared (who : Which) (name : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let (n,t) ← throwing name ts
  pure (n,← literalEnd (← tokens [.word who.name,.semi] t))

def enter (ts : Tokens) : Option (String × Tokens) := do
  let (called,t) ← takeName (← asyncHead ts)
  pure (called,← beginStack .async (← tokens [.lp,.rp,.lc,.lc] t))

def check (ctor called : String) (ts : Tokens) : Option Tokens := do
  let t ← tokens [.rc,.rc,.semi,.word "await"] (← close ts)
  let (_,t) ← guardedCall "throwsAsync" ctor called t
  pure t

def choose : Input Which
  | ⟨.word "firstDisposeError",_⟩::ts => some (.first,ts)
  | ⟨.word "secondDisposeError",_⟩::ts => some (.second,ts)
  | _ => none

def field (name : String) (ts : Tokens) : Option (Which × Tokens) := do
  let t ← tokens [.word "assert",.dot,.word "sameValue",.lp,.word "error",.dot,
    .word name,.comma] ts
  let (w,t) ← choose t
  let (_,t) ← message (← tokens [.comma] t)
  pure (w,← tokens [.rp,.semi] t)

def inspect (called : String) (ts : Tokens) : Option (Which × Which × Tokens) := do
  let name := "Run" ++ called
  let t ← tokens [.word name,.lp,.rp,.lc,.word "try",.lc,.word "await",.word called,
    .lp,.rp,.semi,.rc,.word "catch",.lp,.word "error",.rp,.lc,
    .word "assert",.lp,.word "error",.word "instanceof",.word "SuppressedError",.comma]
    (← asyncHead ts)
  let (_,t) ← message t
  let (x,t) ← field "error" (← tokens [.rp,.semi] t)
  let (y,t) ← field "suppressed" t
  pure (x,y,← tokens [.rc,.rc,.word "await",.word name,.lp,.rp,.semi] t)

def pair (ts : Tokens) : Option Program := do
  let (x,t) ← declare .first ts
  let (y,t) ← declare .second t
  let (called,t) ← enter t
  let (a,t) ← shared .first "firstDisposable" t
  let (b,t) ← shared .second "secondDisposable" t
  let t ← use "secondDisposable" (← use "firstDisposable" t)
  let t ← check "SuppressedError" called t
  let (err,prior,t) ← inspect called t
  let [] ← tokens [.rc,.rp,.semi] t | none
  some (.pair x y a b err prior)

def single (ts : Tokens) : Option Program := do
  let (called,t) ← enter ts
  let (n,t) ← throwing "disposable" t
  let (msg,t) ← makeError t
  let t ← check "Test262Error" called (← use "disposable" (← literalEnd t))
  let [] ← tokens [.rc,.rp,.semi] t | none
  some (.single n msg)
end Decode

def parse (ts : Tokens) : Option Program := do
  let t ← ErmClosed.Decode.harness ts
  match t with
  | ⟨.word "let",_⟩::_ => Decode.pair t
  | _ => Decode.single t

end JsProof.Test262.ErmFailure
