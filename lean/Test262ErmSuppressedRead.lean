import Test262ErmSuppressedCapture

/-!
Logical binding keys stay distinct even when both throw operands are undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmSuppressed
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
open UsingRun (Ticket Saved)
open ResourceEffect (hooks)
open ErmAbrupt (Block Wave Delay Decl Unwinds Handled Bound)

namespace Decode
open ErmLocal (tokens)
open ErmLocal.Decode (word takeName message)
open ErmClosed.Decode (asyncHead harness)
open ErmFailure.Decode (makeError literalEnd)
open ErmAbrupt.Decode (binding header assertion)

/-- Parse literal identity and capture both original bindings. -/
def initial (name : String) (ts : Tokens) : Option (ValueSource × Tokens) := do
  let t ← tokens [.word "let",.word name,.eq] ts
  match t with
  | ⟨.word "undefined",_⟩::⟨.semi,_⟩::rest => pure (.undefined,rest)
  | _ =>
    let (msg,t) ← makeError t
    pure (.object msg,t)

def throwing (name : String) : Tokens → Option Tokens
  | ⟨.word "throw",_⟩::⟨.word n,false⟩::⟨.semi,_⟩::t => do
    guard (name = n)
    pure t
  | _ => none

def declaration (kind : Family) (key name : String) (ts : Tokens) :
    Option (Nat × Bool × Tokens) := do
  let (v,t) ← binding kind key ts
  let t ← tokens [.comma] t
  let (flag,t) := match t with
    | ⟨.word "async",_⟩::⟨.lb,false⟩::rest => (true,⟨.lb,false⟩::rest)
    | _ => (false,t)
  let t ← header kind t
  let t ← literalEnd (← throwing name t)
  pure (v,flag,t)

def body (user : Bool) (ts : Tokens) : Option (Exit × Tokens) := do
  if user then
    let (x,false,t) ← declaration .async "x" "disposeError" ts | none
    pure (.user x,← throwing "userCodeError" t)
  else
    let hint : Family := match ts with | ⟨.word "using",_⟩::_ => .sync | _ => .async
    let (x,false,t) ← declaration hint "x" "firstDisposeError" ts | none
    let (y,async,t) ← declaration .async "y" "secondDisposeError" t
    pure (.resources hint async x y,t)

def field (exit : Exit) (name : String) (ts : Tokens) : Option (Role × Tokens) := do
  let t ← tokens [.word "assert",.dot,.word "sameValue",.lp,.word "error",.dot,
    .word name,.comma] ts
  let (key,t) ← word t
  let (_,t) ← message (← tokens [.comma] t)
  let t ← tokens [.rp,.semi] t
  if key = exit.key .error then pure (.error,t)
  else if key = exit.key .suppressed then pure (.suppressed,t)
  else none

def inspect (called : String) (exit : Exit) (ts : Tokens) : Option (Role × Role × Tokens) := do
  let name := "Run" ++ called
  let t ← tokens [.word name,.lp,.rp,.lc,.word "try",.lc,.word "await",.word called,
    .lp,.rp,.semi,.rc,.word "catch",.lp,.word "error",.rp,.lc,
    .word "assert",.lp,.word "error",.word "instanceof",.word "SuppressedError",.comma]
    (← asyncHead ts)
  let (_,t) ← message t
  let (x,t) ← field exit "error" (← tokens [.rp,.semi] t)
  let (y,t) ← field exit "suppressed" t
  pure (x,y,← tokens [.rc,.rc,.word "await",.word name,.lp,.rp,.semi] t)

def program (ts : Tokens) : Option Program := do
  let t ← harness ts
  let user := match t with
    | ⟨.word "let",_⟩::⟨.word "userCodeError",_⟩::_ => true
    | _ => false
  let (x,t) ← initial (if user then "userCodeError" else "firstDisposeError") t
  let (y,t) ← initial (if user then "disposeError" else "secondDisposeError") t
  let (called,t) ← takeName (← asyncHead t)
  let (exit,t) ← body user (← tokens [.lp,.rp,.lc] t)
  let t ← assertion "SuppressedError" called (← tokens [.rc,.semi] t)
  let (a,b,t) ← inspect called exit (← tokens [.semi] t)
  let [] ← tokens [.rc,.rp,.semi] t | none
  pure ⟨x,y,exit,a,b⟩

end Decode
abbrev parse := Decode.program

end JsProof.Test262.ErmSuppressed
