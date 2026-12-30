import Test262ErmDiscardPrelude

/-!
The two return expressions are references to the same immutable binding. Preserve all no-line-terminator restrictions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmDiscard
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
open ErmOrder (Method)


open ErmFlow (acquire registered)
open ResourceStack (plain makeFunction native callable)
open ResourceEffect.Jobs (invoke ready react)

namespace Decode
open ErmLocal (tokens)
open ErmLocal.Decode (takeName member)
open ErmClosed.Decode (asyncHead harness)
open ErmOrder.Decode (push)

def stack (ts : Tokens) : Option Tokens := do
  let t ← tokens [.lp,.rp,.lc,.word "let",.word "stack",.eq,.word "new",.word "AsyncDisposableStack",
    .lp,.rp,.semi,.word "const",.word "neverResolves",.eq,.word "Promise",.dot,.word "withResolvers",
    .lp,.rp,.dot,.word "promise",.semi,.word "stack",.dot,.word "use",.lp,.lc] ts
  let t ← tokens (member .sync ++ [.lp,.rp,.lc,.word "return"]) t
  let ⟨.word "neverResolves",false⟩::t := t | none
  let t := match t with | ⟨.semi,_⟩::rest => rest | _ => t
  tokens [.rc,.rc,.rp,.semi,.word "await",.word "stack",.dot,.word "disposeAsync",.lp,.rp,.semi] t

def lexical (ts : Tokens) : Option Tokens := do
  let ⟨.semi,_⟩::⟨.word "await",_⟩::⟨.word "using",false⟩::⟨.word "x",false⟩::t := ts | none
  let t ← tokens ([.eq,.lc] ++ member .sync ++ [.colon,.lp,.rp]) t
  let ⟨.arrow,false⟩::t := t | none
  tokens [.word "neverResolves",.rc,.semi] t

def program (ts : Tokens) : Option Program := do
  let t ← tokens [.word "let",.word "values",.eq,.lb,.rb,.semi] (← harness ts)
  let (name,t) ← takeName (← asyncHead t)
  let (a,t) ← push "values" (← stack t)
  let (b,t) ← push "values" (← lexical t)
  let t ← tokens [.semi,.rc,.semi,.word "await",.word name,.lp,.rp,.semi] t
  let (xs,t) ← ErmFlow.Decode.comparison "values" t
  let [] ← tokens [.rc,.rp,.semi] t | none
  pure ⟨a,b,xs⟩

end Decode
abbrev parse := Decode.program

end JsProof.Test262.ErmDiscard
