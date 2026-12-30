import Test262ErmFlowEntry
import Test262ErmOrderRead

/-!
All push and compareArray references must select the same outer variable. The two nested-call forms differ in both the assignment and the Await.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmFlow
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


namespace Decode
open ErmLocal (tokens)
open ErmLocal.Decode (takeName word)
open ErmClosed.Decode (asyncHead harness)
open ErmAbrupt.Decode (binding header)
open ErmOrder.Decode (push expected)

def literal (log name : String) (k sym : Family) (ts : Tokens) : Option (Method × Tokens) := do
  let (n,t) ← binding k name ts
  let (v,t) ← push log (← header sym (← tokens [.comma] t))
  let t ← tokens [.semi,.rc,.rc,.semi] t
  pure (⟨n,v⟩,t)

def client (log : String) (ts : Tokens) : Option (Form × Method × Method × Tokens) := do
  let (called,t) ← takeName (← asyncHead ts)
  let (x,t) ← literal log "x" .async .async (← tokens [.lp,.rp,.lc] t)
  let (y,t) ← literal log "y" .async .async t
  let t ← tokens [.rc] t
  let waited := match t with | ⟨.word n,_⟩::_ => n == log | _ => false
  let t ← if waited then tokens [.word log,.eq,.lb,.rb,.semi,.word "await"] t else some t
  pure (.function waited,x,y,← tokens [.word called,.lp,.rp,.semi] t)

def block (log : String) (ts : Tokens) : Option (Form × Method × Method × Tokens) := do
  let fallback := log == "syncMethodValues"
  let syncLast := log == "mixValues"
  guard (fallback || syncLast || log == "blockValues")
  let sym : Family := if fallback then .sync else .async
  let (x,t) ← literal log "x" .async sym (← tokens [.lc] ts)
  let (y,t) ← literal log "y" (if syncLast then .sync else .async)
    (if syncLast then .sync else sym) t
  let (v,t) ← push log t
  pure (.block fallback syncLast v,x,y,← tokens [.semi,.rc] t)

def comparison (log : String) (ts : Tokens) : Option (List Nat × Tokens) := do
  let t ← tokens [.word "assert",.dot,.word "compareArray",.lp,.word log,.comma,.lb] ts
  let (ns,t) ← expected 4 t
  pure (ns,← tokens [.rp,.semi] t)

def program (ts : Tokens) : Option Program := do
  let (log,t) ← word (← tokens [.word "let"] (← harness ts))
  let t ← tokens [.eq,.lb,.rb,.semi] t
  let (form,x,y,t) ← if log = "functionBodyValues" then client log t else block log t
  let (ns,t) ← comparison log t
  let [] ← tokens [.rc,.rp,.semi] t | none
  pure ⟨form,x,y,ns⟩

end Decode
abbrev parse := Decode.program

end JsProof.Test262.ErmFlow
