import Test262ErmYieldMethods

/-!
Only this client can reach the two next calls. Parse both expected arrays and the final done comparison independently.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmYield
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


open ErmFlow (acquire Registered registered)
open AsyncGeneratorBrand (Phase validate empty_brand)
open IteratorResult (create Created created)

namespace Decode
open ErmLocal (tokens)
open ErmLocal.Decode (takeName)
open ErmClosed.Decode (asyncHead harness)
open ErmOrder.Decode (push expected)

def log := "generatorBodyValues"

def comparison (ts : Tokens) : Option (List Nat × Tokens) := do
  let t ← tokens [.word "assert",.dot,.word "compareArray",.lp,.word log,.comma,.lb] ts
  let (ns,t) ← match t with
    | ⟨.rb,_⟩::tail => some ([],tail)
    | _ => expected 4 t
  pure (ns,← tokens [.rp,.semi] t)

def probe (field : String) :=
  tokens [.word "assert",.dot,.word "sameValue",.lp,.word "result",.dot,.word field,.comma]

def generator (ts : Tokens) : Option (Method × Tokens) := do
  let t ← tokens [.star,.word "gen",.lp,.rp,.lc] (← asyncHead ts)
  let (m,t) ← ErmFlow.Decode.literal log "x" .async .async t
  let ⟨.word "yield",_⟩::⟨.word "x",false⟩::t := t | none
  pure (m,← tokens [.semi,.rc] t)

def request :=
  tokens [.word "iter",.dot,.word "next",.lp,.rp,.semi]

def program (ts : Tokens) : Option Program := do
  let t ← tokens [.word "let",.word log,.eq,.lb,.rb,.semi] (← harness ts)
  let (m,t) ← generator t
  let (name,t) ← takeName (← asyncHead t)
  let t ← tokens [.lp,.rp,.lc,.word "let",.word "iter",.eq,.word "gen",.lp,.rp,.semi,
    .word "await"] t
  let (before,t) ← comparison (← request t)
  let t ← request (← tokens [.word "const",.word "completion",.eq] t)
  let (n,t) ← push log t
  let t ← tokens [.semi,.word "const",.word "result",.eq,.word "await",.word "completion",.semi] t
  let t ← tokens [.word "undefined",.rp,.semi] (← probe "value" t)
  let ⟨.word done,_⟩::t ← probe "done" t | none
  guard (done = "true" ∨ done = "false")
  let t ← tokens [.rp,.semi,.rc,.word "await",.word name,.lp,.rp,.semi] t
  let (last,t) ← comparison t
  let [] ← tokens [.rc,.rp,.semi] t | none
  pure ⟨m,n,before,last,done == "true"⟩

end Decode
abbrev parse := Decode.program

end JsProof.Test262.ErmYield
